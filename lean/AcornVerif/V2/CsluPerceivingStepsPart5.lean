module

public import AcornVerif.V2.CsluPerceivingStepsPart5d
public import AcornVerif.V2.CsluPerceivingDynPart2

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

theorem perc_step2_rec_traces (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2)
    (rec1 : Acorn.Cslu.RecState) (obs2 fwdG fwdV fwdHNext : Array Binary32)
    (hRec1Eq : rec1.traces.eBg = s2.mem.traces.eBg ∧ rec1.traces.eBv = s2.mem.traces.eBv ∧
      rec1.traces.eWg = s2.mem.traces.eWg ∧ rec1.traces.eWv = s2.mem.traces.eWv ∧
      rec1.dyn = s2.mem.dyn ∧ rec1.wiring = s2.mem.wiring)
    (hObs2 : ∀ i, getB32 obs2 i = .zero)
    (hFwdG : ∀ i, i < 16 →
      getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
    (hFwdV : ∀ i, i < 16 → (getB32 fwdV i).Finite ∧ |numerical32 (getB32 fwdV i)| ≤ 5025 / 100000)
    (rec3 : Acorn.Cslu.RecState)
    (hRec3 : rec3 = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec1 obs2 fwdG fwdV fwdHNext).val) :
    (rec3.traces.eBg.size = 16 ∧ rec3.traces.eBv.size = 16 ∧
      rec3.traces.eWg.size = 256 ∧ rec3.traces.eWv.size = 256) ∧
    (rec3.params = rec1.params ∧ rec3.traces.vBg = rec1.traces.vBg ∧
      rec3.traces.vBv = rec1.traces.vBv ∧ rec3.traces.vWg = rec1.traces.vWg ∧
      rec3.traces.vWv = rec1.traces.vWv ∧ rec3.dyn.hCur = fwdHNext) ∧
    (∀ i, i < 16 → (getB32 rec3.traces.eBg i).Finite ∧
      |numerical32 (getB32 rec3.traces.eBg i)| ≤ 2 / 100) ∧
    (∀ idx, IsZero32 (getB32 rec3.traces.eWg idx)) ∧
    (∀ i, i < 16 → (getB32 rec3.traces.eBv i).Finite ∧
      0 ≤ numerical32 (getB32 rec3.traces.eBv i) ∧
      numerical32 (getB32 rec3.traces.eBv i) ≤ 9 / 10 ∧
      numerical32 (getB32 rec3.traces.eBv i) ≤ (3 / 2) * (g0Val i * (2 - g0Val i)) + 1 / 10000) ∧
    (∀ u k, u < 16 → k < 16 → (getB32 rec3.traces.eWv (u * 16 + k)).Finite ∧
      |numerical32 (getB32 rec3.traces.eWv (u * 16 + k))| ≤ 1 ∧
      (percSlotKind u k = 0 → IsZero32 (getB32 rec3.traces.eWv (u * 16 + k))) ∧
      (percSlotKind u k = 1 →
        numerical32 (getB32 rec3.traces.eWv (u * 16 + k)) ≤ 6 / 100000 ∧
        |numerical32 (getB32 rec3.traces.eWv (u * 16 + k))| ≤
          g0Val u * numerical32 cPos32 + 1 / 10000) ∧
      (percSlotKind u k = 2 →
        |numerical32 (getB32 rec3.traces.eWv (u * 16 + k))| ≤
          g0Val u * (2 - g0Val u) * numerical32 cPos32 + 1 / 10000)) := by
  have hSz := h2.sizes
  have hAdv := recAdvanceTraces_perc_detail rec1 obs2 fwdG fwdV fwdHNext
    (by rw [hRec1Eq.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hRec1Eq.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hRec1Eq.2.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hRec1Eq.2.2.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  rw [← hRec3] at hAdv
  obtain ⟨hS1, hS2, hS3, hS4, hP, _, hV1, hV2, hV3, hV4, hHC, hSlot⟩ := hAdv
  have hW0 : Conversion.widen (admit32 Binary32.zero) = PortableTrig.zero64 := by decide
  have hLocZero : ∀ x : Binary32, x.Finite →
      IsZero32 (admit32 (Conversion.narrow
        ((Conversion.widen (admit32 x)).mul PortableTrig.zero64))) := by
    intro x hx
    rw [admit32_of_finite x hx]
    have hM := mul64_zero_right (Conversion.widen_finite x hx) isZero64_zero
    rcases isZero64_cases hM with h | h <;> rw [h]
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hDgDv := perc_step2_dg_dv seed a0 rPos s2 h2 rec1 fwdG fwdV hRec1Eq.2.2.2.2.1 hFwdG hFwdV
  refine ⟨⟨hS1, hS2, hS3, hS4⟩, ⟨hP, hV1, hV2, hV3, hV4, hHC⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hSi := hSlot i hi
    have hD := hDgDv i hi
    have hGF : (getB32 fwdG i).Finite := by rw [hFwdG i hi]; exact unitAct32_gate_init_fin i hi
    have hGVal : numerical32 (getB32 fwdG i) = g0Val i := by rw [hFwdG i hi]; rfl
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hEBgZ : IsZero32 (getB32 rec1.traces.eBg i) := by
      rw [hRec1Eq.1]; exact h2.eBg_zero i
    have hRt := rtrlTrace32_small_props (getB32 rec1.traces.eBg i) (getB32 fwdG i) _
      hEBgZ.1 hGF hD.1 (by rw [hEBgZ.2, abs_zero]; norm_num)
      (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU])
      (hD.2.1.trans (by norm_num))
    rw [hSi.1]
    refine ⟨hRt.1, ?_⟩
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hRt.2.1; rw [hEBgZ.2] at h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr hD.2.1; push_cast at h2'
    have h2'' := abs_le.mp h2'
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2''.1, h2''.2]
  · intro idx
    by_cases hLt : idx < 256
    · have hSi := (hSlot (idx / 16) (by omega)).2.2 (idx % 16) (by omega)
      have hEq : idx / 16 * 16 + idx % 16 = idx := by omega
      rw [hEq] at hSi
      have hGF : (getB32 fwdG (idx / 16)).Finite := by
        rw [hFwdG (idx / 16) (by omega)]; exact unitAct32_gate_init_fin (idx / 16) (by omega)
      have hGVal : numerical32 (getB32 fwdG (idx / 16)) = g0Val (idx / 16) := by
        rw [hFwdG (idx / 16) (by omega)]; rfl
      have hG := g0Val_all_bounds (idx / 16) (by omega)
      have hGU : g0Val (idx / 16) ≤ 1 / 2 := hG.2.2
      rw [hSi.1, hObs2, hW0]
      exact rtrlTrace32_zero_of_zero _ _ _ (by rw [hRec1Eq.2.2.1]; exact h2.eWg_zero idx) hGF
        (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU])
        (hLocZero _ (hDgDv (idx / 16) (by omega)).1)
    · unfold getB32; rw [dite_eq_right (by rw [hS3]; omega)]
      exact ⟨b32_zero_fin, b32_zero_num⟩
  · intro i hi
    have hSi := hSlot i hi
    have hD := hDgDv i hi
    rw [hSi.2.1]
    exact perc_step2_eBv_step seed a0 rPos s2 h2 rec1 fwdG fwdV hRec1Eq.2.1 hFwdG i hi
      ⟨hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2⟩
  · intro u k hu hk
    have hSi := (hSlot u hu).2.2 k hk
    have hD := hDgDv u hu
    have hGF : (getB32 fwdG u).Finite := by rw [hFwdG u hu]; exact unitAct32_gate_init_fin u hu
    have hGVal : numerical32 (getB32 fwdG u) = g0Val u := by rw [hFwdG u hu]; rfl
    have hG := g0Val_all_bounds u hu
    have hGU : g0Val u ≤ 1 / 2 := hG.2.2
    have hC := cPos32_bounds_s
    have hOld := h2.eWv_props u k hu hk
    set dv := admit32 (Conversion.narrow ((Conversion.widen (admit32 (getB32 fwdG u))).mul
      (PortableTrig.one64.sub ((Conversion.widen (admit32 (getB32 fwdV u))).mul
        (Conversion.widen (admit32 (getB32 fwdV u)))))))
    set dLoc := admit32 (Conversion.narrow
      ((Conversion.widen (admit32 dv)).mul PortableTrig.zero64))
    have hLZ : IsZero32 dLoc := hLocZero dv hD.2.2.1
    rw [hSi.2, hObs2, hW0, hRec1Eq.2.2.2.1]
    have hOldB : |numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k))| ≤ 9 / 10 := by
      by_cases hK0 : percSlotKind u k = 0
      · rw [(hOld.2.1 hK0).2, abs_zero]; norm_num
      · by_cases hK1 : percSlotKind u k = 1
        · have h1 := abs_le.mp (hOld.2.2.1 hK1)
          have hQ0 : 0 ≤ g0Val u * g0Val u * numerical32 cPos32 := by nlinarith only [hG.1, hC.1]
          have hQ1 : g0Val u * g0Val u * numerical32 cPos32 ≤ 2 / 10 := by
            nlinarith only [hG.1, hGU, hC.1, hC.2]
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hQ0, hQ1]
        · have hK2 : percSlotKind u k = 2 := by
            by_cases h1 : 32 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                Acorn.Cslu.slotChannel 64 8 u k < 36
            · exact absurd ((percSlotKind_eq_1_iff u k).mpr h1) hK1
            · by_cases h2 : 48 ≤ Acorn.Cslu.slotChannel 64 8 u k ∧
                  Acorn.Cslu.slotChannel 64 8 u k < 52
              · exact (percSlotKind_eq_2_iff u k).mpr h2
              · exact absurd ((percSlotKind_eq_0_iff u k).mpr ⟨h1, h2⟩) hK0
          have h1 := abs_le.mp (hOld.2.2.2 hK2)
          have hG2 : 0 ≤ g0Val u * (2 - g0Val u) :=
            mul_nonneg (by linarith only [hG.1]) (by linarith only [hGU])
          have hQ0 : 0 ≤ g0Val u * (2 - g0Val u) * numerical32 cPos32 := by
            nlinarith only [hG2, hC.1]
          have hQ1 : g0Val u * (2 - g0Val u) * numerical32 cPos32 ≤ 6 / 10 := by
            have hQuad : g0Val u * (2 - g0Val u) ≤ 3 / 4 := by
              nlinarith only [sq_nonneg (g0Val u - 1 / 2), hG.1, hGU]
            nlinarith only [hQuad, hG.1, hGU, hC.1, hC.2]
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hQ0, hQ1]
    have hRt := rtrlTrace32_small_props (getB32 s2.mem.traces.eWv (u * 16 + k))
      (getB32 fwdG u) dLoc hOld.1 hGF hLZ.1
      (hOldB.trans (by norm_num)) (by rw [hGVal]; linarith only [hG.1])
      (by rw [hGVal]; linarith only [hGU]) (by rw [hLZ.2, abs_zero]; norm_num)
    have hErrQ : |numerical32 (Acorn.Cslu.rtrlTrace32 (getB32 s2.mem.traces.eWv (u * 16 + k))
        (getB32 fwdG u) dLoc) - (1 - g0Val u) *
          numerical32 (getB32 s2.mem.traces.eWv (u * 16 + k))| ≤ 1 / 100000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := hRt.2.1; rw [hGVal, hLZ.2] at h1; simpa using h1
    have hEQ := abs_le.mp hErrQ
    refine ⟨hRt.1, ?_, fun hK0 => ?_, fun hK1 => ?_, fun hK2 => ?_⟩
    · have h1 := abs_le.mp hOldB
      rw [abs_le]; constructor <;> nlinarith only [hEQ.1, hEQ.2, h1.1, h1.2, hG.1, hGU]
    · exact rtrlTrace32_zero_of_zero _ _ _ (hOld.2.1 hK0) hGF
        (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU]) hLZ
    · have h1 := abs_le.mp (hOld.2.2.1 hK1)
      have hQ0 : 0 ≤ g0Val u * g0Val u * numerical32 cPos32 := by nlinarith only [hG.1, hC.1]
      have hQ1 : g0Val u * g0Val u * numerical32 cPos32 ≤ g0Val u * numerical32 cPos32 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hG.1, hGU]) (by linarith only [hC.1])
      refine ⟨by nlinarith only [hEQ.2, h1.2, hQ0, hG.1, hGU], ?_⟩
      rw [abs_le]; constructor <;> nlinarith only [hEQ.1, hEQ.2, h1.1, h1.2, hQ0, hQ1, hG.1, hGU]
    · have h1 := abs_le.mp (hOld.2.2.2 hK2)
      have hQ0 : 0 ≤ g0Val u * (2 - g0Val u) * numerical32 cPos32 :=
        mul_nonneg (mul_nonneg (by linarith only [hG.1]) (by linarith only [hGU]))
          (by linarith only [hC.1])
      rw [abs_le]; constructor <;> nlinarith only [hEQ.1, hEQ.2, h1.1, h1.2, hQ0, hG.1, hGU]

end AcornVerif.V2.CsluPerceivingSteps
