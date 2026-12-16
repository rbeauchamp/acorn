module

public import AcornVerif.V2.CsluPerceivingStepsPart7c1
public import AcornVerif.V2.CsluZeroObsPart1a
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

theorem perc_step3_rec_traces (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3)
    (rec1 : Acorn.Cslu.RecState) (obs3 fwdG fwdV fwdHNext : Array Binary32)
    (hRec1Eq : rec1.traces.eBg = s3.mem.traces.eBg ∧ rec1.traces.eBv = s3.mem.traces.eBv ∧
      rec1.traces.eWg = s3.mem.traces.eWg ∧ rec1.traces.eWv = s3.mem.traces.eWv ∧
      rec1.dyn = s3.mem.dyn ∧ rec1.wiring = s3.mem.wiring)
    (hObs3 : ∀ i, getB32 obs3 i = .zero)
    (hFwdG : ∀ i, i < 16 → getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
    (hFwdV : ∀ i, i < 16 → (getB32 fwdV i).Finite ∧ |numerical32 (getB32 fwdV i)| ≤ 102 / 1000)
    (rec3 : Acorn.Cslu.RecState)
    (hRec3 : rec3 = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec1 obs3 fwdG fwdV fwdHNext).val) :
    (rec3.traces.eBg.size = 16 ∧ rec3.traces.eBv.size = 16 ∧
      rec3.traces.eWg.size = 256 ∧ rec3.traces.eWv.size = 256) ∧
    (rec3.params = rec1.params ∧ rec3.traces.vBg = rec1.traces.vBg ∧
      rec3.traces.vBv = rec1.traces.vBv ∧ rec3.traces.vWg = rec1.traces.vWg ∧
      rec3.traces.vWv = rec1.traces.vWv ∧ rec3.dyn.hCur = fwdHNext) ∧
    (∀ i, i < 16 → (getB32 rec3.traces.eBg i).Finite ∧
      |numerical32 (getB32 rec3.traces.eBg i)| ≤ 1 / 10) ∧
    (∀ idx, IsZero32 (getB32 rec3.traces.eWg idx)) ∧
    (∀ i, i < 16 → (getB32 rec3.traces.eBv i).Finite ∧
      0 ≤ numerical32 (getB32 rec3.traces.eBv i) ∧
      numerical32 (getB32 rec3.traces.eBv i) ≤ 1 ∧
      numerical32 (getB32 rec3.traces.eBv i) ≤ (5 / 2) * (g0Val i * (2 - g0Val i)) + 2 / 10000) ∧
    (∀ u k, u < 16 → k < 16 → (getB32 rec3.traces.eWv (u * 16 + k)).Finite ∧
      |numerical32 (getB32 rec3.traces.eWv (u * 16 + k))| ≤ 1 ∧
      (percSlotKind u k = 0 → IsZero32 (getB32 rec3.traces.eWv (u * 16 + k))) ∧
      (percSlotKind u k = 1 →
        numerical32 (getB32 rec3.traces.eWv (u * 16 + k)) ≤ 1 / 10000 ∧
        |numerical32 (getB32 rec3.traces.eWv (u * 16 + k))| ≤
          g0Val u * numerical32 cPos32 + 2 / 10000) ∧
      (percSlotKind u k = 2 →
        |numerical32 (getB32 rec3.traces.eWv (u * 16 + k))| ≤
          g0Val u * (2 - g0Val u) * numerical32 cPos32 + 2 / 10000)) := by
  have hSz := h3.sizes
  have hAdv := recAdvanceTraces_perc_detail rec1 obs3 fwdG fwdV fwdHNext
    (by rw [hRec1Eq.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hRec1Eq.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hRec1Eq.2.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hRec1Eq.2.2.2.1]; exact hSz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  dsimp only at hAdv
  rw [← hRec3] at hAdv
  obtain ⟨hS1, hS2, hS3, hS4, hP, _, hV1, hV2, hV3, hV4, hHC, hSlot⟩ := hAdv
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  have hLocZero : ∀ d : Binary32, d.Finite →
      IsZero32 (admit32 (Conversion.narrow
        ((Conversion.widen (admit32 d)).mul PortableTrig.zero64))) := by
    intro d hd
    rw [admit32_of_finite d hd]
    have hM := mul64_zero_right (Conversion.widen_finite d hd) isZero64_zero
    have hZ : (Conversion.narrow ((Conversion.widen d).mul PortableTrig.zero64)) = .zero ∨
        (Conversion.narrow ((Conversion.widen d).mul PortableTrig.zero64)) = ⟨0x80000000⟩ := by
      rcases isZero64_cases hM with h | h <;> rw [h] <;> decide
    rcases hZ with h | h <;> rw [h]
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hDgDv := perc_step3_dg_dv seed a0 rPos s3 h3 rec1 fwdG fwdV hRec1Eq.2.2.2.2.1 hFwdG hFwdV
  refine ⟨⟨hS1, hS2, hS3, hS4⟩, ⟨hP, hV1, hV2, hV3, hV4, hHC⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hSi := hSlot i hi
    have hD := hDgDv i hi
    have hGF : (getB32 fwdG i).Finite := by rw [hFwdG i hi]; exact unitAct32_gate_init_fin i hi
    have hGVal : numerical32 (getB32 fwdG i) = g0Val i := by rw [hFwdG i hi]; rfl
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hOld := h3.eBg_props i hi
    rw [hSi.1, hRec1Eq.1]
    have hRt := rtrlTrace32_small_props (getB32 s3.mem.traces.eBg i) (getB32 fwdG i) _
      hOld.1 hGF hD.1 (hOld.2.trans (by norm_num))
      (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU])
      (hD.2.1.trans (by norm_num))
    refine ⟨hRt.1, ?_⟩
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hRt.2.1; rw [hGVal] at h1
    have h2' : |(numerical32 (getB32 s3.mem.traces.eBg i) : ℝ)| ≤ 2 / 100 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hOld.2; push_cast at h; exact h
    have h2'' := abs_le.mp h2'
    have h3' := (Rat.cast_le (K := ℝ)).mpr hD.2.1; push_cast at h3'
    have h3'' := abs_le.mp h3'
    have hG0R := (Rat.cast_le (K := ℝ)).mpr hG.1; push_cast at hG0R
    have hGUR := (Rat.cast_le (K := ℝ)).mpr hGU; push_cast at hGUR
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2''.1, h2''.2, h3''.1, h3''.2,
      hG0R, hGUR]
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
      rw [hSi.1, hObs3, admit32_of_finite _ b32_zero_fin, hW0]
      exact rtrlTrace32_zero_of_zero _ _ _ (by rw [hRec1Eq.2.2.1]; exact h3.eWg_zero idx) hGF
        (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hG.2.2])
        (hLocZero _ (hDgDv (idx / 16) (by omega)).1)
    · unfold getB32; rw [dite_eq_right (by rw [hS3]; omega)]
      exact ⟨b32_zero_fin, b32_zero_num⟩
  · intro i hi
    have hSi := hSlot i hi
    have hD := hDgDv i hi
    have hGF : (getB32 fwdG i).Finite := by rw [hFwdG i hi]; exact unitAct32_gate_init_fin i hi
    have hGVal : numerical32 (getB32 fwdG i) = g0Val i := by rw [hFwdG i hi]; rfl
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hOld := h3.eBv_props i hi
    rw [hSi.2.1, hRec1Eq.2.1]
    set dv := admit32 (Conversion.narrow ((Conversion.widen (admit32 (getB32 fwdG i))).mul
      (PortableTrig.one64.sub ((Conversion.widen (admit32 (getB32 fwdV i))).mul
        (Conversion.widen (admit32 (getB32 fwdV i)))))))
    have hRt := rtrlTrace32_small_props (getB32 s3.mem.traces.eBv i) (getB32 fwdG i) dv
      hOld.1 hGF hD.2.2.1
      (by rw [abs_of_nonneg hOld.2.1]; exact hOld.2.2.1.trans (by norm_num))
      (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU])
      (by rw [abs_of_nonneg hD.2.2.2.1]; linarith only [hD.2.2.2.2, hGU])
    have hUp1 : numerical32 (Acorn.Cslu.rtrlTrace32 (getB32 s3.mem.traces.eBv i)
        (getB32 fwdG i) dv) ≤ 1 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := (abs_le.mp hRt.2.1).2; rw [hGVal] at h1
      have hO' := (Rat.cast_le (K := ℝ)).mpr hOld.2.2.1; push_cast at hO'
      have hD' : (numerical32 dv : ℝ) ≤ (g0Val i : ℝ) + 1 / 100000 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hD.2.2.2.2; push_cast at h; exact h
      have hG0R := (Rat.cast_le (K := ℝ)).mpr hG.1; push_cast at hG0R
      have hGUR := (Rat.cast_le (K := ℝ)).mpr hGU; push_cast at hGUR
      nlinarith only [h1, hO', hD', hG0R, hGUR]
    have hUp2 : numerical32 (Acorn.Cslu.rtrlTrace32 (getB32 s3.mem.traces.eBv i)
        (getB32 fwdG i) dv) ≤ (5 / 2) * (g0Val i * (2 - g0Val i)) + 2 / 10000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := (abs_le.mp hRt.2.1).2; rw [hGVal] at h1
      have hO' := (Rat.cast_le (K := ℝ)).mpr hOld.2.2.2; push_cast at hO'
      have hD' : (numerical32 dv : ℝ) ≤ (g0Val i : ℝ) + 1 / 100000 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hD.2.2.2.2; push_cast at h; exact h
      have hG0R := (Rat.cast_le (K := ℝ)).mpr hG.1; push_cast at hG0R
      have hGUR := (Rat.cast_le (K := ℝ)).mpr hGU; push_cast at hGUR
      have hOm : 0 ≤ (1 : ℝ) - (g0Val i : ℝ) := by linarith only [hGUR]
      have hM := mul_le_mul_of_nonneg_left hO' hOm
      have hPoly : (5 / 2 : ℝ) * ((g0Val i : ℝ) * (2 - (g0Val i : ℝ))) -
          ((1 - (g0Val i : ℝ)) * ((3 / 2) * ((g0Val i : ℝ) * (2 - (g0Val i : ℝ)))) +
            (g0Val i : ℝ)) =
          (g0Val i : ℝ) * (1 + 2 * (g0Val i : ℝ) - (3 / 2) * (g0Val i : ℝ) ^ 2) := by ring
      have hPolyNN : 0 ≤ (g0Val i : ℝ) * (1 + 2 * (g0Val i : ℝ) - (3 / 2) * (g0Val i : ℝ) ^ 2) :=
        mul_nonneg (by linarith only [hG0R]) (by nlinarith only [hG0R, hGUR])
      linarith only [h1, hM, hD', hG0R, hPoly, hPolyNN]
    exact ⟨hRt.1, hRt.2.2 hOld.2.1 hD.2.2.2.1, hUp1, hUp2⟩
  · intro u k hu hk
    have hSi := (hSlot u hu).2.2 k hk
    have hD := hDgDv u hu
    have hGF : (getB32 fwdG u).Finite := by rw [hFwdG u hu]; exact unitAct32_gate_init_fin u hu
    have hGVal : numerical32 (getB32 fwdG u) = g0Val u := by rw [hFwdG u hu]; rfl
    have hG := g0Val_all_bounds u hu
    have hGU : g0Val u ≤ 1 / 2 := hG.2.2
    have hC := cPos32_bounds_s
    have hOld := h3.eWv_props u k hu hk
    set dv := admit32 (Conversion.narrow ((Conversion.widen (admit32 (getB32 fwdG u))).mul
      (PortableTrig.one64.sub ((Conversion.widen (admit32 (getB32 fwdV u))).mul
        (Conversion.widen (admit32 (getB32 fwdV u)))))))
    set dLoc := admit32 (Conversion.narrow
      ((Conversion.widen (admit32 dv)).mul PortableTrig.zero64))
    have hLZ : IsZero32 dLoc := hLocZero dv hD.2.2.1
    rw [hSi.2, hObs3, admit32_of_finite _ b32_zero_fin, hW0, hRec1Eq.2.2.2.1]
    have hRt := rtrlTrace32_small_props (getB32 s3.mem.traces.eWv (u * 16 + k))
      (getB32 fwdG u) dLoc hOld.1 hGF hLZ.1
      (hOld.2.1.trans (by norm_num))
      (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU])
      (by rw [hLZ.2, abs_zero]; norm_num)
    have hErrQ : |numerical32 (Acorn.Cslu.rtrlTrace32 (getB32 s3.mem.traces.eWv (u * 16 + k))
        (getB32 fwdG u) dLoc) - (1 - g0Val u) *
          numerical32 (getB32 s3.mem.traces.eWv (u * 16 + k))| ≤ 1 / 100000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := hRt.2.1; rw [hGVal, hLZ.2] at h1; simpa using h1
    have hEQ := abs_le.mp hErrQ
    refine ⟨hRt.1, ?_, fun hK0 => ?_, fun hK1 => ?_, fun hK2 => ?_⟩
    · have h1 := abs_le.mp hOld.2.1
      rw [abs_le]; constructor <;> nlinarith only [hEQ.1, hEQ.2, h1.1, h1.2, hG.1, hGU]
    · exact rtrlTrace32_zero_of_zero _ _ _ (hOld.2.2.1 hK0) hGF
        (by rw [hGVal]; linarith only [hG.1]) (by rw [hGVal]; linarith only [hGU]) hLZ
    · have h1 := hOld.2.2.2.1 hK1
      have h2 := abs_le.mp h1.2
      have hGC : 0 ≤ g0Val u * numerical32 cPos32 :=
        mul_nonneg (by linarith only [hG.1]) (by linarith only [hC.1])
      refine ⟨by nlinarith only [hEQ.2, h1.1, hG.1, hGU], ?_⟩
      rw [abs_le]; constructor <;> nlinarith only [hEQ.1, hEQ.2, h2.1, h2.2, hGC, hG.1, hGU]
    · have h1 := abs_le.mp (hOld.2.2.2.2 hK2)
      have hG2 : 0 ≤ g0Val u * (2 - g0Val u) :=
        mul_nonneg (by linarith only [hG.1]) (by linarith only [hGU])
      have hG2C : 0 ≤ g0Val u * (2 - g0Val u) * numerical32 cPos32 :=
        mul_nonneg hG2 (by linarith only [hC.1])
      rw [abs_le]; constructor <;> nlinarith only [hEQ.1, hEQ.2, h1.1, h1.2, hG2C, hG.1, hGU]


end AcornVerif.V2.CsluPerceivingSteps
