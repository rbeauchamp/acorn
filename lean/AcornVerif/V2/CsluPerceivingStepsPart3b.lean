module

public import AcornVerif.V2.CsluPerceivingStepsPart3a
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

theorem perc_step1_rec_learn (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s1 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h1 : PercInv1 seed a0 s1)
    (pr : Acorn.Cslu.CsluPrevRecord 2)
    (hPrP1 : ∀ u, 32 ≤ u → u < 64 →
      (percPool1Support (u - 32) = false → getB32 pr.base.pPre u = .zero) ∧
      (percPool1Support (u - 32) = true → getB32 pr.base.pPre u = cPos32))
    (hPrQ1 : ∀ u, 32 ≤ u → u < 64 → getB32 pr.base.qPre u = .zero)
    (rec1 : Acorn.Cslu.RecState)
    (hRec1Def : rec1 = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) s1.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        (percInit seed).memHead.wMem (percInit seed).head.wNl (percInit seed).cross.gateWMem
        pr.base.pPre pr.base.qPre a0.val).val
      (if rPos then Binary32.one else perceivingNegOne32)).val) :
    (rec1.params.bg.size = 16 ∧ rec1.params.bv.size = 16 ∧ rec1.params.wg.size = 256 ∧
      rec1.params.wv.size = 256 ∧ rec1.traces.vBg.size = 16 ∧ rec1.traces.vBv.size = 16 ∧
      rec1.traces.vWg.size = 256 ∧ rec1.traces.vWv.size = 256) ∧
    (rec1.traces.eBg = s1.mem.traces.eBg ∧ rec1.traces.eBv = s1.mem.traces.eBv ∧
      rec1.traces.eWg = s1.mem.traces.eWg ∧ rec1.traces.eWv = s1.mem.traces.eWv ∧
      rec1.dyn = s1.mem.dyn ∧ rec1.wiring = s1.mem.wiring) ∧
    (∀ i, i < 16 → (getB32 rec1.params.bg i).Finite ∧
      numerical32 (getB32 rec1.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i)) ∧
    (∀ idx, getB32 rec1.params.wg idx = .zero) ∧
    (∀ idx, IsZero32 (getB32 rec1.traces.vWg idx)) ∧
    (∀ i, i < 16 → IsZero32 (getB32 rec1.traces.vBg i)) ∧
    (∀ i, i < 16 →
      let j1 : ℚ := if i % 2 = 0 then percW0 seed a0 i
                    else percOddC seed a0 i + percOddM seed a0 i
      let gp1 : ℚ := rSign rPos * j1 * g0Val i
      (getB32 rec1.params.bv i).Finite ∧ |numerical32 (getB32 rec1.params.bv i)| ≤ 502 / 10000 ∧
      (|gp1| + 1 / 10000) *
        |numerical32 (getB32 rec1.params.bv i) - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) +
          (if i % 2 = 0 then 2 / 10000000 else 12 / 10000000) ∧
      (getB32 rec1.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vBv i) ∧
      numerical32 (getB32 rec1.traces.vBv i) ≤ 1 ∧
      |numerical32 (getB32 rec1.traces.vBv i) - (|gp1|)| ≤ 3 / 100000) ∧
    (∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      let j1 : ℚ := if u % 2 = 0 then percW0 seed a0 u
                    else percOddC seed a0 u + percOddM seed a0 u
      let gp1 : ℚ := rSign rPos * j1 * (g0Val u * numerical32 cPos32)
      (getB32 rec1.params.wv idx).Finite ∧ |numerical32 (getB32 rec1.params.wv idx)| ≤ 502 / 10000 ∧
      (percSlotKind u k = 0 → getB32 rec1.params.wv idx = .zero ∧
        IsZero32 (getB32 rec1.traces.vWv idx)) ∧
      (percSlotKind u k ≠ 0 →
        (|gp1| + 1 / 10000) *
          |numerical32 (getB32 rec1.params.wv idx) - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
          (92 / 100000) * (|gp1| + 1 / 10000) +
            (if u % 2 = 0 then 2 / 10000000 else 12 / 10000000) ∧
        |numerical32 (getB32 rec1.traces.vWv idx) - (|gp1|)| ≤ 3 / 100000) ∧
      (getB32 rec1.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec1.traces.vWv idx) ∧
      numerical32 (getB32 rec1.traces.vWv idx) ≤ 1) ∧
    (∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 →
      percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
      |numerical32 (getB32 rec1.params.wv (u * 16 + k1)) -
        numerical32 (getB32 rec1.params.wv (u * 16 + k2))| ≤ 2 / 1000000 ∧
      numerical32 (getB32 rec1.traces.vWv (u * 16 + k1)) =
        numerical32 (getB32 rec1.traces.vWv (u * 16 + k2))) := by
  set cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let rew : Binary32 := if rPos then Binary32.one else perceivingNegOne32
  set s0 := percInit seed
  have hI := cslu_init_perc_props seed
  have hSz0 := perc_init_sizes seed
  have hTd1F : rew.Finite := by cases rPos <;> dsimp only [rew] <;> decide
  have hTd1Val : numerical32 rew = rSign rPos := by
    cases rPos
    · simp only [rew, rSign, Bool.false_eq_true, ↓reduceIte]
      rw [show perceivingNegOne32 = Binary32.one.negate by decide, negOne32_val]
    · simp only [rew, rSign, ↓reduceIte]; exact b32_one_num
  have hTd1Abs : |numerical32 rew| = 1 := by rw [hTd1Val]; cases rPos <;> norm_num [rSign]
  set jPrev1 := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps cfg
    s0.memHead.wMem s0.head.wNl s0.cross.gateWMem pr.base.pPre pr.base.qPre a0.val).val
  have hJP := computeJPrev_perc_t12 seed a0 a0 true s0.memHead.wMem s0.head.wNl s0.cross.gateWMem
    pr.base.pPre pr.base.qPre (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun pu i hpu hi => ⟨(hI.gateWMem pu i hpu hi).1, rfl⟩)
    (fun pu hpu => by
      by_cases hSup : percPool1Support pu = true
      · have hCh := (percPool1Support_iff pu hpu).mp hSup
        have hP := (hPrP1 (32 + pu) (by omega) (by omega)).2 (by simpa using hSup)
        rw [hP]; rcases hCh with rfl | rfl | rfl | rfl <;> simp
      · have hF : percPool1Support pu = false := Bool.eq_false_iff.mpr hSup
        have hP := (hPrP1 (32 + pu) (by omega) (by omega)).1 (by simpa using hF)
        have hNot : ¬ (pu = 6 ∨ pu = 19) ∧ ¬ (pu = 9 ∨ pu = 22) := by
          have hIff := percPool1Support_iff pu hpu
          constructor <;> (intro h; apply hSup; exact hIff.mpr (by omega))
        rw [hP, ite_eq_right hNot.1, ite_eq_right hNot.2])
    (fun pu hpu => hPrQ1 (32 + pu) (by omega) (by omega))
  dsimp only at hJP
  have hJPB : ∀ i, i < 16 → (getB32 jPrev1 i).Finite ∧ |numerical32 (getB32 jPrev1 i)| ≤ 9 / 100 ∧
      |numerical32 (getB32 jPrev1 i) - (if i % 2 = 0 then percW0 seed a0 i
        else percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000 := fun i hi => by
    have h := hJP i hi
    by_cases hEv : i % 2 = 0
    · rw [ite_eq_left hEv]
      have hEq : numerical32 (getB32 jPrev1 i) = percW0 seed a0 i := h.2.1 hEv
      have hWB := percW0_abs_le seed a0 i hi
      refine ⟨h.1, by rw [hEq]; exact hWB.trans (by norm_num),
        by rw [hEq, sub_self, abs_zero]; norm_num⟩
    · have hO : i % 2 = 1 := by omega
      rw [ite_eq_right hEv]
      have hErr := h.2.2 hO
      simp only [↓reduceIte, cSign, one_mul] at hErr
      have hOC := percOddC_abs_le seed a0 i hi
      have hOM := percOddM_abs_le seed a0 i hi
      have hB : |numerical32 (getB32 jPrev1 i)| ≤ 9 / 100 := by
        have h1' := abs_le.mp hErr; have h2' := abs_le.mp hOC; have h3' := abs_le.mp hOM
        rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
      exact ⟨h.1, hB, hErr⟩
  have hRecL := recLearn_perc_detail s1.mem jPrev1 rew (fun _ => 0)
    (fun i => (1 / 10) * g0Val i) (fun i => (1 / 10) * g0Val i)
    ⟨by rw [h1.mem_params_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.mem_params_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.mem_params_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.mem_params_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.vBg_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.vBv_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.vWg_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [h1.vWv_eq]; exact hSz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hTd1F (by rw [hTd1Abs]; norm_num) (by rw [hTd1Abs]; norm_num)
    (fun idx => by rw [h1.mem_params_eq]; exact hI.wg idx) h1.eWg_zero
    (fun idx => by rw [h1.vWg_eq, hI.vWg idx]; exact isZero32_zero)
    (fun i hi => by
      rw [h1.mem_params_eq, hI.bg i hi]
      exact ⟨(initBgForUnit_finite_bounds i hi).1, by rw [sub_self, abs_zero]; norm_num⟩)
    (fun i _ => by
      rw [h1.mem_params_eq, hI.bv i]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
    (fun u k _ _ => by
      rw [h1.mem_params_eq, hI.wv (u * 16 + k)]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num, fun _ => rfl⟩)
    (fun i hi => ⟨(hJPB i hi).1, (hJPB i hi).2.1.trans (by norm_num)⟩)
    (fun i _ => ⟨(h1.eBg_zero i).1, by rw [(h1.eBg_zero i).2, abs_zero]; norm_num,
      by rw [h1.vBg_eq, hI.vBg i]; exact b32_zero_fin,
      by rw [h1.vBg_eq, hI.vBg i, b32_zero_num],
      by rw [h1.vBg_eq, hI.vBg i, b32_zero_num]; norm_num,
      by rw [(h1.eBg_zero i).2, abs_zero, mul_zero]⟩)
    (fun i hi => by
      have hEB := h1.eBv_props i hi
      have hGB := g0Val_all_bounds i hi
      have hAbsE : |numerical32 (getB32 s1.mem.traces.eBv i)| ≤ g0Val i + 2 / 100000 := by
        have h := abs_le.mp hEB.2; rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1]
      refine ⟨hEB.1, hAbsE.trans (by linarith only [hGB.2]),
        by rw [h1.vBv_eq, hI.vBv i]; exact b32_zero_fin,
        by rw [h1.vBv_eq, hI.vBv i, b32_zero_num],
        by rw [h1.vBv_eq, hI.vBv i, b32_zero_num]; norm_num, ?_⟩
      nlinarith only [(hJPB i hi).2.1, hAbsE, hGB.1, abs_nonneg (numerical32 (getB32 jPrev1 i))])
    (fun u k hu hk => by
      have hEW := h1.eWv_props u k hu hk
      have hGB := g0Val_all_bounds u hu
      have hAbsE : |numerical32 (getB32 s1.mem.traces.eWv (u * 16 + k))| ≤ 4 := by
        by_cases h0 : percSlotKind u k = 0
        · rw [(hEW.2.1 h0).2, abs_zero]; norm_num
        · have h := abs_le.mp (hEW.2.2 h0); rw [cPos32_num] at h
          rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2]
      refine ⟨hEW.1, hAbsE,
        by rw [h1.vWv_eq, hI.vWv _]; exact b32_zero_fin,
        by rw [h1.vWv_eq, hI.vWv _, b32_zero_num],
        by rw [h1.vWv_eq, hI.vWv _, b32_zero_num]; norm_num, hEW.2.1, fun hNe => ?_⟩
      have hE := abs_le.mp (hEW.2.2 hNe); rw [cPos32_num] at hE
      have hAE : |numerical32 (getB32 s1.mem.traces.eWv (u * 16 + k))| ≤ g0Val u := by
        rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hGB.1]
      nlinarith only [(hJPB u hu).2.1, hAE, hGB.1, abs_nonneg (numerical32 (getB32 jPrev1 u))])
    (fun i hi => ⟨le_rfl, mul_nonneg (by norm_num) (by linarith only [(g0Val_all_bounds i hi).1]),
      mul_nonneg (by norm_num) (by linarith only [(g0Val_all_bounds i hi).1])⟩)
    (by
      have hS := sum_g0Val_all_le
      simp only [Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
      linarith only [hS])
  dsimp only at hRecL
  rw [← hRec1Def] at hRecL
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hEBgE, hEBvE, hEWgE, hEWvE, hDynE, hWirE,
    hWgZ, hVWgZ, hRecI, hRecUK⟩ := hRecL
  refine ⟨⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8⟩, ⟨hEBgE, hEBvE, hEWgE, hEWvE, hDynE, hWirE⟩,
    fun i hi => by
      have hR := hRecI i hi
      have hEq := hR.2.2.1 (Or.inr (h1.eBg_zero i))
      rw [h1.mem_params_eq, hI.bg i hi] at hEq; exact ⟨hR.1, hEq⟩,
    hWgZ, hVWgZ,
    fun i hi => by
      have hR := hRecI i hi
      have hS := slotStepUpdate_perc_props rew (getB32 jPrev1 i) (getB32 s1.mem.traces.eBg i)
        (getB32 s1.mem.traces.vBg i) hTd1F (by rw [hTd1Abs]; norm_num)
        (hJPB i hi).1 ((hJPB i hi).2.1.trans (by norm_num))
        (h1.eBg_zero i).1 (by rw [(h1.eBg_zero i).2, abs_zero]; norm_num)
        (by rw [h1.vBg_eq, hI.vBg i]; exact b32_zero_fin)
        (by rw [h1.vBg_eq, hI.vBg i, b32_zero_num])
        (by rw [h1.vBg_eq, hI.vBg i, b32_zero_num]; norm_num)
      have hZ := (hS.2.2.2.2.2.2.2.1 (Or.inr (h1.eBg_zero i))).1
      exact ⟨hR.2.2.2.1, (hR.2.2.2.2.1.trans hZ).trans (by rw [h1.vBg_eq, hI.vBg i, b32_zero_num])⟩,
    fun i hi => by
      dsimp only
      have hR := hRecI i hi
      have hEB := h1.eBv_props i hi; have hGB := g0Val_all_bounds i hi
      have hEA : |numerical32 (getB32 s1.mem.traces.eBv i)| ≤ 51 / 100 := by
        have h := abs_le.mp hEB.2
        rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2.2]
      have hBv0 : numerical32 (getB32 s1.mem.params.bv i) = 0 := by
        rw [h1.mem_params_eq, hI.bv i, b32_zero_num]
      have hBvE := hR.2.2.2.2.2.2.1; rw [hBv0, zero_add, h1.vBv_eq, hI.vBv i] at hBvE
      have hVBvE := hR.2.2.2.2.2.2.2.2.2; rw [h1.vBv_eq, hI.vBv i] at hVBvE
      set j1 : ℚ := if i % 2 = 0 then percW0 seed a0 i
                    else percOddC seed a0 i + percOddM seed a0 i
      have hJ1B : |j1| ≤ if decide (i % 2 = 0) then 9 / 100 else 57 / 1000 := by
        dsimp only [j1]
        by_cases hEv : i % 2 = 0
        · rw [ite_eq_left hEv, decide_eq_true hEv]; simp only [↓reduceIte]
          exact (percW0_abs_le seed a0 i hi).trans (by norm_num)
        · rw [ite_eq_right hEv, decide_eq_false hEv]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hC := abs_le.mp (percOddC_abs_le seed a0 i hi)
          have hM := abs_le.mp (percOddM_abs_le seed a0 i hi)
          rw [abs_le]; constructor <;> linarith only [hC.1, hC.2, hM.1, hM.2]
      have hA := perc_step1_param_approx rPos rew (getB32 jPrev1 i) (getB32 s1.mem.traces.eBv i)
        (getB32 rec1.params.bv i) (getB32 rec1.traces.vBv i) j1 (g0Val i) (decide (i % 2 = 0))
        hTd1F hTd1Val (hJPB i hi).1 (hJPB i hi).2.1 hEB.1 hEA hJ1B
        (by rw [abs_of_nonneg (by linarith only [hGB.1])]; linarith only [hGB.2.2])
        (by by_cases hEv : i % 2 = 0
            · rw [decide_eq_true hEv]; simp only [↓reduceIte]
              dsimp only [j1]; rw [ite_eq_left hEv]; exact (hJP i hi).2.1 hEv
            · rw [decide_eq_false hEv]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact (hJPB i hi).2.2)
        hEB.2 ⟨hBvE, hVBvE⟩
      dsimp only at hA
      have hIte : (if decide (i % 2 = 0) = true then (2 / 10000000 : ℚ) else 12 / 10000000) =
          if i % 2 = 0 then 2 / 10000000 else 12 / 10000000 := by
        by_cases hEv : i % 2 = 0 <;> simp [hEv]
      rw [hIte] at hA
      exact ⟨hR.2.2.2.2.2.1, hA.1, hA.2.1, hR.2.2.2.2.2.2.2.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩,
    fun u k hu hk => by
      dsimp only
      have hR := hRecUK u k hu hk
      have hEW := h1.eWv_props u k hu hk; have hGB := g0Val_all_bounds u hu
      have hWv0 : numerical32 (getB32 s1.mem.params.wv (u * 16 + k)) = 0 := by
        rw [h1.mem_params_eq, hI.wv _, b32_zero_num]
      have hWvE := hR.2.1; rw [hWv0, zero_add, h1.vWv_eq, hI.vWv _] at hWvE
      have hVWvE := hR.2.2.2.2.2; rw [h1.vWv_eq, hI.vWv _] at hVWvE
      by_cases hK0 : percSlotKind u k = 0
      · have hWZ := hR.2.2.2.1 hK0
        have hS := slotStepUpdate_perc_props rew (getB32 jPrev1 u)
          (getB32 s1.mem.traces.eWv (u * 16 + k)) .zero hTd1F (by rw [hTd1Abs]; norm_num)
          (hJPB u hu).1 ((hJPB u hu).2.1.trans (by norm_num)) (hEW.2.1 hK0).1
          (by rw [(hEW.2.1 hK0).2, abs_zero]; norm_num) b32_zero_fin
          (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
        have hVZ : IsZero32 (getB32 rec1.traces.vWv (u * 16 + k)) := by
          have hZ := (hS.2.2.2.2.2.2.2.1 (Or.inr (hEW.2.1 hK0))).1
          rw [b32_zero_num] at hZ; exact ⟨hR.2.2.2.2.1, hVWvE.trans hZ⟩
        refine ⟨hR.1, by rw [hWZ, b32_zero_num, abs_zero]; norm_num, fun _ => ⟨hWZ, hVZ⟩,
          fun hNe => absurd hK0 hNe, hR.2.2.2.2.1, by rw [hVZ.2], by rw [hVZ.2]; norm_num⟩
      · have hE1 := hEW.2.2 hK0
        have hEA : |numerical32 (getB32 s1.mem.traces.eWv (u * 16 + k))| ≤ 51 / 100 := by
          have h := abs_le.mp hE1; rw [cPos32_num] at h
          rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2.2]
        set j1 : ℚ := if u % 2 = 0 then percW0 seed a0 u
                      else percOddC seed a0 u + percOddM seed a0 u
        have hJ1B : |j1| ≤ if decide (u % 2 = 0) then 9 / 100 else 57 / 1000 := by
          dsimp only [j1]
          by_cases hEv : u % 2 = 0
          · rw [ite_eq_left hEv, decide_eq_true hEv]; simp only [↓reduceIte]
            exact (percW0_abs_le seed a0 u hu).trans (by norm_num)
          · rw [ite_eq_right hEv, decide_eq_false hEv]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hC := abs_le.mp (percOddC_abs_le seed a0 u hu)
            have hM := abs_le.mp (percOddM_abs_le seed a0 u hu)
            rw [abs_le]; constructor <;> linarith only [hC.1, hC.2, hM.1, hM.2]
        have hA := perc_step1_param_approx rPos rew (getB32 jPrev1 u)
          (getB32 s1.mem.traces.eWv (u * 16 + k)) (getB32 rec1.params.wv (u * 16 + k))
          (getB32 rec1.traces.vWv (u * 16 + k)) j1 (g0Val u * numerical32 cPos32)
          (decide (u % 2 = 0)) hTd1F hTd1Val (hJPB u hu).1 (hJPB u hu).2.1 hEW.1 hEA hJ1B
          (by rw [cPos32_num, abs_of_nonneg (by linarith only [hGB.1])]; linarith only [hGB.2.2])
          (by by_cases hEv : u % 2 = 0
              · rw [decide_eq_true hEv]; simp only [↓reduceIte]
                dsimp only [j1]; rw [ite_eq_left hEv]; exact (hJP u hu).2.1 hEv
              · rw [decide_eq_false hEv]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact (hJPB u hu).2.2)
          hE1 ⟨hWvE.trans (by norm_num), hVWvE⟩
        dsimp only at hA
        have hIte : (if decide (u % 2 = 0) = true then (2 / 10000000 : ℚ) else 12 / 10000000) =
            if u % 2 = 0 then 2 / 10000000 else 12 / 10000000 := by
          by_cases hEv : u % 2 = 0 <;> simp [hEv]
        rw [hIte] at hA
        exact ⟨hR.1, hA.1, fun h0 => absurd h0 hK0, fun _ => ⟨hA.2.1, hA.2.2.2.2⟩,
          hR.2.2.2.2.1, hA.2.2.1, hA.2.2.2.1⟩,
    fun u k1 k2 hu hk1 hk2 hK1 hK2 => by
      have hR1 := hRecUK u k1 hu hk1
      have hR2 := hRecUK u k2 hu hk2
      have hES := h1.eWv_sym u k1 k2 hu hk1 hk2 hK1 hK2
      have hVS : getB32 s1.mem.traces.vWv (u * 16 + k1) =
          getB32 s1.mem.traces.vWv (u * 16 + k2) := by rw [h1.vWv_eq, hI.vWv, hI.vWv]
      have hW10 : numerical32 (getB32 s1.mem.params.wv (u * 16 + k1)) = 0 := by
        rw [h1.mem_params_eq, hI.wv, b32_zero_num]
      have hW20 : numerical32 (getB32 s1.mem.params.wv (u * 16 + k2)) = 0 := by
        rw [h1.mem_params_eq, hI.wv, b32_zero_num]
      have hE1 := hR1.2.1; rw [hW10, zero_add, hES, hVS] at hE1
      have hE2 := hR2.2.1; rw [hW20, zero_add] at hE2
      have h1' := abs_le.mp hE1; have h2' := abs_le.mp hE2
      exact ⟨by rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2],
        by rw [hR1.2.2.2.2.2, hR2.2.2.2.2.2, hES, hVS]⟩⟩

theorem perc_step1_rec_traces (seed : UInt64) (a0 : Fin 2)
    (s1 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h1 : PercInv1 seed a0 s1)
    (rec1 : Acorn.Cslu.RecState) (obs1 fwdG fwdV fwdH : Array Binary32)
    (hRec1Eq : rec1.traces.eBg = s1.mem.traces.eBg ∧ rec1.traces.eBv = s1.mem.traces.eBv ∧
      rec1.traces.eWg = s1.mem.traces.eWg ∧ rec1.traces.eWv = s1.mem.traces.eWv ∧
      rec1.dyn = s1.mem.dyn ∧ rec1.wiring = s1.mem.wiring)
    (hObs1 : ∀ i, getB32 obs1 i =
      if 32 ≤ i ∧ i < 36 then cNeg32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hFR : ∀ i, i < 16 →
      getB32 fwdG i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      getB32 fwdV i = .zero)
    (rec3 : Acorn.Cslu.RecState)
    (hRec3Def : rec3 = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec1 obs1 fwdG fwdV fwdH).val) :
    (rec3.traces.eBg.size = 16 ∧ rec3.traces.eBv.size = 16 ∧
      rec3.traces.eWg.size = 256 ∧ rec3.traces.eWv.size = 256) ∧
    (rec3.params = rec1.params ∧ rec3.traces.vBg = rec1.traces.vBg ∧
      rec3.traces.vBv = rec1.traces.vBv ∧ rec3.traces.vWg = rec1.traces.vWg ∧
      rec3.traces.vWv = rec1.traces.vWv) ∧
    (∀ i, IsZero32 (getB32 rec3.traces.eBg i)) ∧
    (∀ idx, IsZero32 (getB32 rec3.traces.eWg idx)) ∧
    (∀ i, i < 16 → (getB32 rec3.traces.eBv i).Finite ∧
      |numerical32 (getB32 rec3.traces.eBv i) - g0Val i * (2 - g0Val i)| ≤ 5 / 100000) ∧
    (∀ u k, u < 16 → k < 16 →
      (getB32 rec3.traces.eWv (u * 16 + k)).Finite ∧
      (percSlotKind u k = 0 → IsZero32 (getB32 rec3.traces.eWv (u * 16 + k))) ∧
      (percSlotKind u k = 1 →
        |numerical32 (getB32 rec3.traces.eWv (u * 16 + k)) -
          (-(g0Val u * g0Val u * numerical32 cPos32))| ≤ 5 / 100000) ∧
      (percSlotKind u k = 2 →
        |numerical32 (getB32 rec3.traces.eWv (u * 16 + k)) -
          g0Val u * (2 - g0Val u) * numerical32 cPos32| ≤ 5 / 100000)) := by
  have hI := cslu_init_perc_props seed
  have hESz1 : rec1.traces.eBg.size = 16 ∧ rec1.traces.eBv.size = 16 ∧
      rec1.traces.eWg.size = 256 ∧ rec1.traces.eWv.size = 256 := by
    rw [hRec1Eq.1, hRec1Eq.2.1, hRec1Eq.2.2.1, hRec1Eq.2.2.2.1]; exact h1.eSizes
  have hRec3 := recAdvance_perc_zero_vh rec1 obs1 fwdG fwdV fwdH false hESz1
    (fun u k hu hk => by rw [hRec1Eq.2.2.2.2.2, h1.mem_inIdx_eq]; exact hI.inIdx u k hu hk)
    hObs1 (fun i _ => by rw [hRec1Eq.2.2.2.2.1]; exact h1.hCur_zero i)
    (fun i hi => (hFR i hi).1) (fun i hi => (hFR i hi).2)
    (fun i _ => by rw [hRec1Eq.1]; exact h1.eBg_zero i)
    (fun idx _ => by rw [hRec1Eq.2.2.1]; exact h1.eWg_zero idx)
  dsimp only at hRec3
  rw [← hRec3Def] at hRec3
  obtain ⟨hE1, hE2, hE3, hE4, hPEq, _, hV1, hV2, hV3, hV4, _, hBgZ, hWgZ, hEBv, hEWv⟩ := hRec3
  refine ⟨⟨hE1, hE2, hE3, hE4⟩, ⟨hPEq, hV1, hV2, hV3, hV4⟩, hBgZ, hWgZ,
    fun i hi => by
      rw [hEBv i hi, hRec1Eq.2.1]
      have hEB := h1.eBv_props i hi; have hGB := g0Val_all_bounds i hi
      have hGF := unitAct32_gate_init_fin i hi
      have hGVal : numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) =
          g0Val i := rfl
      have hE1B : |numerical32 (getB32 s1.mem.traces.eBv i)| ≤ 4 := by
        have h := abs_le.mp hEB.2
        rw [abs_le]; constructor <;> linarith only [h.1, h.2, hGB.1, hGB.2]
      have hP := rtrlTrace32_small_props (getB32 s1.mem.traces.eBv i)
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
        hEB.1 hGF hGF hE1B (by rw [hGVal]; linarith only [hGB.1])
        (by rw [hGVal]; linarith only [hGB.2])
        (by rw [hGVal, abs_of_nonneg (by linarith only [hGB.1])]; linarith only [hGB.2])
      refine ⟨hP.1, ?_⟩
      have hEQ : |numerical32 (Acorn.Cslu.rtrlTrace32 (getB32 s1.mem.traces.eBv i)
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
          (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))) -
          ((1 - g0Val i) * numerical32 (getB32 s1.mem.traces.eBv i) + g0Val i)| ≤ 1 / 100000 := by
        have hE := hP.2.1; rw [hGVal] at hE
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hE)
      have h1' := abs_le.mp hEQ; have h2' := abs_le.mp hEB.2
      have hAlg : (1 - g0Val i) * g0Val i + g0Val i = g0Val i * (2 - g0Val i) := by ring
      have hOm : 0 ≤ 1 - g0Val i ∧ 1 - g0Val i ≤ 1 := by
        constructor <;> linarith only [hGB.1, hGB.2]
      rw [abs_le]; constructor <;> nlinarith only [h1'.1, h1'.2, h2'.1, h2'.2, hAlg, hOm.1, hOm.2],
    fun u k hu hk => by
      have hW := hEWv u k hu hk
      rw [hW.1, hRec1Eq.2.2.2.1]
      have hEW := h1.eWv_props u k hu hk
      exact perc_step1_eWv_slot u k hu (getB32 s1.mem.traces.eWv (u * 16 + k)) _ hEW.1
        (fun h0 => ⟨hEW.2.1 h0, hW.2.1 h0⟩) hEW.2.2
        (fun h1' => by
          have hL := hW.2.2.1 h1'
          simp only [cSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hL
          exact ⟨hL.1, hL.2.trans (by norm_num)⟩)
        (fun h2' => ⟨(hW.2.2.2 h2').1, (hW.2.2.2 h2').2.trans (by norm_num)⟩)⟩



end AcornVerif.V2.CsluPerceivingSteps
