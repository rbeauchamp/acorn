module

public import AcornVerif.V2.CsluZeroObsPart3a
public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluRegimeShiftPart6a

@[expose] public section

namespace AcornVerif.V2.CsluRegimeShift

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs

theorem cslu_rs_step6_pad {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 same s6 pr6) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let p6 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 p6
    r7.1 = a2 ∧ RsCsluState7 seed a0 hit1 same r7.2 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let p6 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
  set r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 p6
  set s7 := r7.2
  set obs6 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
    s6.cfg.baseCfg p6.obs).val
  set fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs6).val
  set fwdB6 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwd6.2.2).val
  set td6 := (admit32 (Binary32.zero.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwdB6.1
        fwd6.2.2).val a2.val)).sub pr6.base.qVal))).project ⟨0x43800000⟩
  obtain ⟨hAct6, hInv7, hRng7Step, hCnt7Step, hHCur7Eq, hBv7Step, hS6MemWMem, hS6MemParams,
    hTd6F, hTd6Abs, hWBias7Gap, hBias7All, hF6Fwd⟩ := cslu_rs_step6_pad_head hSt6
  have hUpdM6 := updateMemHead_zeroObs_detail binaryProbeWireInterface s6.head s6.memHead pr6 td6
    hSt6.inv.betaMem_size hSt6.inv.wMem_size hTd6F (hTd6Abs.trans (by norm_num))
    (fun i hi => by
      rw [hSt6.prPrevH]
      by_cases hEv : i % 2 = 0
      · exact ⟨(hSt6.hCur i hi hEv).1, (hSt6.hCur i hi hEv).2.2.trans (by norm_num)⟩
      · exact ⟨(hSt6.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt6.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hO => by rw [hSt6.prPrevH]; exact hSt6.inv.hCur_odd_zero i hO)
    (fun i hi => ⟨(hSt6.betaMem pr6.base.action i hi).1,
      by linarith [(hSt6.betaMem pr6.base.action i hi).2.1],
      by linarith [(hSt6.betaMem pr6.base.action i hi).2.2]⟩)
    (fun i hi => ⟨hSt6.inv.wMem_finite _, by
      by_cases hEv : i % 2 = 0
      · have hW0 :=
        (csluInit_fields binaryProbeWireInterface seed).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (pr6.base.action.val * 16 + i)
        have hD := abs_le.mp (hSt6.wMemA2 i hi hEv)
        rw [hSt6.prAct]
        have hIU : initGateUpper i ≤ 1 / 2 := by
          have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
              i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
          unfold initGateUpper; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
        have hW0' := abs_le.mp hW0.2; rw [hSt6.prAct] at hW0'; rw [abs_le]; constructor <;> linarith
      · rw [(hSt6.inv.wMem_odd_zero _ i hi (by omega)).2, abs_zero]; norm_num⟩)
  have hWMem7Oth : ∀ i, i < 16 →
      numerical32 (getB32 s7.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i)) := fun i hi => by
    rw [hS6MemWMem]
    have hEq := (hUpdM6.1 (otherFin2 a2) (by rw [hSt6.prAct]; exact otherFin2_ne a2) i hi).1
    exact (congrArg numerical32 hEq).trans (hSt6.wMemOth i hi)
  have hWMem7A2 : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤ (162 / 10000) * initGateUpper i +
          4 / 100000 := by
    intro i hi hEv
    rw [hS6MemWMem]
    have h1 := (hUpdM6.2 i hi).2.2.2.2; rw [hSt6.prAct, hSt6.prPrevH] at h1
    have hHC := (hSt6.hCur i hi hEv).2.1
    have hIU : 0 ≤ initGateUpper i := by
      linarith [(g0Val_bounds i hi hEv).1, (g0Val_bounds i hi hEv).2.1]
    have hProd : 2 / 100 * |numerical32 td6| * |numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        2 / 100 * ((7 / 10) * (570 / 1000 * initGateUpper i)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hTd6Abs hHC (abs_nonneg _) (by norm_num)) (by norm_num)
    have hArith : ∀ (x y z p g : ℚ),
        |x - y| ≤ p + 1 / 100000 →
        |y - z| ≤ 82 / 10000 * g + 3 / 100000 →
        p ≤ 2 / 100 * ((7 / 10) * (570 / 1000 * g)) →
        0 ≤ g →
        |x - z| ≤ 162 / 10000 * g + 4 / 100000 := by
      intro x y z p g hxy hyz hp hg
      have h1' := abs_le.mp hxy; have h2' := abs_le.mp hyz
      rw [abs_le]; constructor <;> linarith
    exact hArith _ _ _ _ _ h1 (hSt6.wMemA2 i hi hEv) hProd hIU
  have hWMem7B : ∀ idx, |numerical32 (getB32 s7.memHead.wMem idx)| ≤ 1 / 10 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hEv : (idx % 16) % 2 = 0
      · let aIdx : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = aIdx.val * 16 + (idx % 16) by dsimp only [aIdx]; omega]
        have hW0 := hInitW (idx % 16) (by omega) hEv
        have hW0B : |numerical32 (getB32 wMem0 (aIdx.val * 16 + (idx % 16)))| ≤ 885 / 10000 := by
          have hC : aIdx.val = 0 ∨ aIdx.val = 1 := by omega
          rcases hC with h0 | h1 <;> [rw [h0]; rw [h1]]
          · simpa using hW0.2.2.1
          · simpa using hW0.2.2.2.1
        rcases fin2_eq_or_eq_other a2 aIdx with hA | hA
        · rw [hA] at hW0B ⊢
          have hD := abs_le.mp (hWMem7A2 (idx % 16) (by omega) hEv)
          have hIU : initGateUpper (idx % 16) ≤ 1 / 2 := by
            have hC : (idx % 16) / 2 = 0 ∨ (idx % 16) / 2 = 1 ∨ (idx % 16) / 2 = 2 ∨
                (idx % 16) / 2 = 3 ∨ (idx % 16) / 2 = 4 ∨ (idx % 16) / 2 = 5 ∨
                (idx % 16) / 2 = 6 ∨ (idx % 16) / 2 = 7 := by omega
            unfold initGateUpper
            rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
          have hB0 := abs_le.mp hW0B; rw [abs_le]; constructor <;> linarith
        · rw [hA] at hW0B ⊢; rw [hWMem7Oth (idx % 16) (by omega)]
          exact hW0B.trans (by norm_num)
      · have hZ := hInv7.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)
        rw [show idx = (idx / 16) * 16 + (idx % 16) by omega, hZ.2, abs_zero]; norm_num
    · unfold getB32
      rw [dite_eq_right (by rw [hInv7.wMem_size]; exact hLt), zero32_val, abs_zero]
      norm_num
  have hBg7 : ∀ i, i < 16 → i % 2 = 0 → (getB32 s7.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s7.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        2510 / 10000 := by
    intro i hi hEv
    have hJP6 := computeJPrev_zeroObs_exact binaryProbeWireInterface s6.memHead.wMem s6.head.wNl
      s6.cross.gateWMem pr6.base.pPre pr6.base.qPre pr6.base.action.val
      hSt6.inv.wMem_finite (fun idx => by
        by_cases hLt : idx < 32
        · by_cases hE : (idx % 16) % 2 = 0
          · let aIdx : Fin 2 := ⟨idx / 16, by omega⟩
            rw [show idx = aIdx.val * 16 + (idx % 16) by dsimp only [aIdx]; omega]
            have hW0 := hInitW (idx % 16) (by omega) hE
            have hW0B : |numerical32 (getB32 wMem0 (aIdx.val * 16 + (idx % 16)))| ≤ 885 / 10000 :=
              by
              have hC : aIdx.val = 0 ∨ aIdx.val = 1 := by omega
              rcases hC with h0 | h1 <;> [rw [h0]; rw [h1]]
                <;> [simpa using hW0.2.2.1; simpa using hW0.2.2.2.1]
            rcases fin2_eq_or_eq_other a2 aIdx with hA | hA
            · rw [hA] at hW0B ⊢; have hD := abs_le.mp (hSt6.wMemA2 (idx % 16) (by omega) hE)
              have hIU : initGateUpper (idx % 16) ≤ 1 / 2 := by
                have hC : (idx % 16) / 2 = 0 ∨ (idx % 16) / 2 = 1 ∨ (idx % 16) / 2 = 2 ∨
                    (idx % 16) / 2 = 3 ∨ (idx % 16) / 2 = 4 ∨ (idx % 16) / 2 = 5 ∨
                    (idx % 16) / 2 = 6 ∨ (idx % 16) / 2 = 7 := by omega
                unfold initGateUpper
                rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
              have hB0 := abs_le.mp hW0B; rw [abs_le]; constructor <;> linarith
            · rw [hA] at hW0B ⊢; rw [hSt6.wMemOth (idx % 16) (by omega)]
              exact hW0B.trans (by norm_num)
          · rw [show idx = (idx / 16) * 16 + (idx % 16) by omega,
                (hSt6.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)).2, abs_zero]
            norm_num
        · unfold getB32
          rw [dite_eq_right (by rw [hSt6.inv.wMem_size]; exact hLt), zero32_val, abs_zero]
          norm_num)
      hSt6.inv.wNl_finite hSt6.inv.gateWMem_finite (hSt6.inv.prev_inv pr6 hSt6.prev).2.2.1
    have hRL6 := recLearn_zeroObs_step_detail binaryProbeWireInterface s6.mem _ td6
      hSt6.inv.bv_size hSt6.inv.bg_size hSt6.inv.vBg_size hSt6.inv.vBv_size
      hSt6.inv.vWg_size hSt6.inv.vWv_size hSt6.inv.eWg_zero hSt6.inv.eWv_zero
      hSt6.inv.vWg_zero hSt6.inv.vWv_zero
      (fun j hj hO => ⟨(hJP6 j hj).1,
        by rw [(hJP6 j hj).2]; exact (hSt6.inv.wMem_odd_zero _ _ hj hO).2⟩)
      (fun j hj hJEv => ⟨(hJP6 j hj).1, by
        rw [(hJP6 j hj).2, hSt6.prAct]
        have hW0 := s0Sign_wMem0 a0 hit1 wMem0 hInitW j hj hJEv
        have hD := abs_le.mp (hSt6.wMemA2 j hj hJEv)
        have hIU : initGateUpper j ≤ 1 / 2 := by
          have hC : j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3 ∨ j / 2 = 4 ∨
              j / 2 = 5 ∨ j / 2 = 6 ∨ j / 2 = 7 := by omega
          unfold initGateUpper; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
        have hB0 : |numerical32 (getB32 wMem0 (a2.val * 16 + j))| ≤ 885 / 10000 := by
          cases hit1 <;> simp only [a2, Bool.false_eq_true,
            ↓reduceIte] <;> [exact hW0.2.2.2.1; exact hW0.2.2.1]
        have hB0' := abs_le.mp hB0; rw [abs_le]; constructor <;> linarith⟩)
      (fun j hj hJEv => hSt6.eBg j hj hJEv)
      (fun j hj hJEv => hSt6.eBv j hj hJEv) hSt6.vBv
      (fun j hj => ⟨(hSt6.bv j hj).1, (hSt6.bv j hj).2.trans (by norm_num)⟩)
      (fun j hj => ⟨(hSt6.bg j hj).1,
        by have := abs_le.mp (hSt6.bg j hj).2; linarith [(initBgForUnit_finite_bounds j hj).2.1],
        by have := abs_le.mp (hSt6.bg j hj).2; linarith [(initBgForUnit_finite_bounds j hj).2.2]⟩)
      hTd6F (hTd6Abs.trans (by norm_num))
    have h1 := hRL6 i hi hEv
    rw [hS6MemParams]
    have hA := abs_le.mp h1.2.1; have hB := abs_le.mp (hSt6.bg i hi).2
    exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2]⟩
  have hBv7 : ∀ i, i < 16 → (getB32 s7.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s7.mem.params.bv i)| ≤ 3012 / 10000 := fun i hi => by
    have h1 := hBv7Step i hi
    have h2 := abs_le.mp h1.2; have h3 := abs_le.mp (hSt6.bv i hi).2
    exact ⟨h1.1, by rw [abs_le]; constructor <;> linarith⟩
  have hRng7 : s7.actRng = Rng.advance 14 (csluSeedToRng seed) := by
    rw [hRng7Step, hSt6.rng, ← Rng.advance_add]
  refine ⟨hAct6, ?_⟩
  exact
    { inv := hInv7
      rng := hRng7
      stepCnt := by rw [hCnt7Step, hSt6.stepCnt]
      wBiasGap := hWBias7Gap
      wBiasAll := hBias7All
      wMemOth := hWMem7Oth
      wMemA2 := hWMem7A2
      wMemB := hWMem7B
      bg := hBg7
      bv := hBv7
      hCur := fun i hi hEv => by
        have hHC := hF6Fwd i hi hEv
        have hH6Eq : getB32 s7.mem.dyn.hCur i = getB32 (Acorn.Cslu.recForwardCosted
            Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs6).val.2.2 i := by rw [hHCur7Eq]
        rw [hH6Eq]
        exact ⟨hHC.1, hHC.2.1, hHC.2.2.1, fun hBig =>
          ⟨(hHC.2.2.2.2 hBig).1, fun hSF => ((hHC.2.2.2.2 hBig).2 hSF).2⟩⟩
      bvBig := fun i hi hEv hWBig => by
        obtain ⟨hB6T, hB6F⟩ := hSt6.bigW0 i hi hEv hWBig
        have hBv6Diff := abs_le.mp (hBv7Step i hi).2
        constructor
        · intro hS
          rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
            (have hP := (hB6T hS).2; rw [hSC] at hP ⊢; simp only [one_mul, neg_mul] at hP ⊢
             linarith only [hP, hBv6Diff.1, hBv6Diff.2])
        · intro hS
          rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
            (have hP := (hB6F hS).1; rw [hSC] at hP ⊢; simp only [one_mul, neg_mul] at hP ⊢
             linarith only [hP, hBv6Diff.1, hBv6Diff.2]) }


end AcornVerif.V2.CsluRegimeShift
