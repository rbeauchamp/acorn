module

public import AcornVerif.V2.CsluPerceivingStepsPart5b1
public import AcornVerif.V2.CsluPerceivingSelectPart1b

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

theorem perc_step2_rec_fwd_and_q (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2)
    (obs2 : Array Binary32) (hObs2 : ∀ i, getB32 obs2 i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s2.mem obs2).val
    let fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
      fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwdBank.1
      fwdRec.2.2).val
    let qAct := getB32 qVals (otherFin2 a0).val
    (∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      (getB32 fwdRec.2.1 i).Finite ∧ |numerical32 (getB32 fwdRec.2.1 i)| ≤ 5025 / 100000 ∧
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤ g0Val i * (503 / 10000) ∧
      (i % 2 = 0 →
        -(1 / 10000) * (|percW0 seed a0 i| * g0Val i) - 2 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i) ∧
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (31 / 1000) * |percW0 seed a0 i| * g0Val i ≤
            rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i))) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i;
        -(1 / 10000) * (|j1| * g0Val i) - 2 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i))) ∧
    (∀ u, u < 64 →
      (getB32 fwdBank.1 u = .zero ∨ getB32 fwdBank.1 u = ⟨0x80000000⟩) ∧
      getB32 fwdBank.2.1 u = .zero ∧
      (getB32 fwdBank.2.2 u).Finite ∧ (u < 32 → getB32 fwdBank.2.2 u = .zero)) ∧
    qAct.Finite ∧ -(52 / 10000) ≤ rSign rPos * numerical32 qAct ∧
    rSign rPos * numerical32 qAct ≤ 2 / 10000 := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let a1 := otherFin2 a0
  have hI := cslu_init_perc_props seed
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s2.mem obs2).val
  have hRecProps := perc_step2_rec_fwd seed a0 rPos s2 h2 obs2 hObs2
  dsimp only at hRecProps
  set fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
    fwdRec.2.2).val
  have hBankProps : ∀ u, u < 64 →
      (getB32 fwdBank.1 u = .zero ∨ getB32 fwdBank.1 u = ⟨0x80000000⟩) ∧
      getB32 fwdBank.2.1 u = .zero ∧
      (getB32 fwdBank.2.2 u).Finite ∧ (u < 32 → getB32 fwdBank.2.2 u = .zero) := by
    intro u hu
    have hGet := forwardBankCslu_get s2 obs2 fwdRec.2.2 (by rw [h2.cfg_eq]; rfl) u hu
    dsimp only at hGet
    by_cases h32 : u < 32
    · rw [ite_eq_left h32, h2.cfg_eq] at hGet
      have hP0 := forwardPool0Unit_zero_bias_exact s2.sparse obs2 u hObs2 (h2.valB_zero u)
        ((h2.gateB_props u hu).2.2.1 h32)
      have hF1 : getB32 fwdBank.1 u = _ := congrArg Prod.fst hGet
      have hF2 : getB32 fwdBank.2.1 u = _ := congrArg (fun p => p.2.1) hGet
      have hF3 : getB32 fwdBank.2.2 u = _ := congrArg (fun p => p.2.2) hGet
      rw [hF1, hF2, hF3]
      exact ⟨hP0.1, hP0.2.1, by rw [hP0.2.2]; exact b32_zero_fin, fun _ => hP0.2.2⟩
    · rw [ite_eq_right h32, h2.cfg_eq] at hGet
      have hP1 := forwardPool1Unit_zeroObs_exact s2.sparse s2.cross obs2 fwdRec.2.2 u
        (h2.valB_zero u) (hObs2 _)
        ⟨(h2.gateB_props u hu).1, (h2.gateB_props u hu).2.1.trans (by norm_num)⟩
        (fun i hi => ⟨(h2.gwMem_eq (u - 32) i (by omega) hi).1, by
          rw [(h2.gwMem_eq (u - 32) i (by omega) hi).2]
          exact (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
        (fun i hi => ⟨(hRecProps i hi).2.2.2.1, (hRecProps i hi).2.2.2.2.1.trans (by
          have hG0 := g0Val_all_bounds i hi; linarith only [hG0.2.2])⟩)
      have hF1 : getB32 fwdBank.1 u = _ := congrArg Prod.fst hGet
      have hF2 : getB32 fwdBank.2.1 u = _ := congrArg (fun p => p.2.1) hGet
      have hF3 : getB32 fwdBank.2.2 u = _ := congrArg (fun p => p.2.2) hGet
      rw [hF1, hF2, hF3]
      exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, fun h => absurd h h32⟩
  have hQDec := evalQValuesCslu_exact_decomp s2 obs2 fwdBank.1 fwdRec.2.2 a1 h2.cfg_eq
    ⟨by rw [h2.wBias_a1]; exact b32_zero_fin,
      by rw [h2.wBias_a1, b32_zero_num, abs_zero]; norm_num⟩
    (fun i hi => ⟨by rw [h2.wLin_a1 i hi]; exact b32_zero_fin,
      by rw [h2.wLin_a1 i hi, b32_zero_num, abs_zero]; norm_num⟩)
    (fun i _ => ⟨by rw [hObs2 i]; exact b32_zero_fin,
      by rw [hObs2 i, b32_zero_num, abs_zero]; norm_num⟩)
    (fun u hu => by
      by_cases h32 : u < 32
      · rw [h2.wNl_p0_a1 u h32]
        exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · have hW := h2.wNl_p1 a1 u (by omega) hu
        refine ⟨hW.1, ?_⟩; rw [hW.2.1]; unfold percWNl0
        rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1
        · rw [h0, Nat.zero_mul, Nat.zero_add]
          exact (hI.wNlP1 u (by omega) hu).2.2.1.trans (by norm_num)
        · rw [h1, Nat.one_mul]
          exact (hI.wNlP1 u (by omega) hu).2.2.2.1.trans (by norm_num))
    (fun u hu => by
      rcases (hBankProps u hu).1 with h | h <;> rw [h]
      · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · exact ⟨by decide, by rw [negZero32_num_s, abs_zero]; norm_num⟩)
    (fun i hi => ⟨(h2.wMem_eq a1 i hi).1, by
      rw [(h2.wMem_eq a1 i hi).2.1]
      exact (percW0_abs_le seed a1 i hi).trans (by norm_num)⟩)
    (fun i hi => ⟨(hRecProps i hi).2.2.2.1, (hRecProps i hi).2.2.2.2.1.trans (by
      have hG0 := g0Val_all_bounds i hi; linarith only [hG0.2.2])⟩)
  dsimp only at hQDec
  have hLin0 : (∑ i ∈ Finset.range 64,
      numerical32 (getB32 s2.head.wLin (a1.val * 64 + i)) * numerical32 (getB32 obs2 i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hObs2 i, b32_zero_num, mul_zero]
  have hNl0 : (∑ u ∈ Finset.range 64,
      numerical32 (getB32 s2.head.wNl (a1.val * 64 + u)) * numerical32 (getB32 fwdBank.1 u)) = 0 :=
    Finset.sum_eq_zero fun u hu => by
      rcases (hBankProps u (Finset.mem_range.mp hu)).1 with h0 | h1
      · rw [h0, b32_zero_num, mul_zero]
      · rw [h1, negZero32_num_s, mul_zero]
  have hWB0 : numerical32 (getB32 s2.head.wBias a1.val) = 0 := by rw [h2.wBias_a1, b32_zero_num]
  set memSum : ℚ := ∑ i ∈ Finset.range 16,
    numerical32 (getB32 s2.memHead.wMem (a1.val * 16 + i)) * numerical32 (getB32 fwdRec.2.2 i)
  have hMemEven : memSum = ∑ k ∈ Finset.range 8,
      percW0 seed a1 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by
    have hPair : ∀ n, n ≤ 8 →
        ∑ i ∈ Finset.range (2 * n),
          numerical32 (getB32 s2.memHead.wMem (a1.val * 16 + i)) *
            numerical32 (getB32 fwdRec.2.2 i) =
        ∑ k ∈ Finset.range n,
          percW0 seed a1 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
        have hOddZ := (h2.wMem_eq a1 (2 * n + 1) (by omega)).2.2.1 (by omega)
        have hEvEq := (h2.wMem_eq a1 (2 * n) (by omega)).2.1
        rw [hOddZ, b32_zero_num, zero_mul, add_zero, hEvEq]
    exact hPair 8 le_rfl
  have hMemLo : -(51 / 10000) ≤ rSign rPos * memSum := by
    have hAbs : |rSign rPos * memSum| ≤ 51 / 10000 := by
      rw [abs_mul, rSign_abs, one_mul, hMemEven]
      calc |∑ k ∈ Finset.range 8, _|
          ≤ ∑ k ∈ Finset.range 8,
              |percW0 seed a1 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range 8, ((4452 / 1000000) * g0Val (2 * k)) :=
            Finset.sum_le_sum fun k hk => by
              have hk8 := Finset.mem_range.mp hk
              rw [abs_mul]
              have hW := percW0_abs_le seed a1 (2 * k) (by omega)
              have hH := (hRecProps (2 * k) (by omega)).2.2.2.2.1
              have hG0 := (g0Val_all_bounds (2 * k) (by omega)).1
              have hP := mul_le_mul hW hH (abs_nonneg _) (by norm_num)
              nlinarith only [hP, hG0]
        _ = (4452 / 1000000) * ∑ k ∈ Finset.range 8, g0Val (2 * k) := by rw [← Finset.mul_sum]
        _ ≤ 51 / 10000 := by linarith only [sum_g0Val_even_le]
    exact (abs_le.mp hAbs).1
  have hMemHi : rSign rPos * memSum ≤ 1 / 10000 := by
    rw [hMemEven, Finset.mul_sum]
    calc ∑ k ∈ Finset.range 8,
          rSign rPos * (percW0 seed a1 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)))
        ≤ ∑ k ∈ Finset.range 8, ((1 / 100000) * g0Val (2 * k) + 2 / 1000000) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk
            have hOC := percW0_other_close seed a0 (2 * k) (by omega)
            have hR := hRecProps (2 * k) (by omega)
            have hEvLo := (hR.2.2.2.2.2.1 (by omega)).1
            have hG0 := (g0Val_all_bounds (2 * k) (by omega)).1
            have hDiff : |rSign rPos * (percW0 seed a0 (2 * k) + percW0 seed a1 (2 * k)) *
                numerical32 (getB32 fwdRec.2.2 (2 * k))| ≤ (1 / 1000000) * g0Val (2 * k) := by
              rw [abs_mul, abs_mul, rSign_abs, one_mul]
              have hP := mul_le_mul hOC.2.2 hR.2.2.2.2.1 (abs_nonneg _) (by norm_num)
              nlinarith only [hP, hG0]
            have hD := (abs_le.mp hDiff).2
            have hW0B : |percW0 seed a0 (2 * k)| * g0Val (2 * k) ≤ (885 / 10000) * g0Val (2 * k) :=
              mul_le_mul_of_nonneg_right hOC.1 (by linarith only [hG0])
            have hId : rSign rPos * (percW0 seed a1 (2 * k) *
                numerical32 (getB32 fwdRec.2.2 (2 * k))) =
                -(rSign rPos * percW0 seed a0 (2 * k) *
                  numerical32 (getB32 fwdRec.2.2 (2 * k))) +
                rSign rPos * (percW0 seed a0 (2 * k) + percW0 seed a1 (2 * k)) *
                  numerical32 (getB32 fwdRec.2.2 (2 * k)) := by ring
            linarith only [hId, hEvLo, hD, hW0B, hG0]
      _ = (1 / 100000) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) + 16 / 1000000 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; norm_num
      _ ≤ 1 / 10000 := by linarith only [sum_g0Val_even_le]
  have hQErr : |rSign rPos * numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted
      Acorn.Cslu.defaultCsluOps s2 obs2 fwdBank.1 fwdRec.2.2).val a1.val) -
      rSign rPos * memSum| ≤ 1 / 10000 := by
    have h1 := hQDec.2
    rw [hWB0, hLin0, hNl0, zero_add, zero_add, zero_add] at h1
    rw [← mul_sub, abs_mul, rSign_abs, one_mul]
    exact h1
  have hQE := abs_le.mp hQErr
  exact ⟨hRecProps, hBankProps, hQDec.1,
    by linarith only [hQE.1, hMemLo], by linarith only [hQE.2, hMemHi]⟩

end AcornVerif.V2.CsluPerceivingSteps
