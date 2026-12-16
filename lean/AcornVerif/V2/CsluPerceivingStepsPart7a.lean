module

public import AcornVerif.V2.CsluPerceivingStepsPart7a1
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

theorem perc_step3_rec_fwd_and_q (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3)
    (obs3 : Array Binary32) (hObs3 : ∀ i, getB32 obs3 i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s3.mem obs3).val
    let fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
      fwdRec.2.2).val
    let qVals3 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
      fwdBank.1 fwdRec.2.2).val
    (∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      (getB32 fwdRec.2.1 i).Finite ∧ |numerical32 (getB32 fwdRec.2.1 i)| ≤ 102 / 1000 ∧
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        g0Val i * (1 - g0Val i) * (503 / 10000) + g0Val i * (102 / 1000) + 1 / 100000 ∧
      (i % 2 = 0 →
        |percW0 seed a0 i| * |numerical32 (getB32 fwdRec.2.2 i)| ≤
          |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (503 / 10000) +
            |percW0 seed a0 i| * g0Val i * (15 / 10000) + 8 / 1000000 ∧
        -(15 / 10000) * (|percW0 seed a0 i| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i) ∧
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i) - 9 / 1000000 ≤
            rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i))) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
        let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
        -(20 / 10000) * (|j1| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) ∧
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) -
            (55 / 100000) * g0Val i - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) -
            (14 / 10000) * (|j2| * g0Val i) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)))) ∧
    (∀ u, u < 64 →
      (getB32 fwdBank.1 u = .zero ∨ getB32 fwdBank.1 u = ⟨0x80000000⟩) ∧
      getB32 fwdBank.2.1 u = .zero ∧
      (getB32 fwdBank.2.2 u).Finite ∧ (u < 32 → getB32 fwdBank.2.2 u = .zero)) ∧
    (getB32 qVals3 a0.val).Finite ∧
    621 / 10000 ≤ rSign rPos * numerical32 (getB32 qVals3 a0.val) ∧
    rSign rPos * numerical32 (getB32 qVals3 a0.val) ≤ 663 / 10000 := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hI := cslu_init_perc_props seed
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s3.mem obs3).val
  have hRecProps := perc_step3_rec_fwd seed a0 rPos s3 h3 obs3 hObs3
  dsimp only at hRecProps
  set fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
    fwdRec.2.2).val
  have hBankProps : ∀ u, u < 64 →
      (getB32 fwdBank.1 u = .zero ∨ getB32 fwdBank.1 u = ⟨0x80000000⟩) ∧
      getB32 fwdBank.2.1 u = .zero ∧
      (getB32 fwdBank.2.2 u).Finite ∧ (u < 32 → getB32 fwdBank.2.2 u = .zero) := by
    intro u hu
    have hGet := forwardBankCslu_get s3 obs3 fwdRec.2.2 (by rw [h3.cfg_eq]; rfl) u hu
    dsimp only at hGet
    by_cases h32 : u < 32
    · rw [ite_eq_left h32, h3.cfg_eq] at hGet
      have hP0 := forwardPool0Unit_zero_bias_exact s3.sparse obs3 u hObs3 (h3.valB_zero u)
        ((h3.gateB_props u hu).2.2.1 h32)
      have hF1 : getB32 fwdBank.1 u = _ := congrArg Prod.fst hGet
      have hF2 : getB32 fwdBank.2.1 u = _ := congrArg (fun p => p.2.1) hGet
      have hF3 : getB32 fwdBank.2.2 u = _ := congrArg (fun p => p.2.2) hGet
      rw [hF1, hF2, hF3]
      exact ⟨hP0.1, hP0.2.1, by rw [hP0.2.2]; exact b32_zero_fin, fun _ => hP0.2.2⟩
    · rw [ite_eq_right h32, h3.cfg_eq] at hGet
      have hP1 := forwardPool1Unit_zeroObs_exact s3.sparse s3.cross obs3 fwdRec.2.2 u
        (h3.valB_zero u) (hObs3 _)
        ⟨(h3.gateB_props u hu).1, (h3.gateB_props u hu).2.1.trans (by norm_num)⟩
        (fun i hi => ⟨(h3.gwMem_eq (u - 32) i (by omega) hi).1, by
          rw [(h3.gwMem_eq (u - 32) i (by omega) hi).2]
          exact (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
        (fun i hi => ⟨(hRecProps i hi).2.2.2.1,
          (hRecProps i hi).2.2.2.2.1.trans (by
            have hG := g0Val_all_bounds i hi
            have h1 : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by
              nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
            linarith only [h1, hG.2.2])⟩)
      have hF1 : getB32 fwdBank.1 u = _ := congrArg Prod.fst hGet
      have hF2 : getB32 fwdBank.2.1 u = _ := congrArg (fun p => p.2.1) hGet
      have hF3 : getB32 fwdBank.2.2 u = _ := congrArg (fun p => p.2.2) hGet
      rw [hF1, hF2, hF3]
      exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, fun h => absurd h h32⟩
  have hQDec := evalQValuesCslu_exact_decomp s3 obs3 fwdBank.1 fwdRec.2.2 a0 h3.cfg_eq
    ⟨by rw [h3.wBias_a0]; cases rPos <;> [exact r2a2BiasNeg1_fin; exact r2a2BiasPos1_fin],
      by rw [h3.wBias_a0]; cases rPos <;>
        [simp only [Bool.false_eq_true, ↓reduceIte, r2a2BiasNeg1_num];
         simp only [↓reduceIte, r2a2BiasPos1_num]] <;> norm_num⟩
    (fun i hi => by
      rw [h3.wLin_a0 i hi]; split
      · cases rPos
        · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
        · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
      · split
        · cases rPos
          · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
          · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩
        · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩)
    (fun i _ => ⟨by rw [hObs3 i]; exact b32_zero_fin,
      by rw [hObs3 i, b32_zero_num, abs_zero]; norm_num⟩)
    (fun u hu => by
      by_cases h32 : u < 32
      · exact ⟨(h3.wNl_p0_a0 u h32).1,
          (h3.wNl_p0_a0 u h32).2.1.trans (by linarith only [percB0_le_one (by omega : u < 64)])⟩
      · have hW := h3.wNl_p1 a0 u (by omega) hu
        refine ⟨hW.1, ?_⟩; rw [hW.2]; unfold percWNl0
        rcases (by have := a0.isLt; omega : a0.val = 0 ∨ a0.val = 1) with h0 | h1
        · rw [h0, Nat.zero_mul, Nat.zero_add]
          exact (hI.wNlP1 u (by omega) hu).2.2.1.trans (by norm_num)
        · rw [h1, Nat.one_mul]
          exact (hI.wNlP1 u (by omega) hu).2.2.2.1.trans (by norm_num))
    (fun u hu => by
      rcases (hBankProps u hu).1 with h | h <;> rw [h]
      · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
      · exact ⟨by decide, by rw [negZero32_num_s, abs_zero]; norm_num⟩)
    (fun i hi => ⟨(h3.wMem_eq a0 i hi).1, by
      rw [(h3.wMem_eq a0 i hi).2.1]
      exact (percW0_abs_le seed a0 i hi).trans (by norm_num)⟩)
    (fun i hi => ⟨(hRecProps i hi).2.2.2.1,
      (hRecProps i hi).2.2.2.2.1.trans (by
        have hG := g0Val_all_bounds i hi
        have h1 : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by
          nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
        linarith only [h1, hG.2.2])⟩)
  dsimp only at hQDec
  have hLinZ : (∑ k ∈ Finset.range 64,
      numerical32 (getB32 s3.head.wLin (a0.val * 64 + k)) * numerical32 (getB32 obs3 k)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hObs3 k, b32_zero_num, mul_zero]
  have hNlZ : (∑ u ∈ Finset.range 64,
      numerical32 (getB32 s3.head.wNl (a0.val * 64 + u)) *
        numerical32 (getB32 fwdBank.1 u)) = 0 :=
    Finset.sum_eq_zero fun u hu => by
      rcases (hBankProps u (Finset.mem_range.mp hu)).1 with h | h <;>
        simp [h, b32_zero_num, negZero32_num_s]
  have hMemEven : (∑ i ∈ Finset.range 16,
      numerical32 (getB32 s3.memHead.wMem (a0.val * 16 + i)) *
        numerical32 (getB32 fwdRec.2.2 i)) =
      ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by
    have hRec : ∀ n, n ≤ 8 →
        (∑ i ∈ Finset.range (2 * n),
          numerical32 (getB32 s3.memHead.wMem (a0.val * 16 + i)) *
            numerical32 (getB32 fwdRec.2.2 i)) =
        ∑ k ∈ Finset.range n,
          percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ,
          (h3.wMem_eq a0 (2 * n) (by omega)).2.1,
          (h3.wMem_eq a0 (2 * n + 1) (by omega)).2.2 (by omega), b32_zero_num, zero_mul, add_zero]
    exact hRec 8 le_rfl
  have hWB0 : rSign rPos * numerical32 (getB32 s3.head.wBias a0.val) = 1 / 16 := by
    rw [h3.wBias_a0]; cases rPos <;>
      simp [rSign, r2a2BiasPos1_num, r2a2BiasNeg1_num]
  have hMemLo : -(3 / 10000) ≤ rSign rPos *
      ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by
    rw [Finset.mul_sum]
    have hS : ∑ k ∈ Finset.range 8,
        (-(15 / 10000) * (885 / 10000) * g0Val (2 * k) - 9 / 1000000) ≤
        ∑ k ∈ Finset.range 8,
          rSign rPos * (percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k))) :=
      Finset.sum_le_sum fun k hk => by
        have hk8 : k < 8 := Finset.mem_range.mp hk
        have hP := ((hRecProps (2 * k) (by omega)).2.2.2.2.2.1 (by omega)).2.1
        have hW := percW0_abs_le seed a0 (2 * k) (by omega)
        have hG0 := (g0Val_all_bounds (2 * k) (by omega)).1
        rw [← mul_assoc]; nlinarith only [hP, hW, hG0]
    have hEval : ∑ k ∈ Finset.range 8,
        (-(15 / 10000) * (885 / 10000) * g0Val (2 * k) - 9 / 1000000) =
        -(15 / 10000) * (885 / 10000) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) -
          8 * (9 / 1000000) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
      simp [nsmul_eq_mul]
    rw [hEval] at hS; linarith only [hS, sum_g0Val_even_le]
  have hMemHi : rSign rPos *
      ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) ≤
      37 / 10000 := by
    rw [Finset.mul_sum]
    have hS : ∑ k ∈ Finset.range 8,
        rSign rPos * (percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k))) ≤
        ∑ k ∈ Finset.range 8,
          ((885 / 10000) * (503 / 10000) * (g0Val (2 * k) * (1 - g0Val (2 * k))) +
            (885 / 10000) * (15 / 10000) * g0Val (2 * k) + 8 / 1000000) :=
      Finset.sum_le_sum fun k hk => by
        have hk8 : k < 8 := Finset.mem_range.mp hk
        have hP := ((hRecProps (2 * k) (by omega)).2.2.2.2.2.1 (by omega)).1
        have hW := percW0_abs_le seed a0 (2 * k) (by omega)
        have hG := g0Val_all_bounds (2 * k) (by omega)
        have hG1G : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) :=
          mul_nonneg (by linarith only [hG.1]) (by linarith only [hG.2.2])
        have hAbs : rSign rPos *
            (percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k))) ≤
            |percW0 seed a0 (2 * k)| * |numerical32 (getB32 fwdRec.2.2 (2 * k))| := by
          have h1 := (abs_le.mp (le_rfl : |rSign rPos * (percW0 seed a0 (2 * k) *
            numerical32 (getB32 fwdRec.2.2 (2 * k)))| ≤ _)).2
          rwa [abs_mul, abs_mul, rSign_abs, one_mul] at h1
        nlinarith only [hAbs, hP, hW, hG.1, hG1G]
    have hEval : ∑ k ∈ Finset.range 8,
        ((885 / 10000) * (503 / 10000) * (g0Val (2 * k) * (1 - g0Val (2 * k))) +
          (885 / 10000) * (15 / 10000) * g0Val (2 * k) + 8 / 1000000) =
        (885 / 10000) * (503 / 10000) *
          (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) +
        (885 / 10000) * (15 / 10000) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) +
        8 * (8 / 1000000) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range]
      simp [nsmul_eq_mul]
    rw [hEval] at hS; linarith only [hS, sum_g0Val_even_mul_one_sub_le, sum_g0Val_even_le]
  have hQErr : |rSign rPos * numerical32 (getB32
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwdBank.1 fwdRec.2.2).val
        a0.val) -
      (1 / 16 + rSign rPos *
        ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)))| ≤
      1 / 10000 := by
    have h1 := hQDec.2
    rw [hLinZ, hNlZ, add_zero, add_zero, hMemEven] at h1
    have hId : rSign rPos * (numerical32 (getB32 s3.head.wBias a0.val) +
        ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k))) =
        1 / 16 + rSign rPos * ∑ k ∈ Finset.range 8,
            percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by
      rw [mul_add, hWB0]
    rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact h1
  have hQE := abs_le.mp hQErr
  exact ⟨hRecProps, hBankProps, hQDec.1,
    by linarith only [hQE.1, hMemLo], by linarith only [hQE.2, hMemHi]⟩


end AcornVerif.V2.CsluPerceivingSteps
