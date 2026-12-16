module

public import AcornVerif.V2.CsluPerceivingStep4Part1b
public import AcornVerif.V2.CsluPerceivingStep4Part1a
public import AcornVerif.V2.CsluPerceivingSelectPart1b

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

theorem perc_step4_rec_fwd_and_q (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s4 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h4 : PercInv4 seed a0 rPos s4)
    (obs4 : Array Binary32) (hObs4 : ∀ i, getB32 obs4 i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let a1 := otherFin2 a0
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s4.mem obs4).val
    let fwdBank :=
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwdRec.2.2).val
    let qAct4 := getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps
      s4 obs4 fwdBank.1 fwdRec.2.2).val a1.val
    (∀ i, i < 16 → (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
          g0Val i * (2 - g0Val i) * (115 / 1000) + 2 / 100000 ∧
      (i % 2 = 0 →
        |percW0 seed a0 i| * |numerical32 (getB32 fwdRec.2.2 i)| ≤
          |percW0 seed a0 i| * g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
            |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (20 / 10000) +
            |percW0 seed a0 i| * g0Val i * (85 / 10000) + 20 / 1000000 ∧
        -(18 / 10000) * (|percW0 seed a0 i| * g0Val i) - 17 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i)) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
        let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
        |numerical32 (getB32 fwdRec.2.2 i)| ≤
          g0Val i * (1 - g0Val i) ^ 2 * (503 / 10000) +
            g0Val i * (2 - g0Val i) * (102 / 1000) + 2 / 100000 ∧
        -(20 / 10000) * (|j1| * g0Val i * (1 - g0Val i)) -
          (14 / 10000) * (|j1| * g0Val i) - (1 - g0Val i) * (9 / 1000000) - 7 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) ∧
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) ^ 2 -
            (55 / 100000) * g0Val i * (2 - g0Val i) - 16 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) ^ 2 -
            (14 / 10000) * (|j2| * g0Val i * (2 - g0Val i)) - 16 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)))) ∧
    qAct4.Finite ∧ 616 / 10000 ≤ rSign rPos * numerical32 qAct4 ∧
    rSign rPos * numerical32 qAct4 ≤ 680 / 10000 := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let a1 := otherFin2 a0
  have hI := cslu_init_perc_props seed
  have hRecProps := perc_step4_rec_fwd seed a0 rPos s4 h4 obs4 hObs4
  dsimp only at hRecProps
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s4.mem obs4).val
  set fwdBank :=
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwdRec.2.2).val
  have hBSz : s4.cfg.baseCfg.bankSize = 64 := by
    rw [h4.cfg_eq, cslu_perc_cfg_base]; exact cfgForWire_bankSize perceivingProbeWireInterface
  have hH4Le1 : ∀ i, i < 16 → |numerical32 (getB32 fwdRec.2.2 i)| ≤ 1 := fun i hi => by
    have hG := g0Val_all_bounds i hi
    have h1 : g0Val i * (1 - g0Val i) ^ 2 ≤ 1 / 4 := by
      have hA : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
      nlinarith only [hA, hG.1, hG.2.2]
    have h2 : g0Val i * (2 - g0Val i) ≤ 1 := by nlinarith only [hG.1, hG.2.2]
    linarith only [(hRecProps i hi).2.1, h1, h2]
  have hBankB : ∀ u, u < 64 → (getB32 fwdBank.1 u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 fwdBank.1 u = .zero) ∧
      (u < 32 → |numerical32 (getB32 fwdBank.1 u)| ≤ 1 / 180) ∧
      (32 ≤ u → numerical32 (getB32 fwdBank.1 u) = 0) := by
    intro u hu
    have hG := forwardBankCslu_get s4 obs4 fwdRec.2.2 hBSz u hu
    have hF1 := congrArg Prod.fst hG; dsimp only at hF1
    by_cases h32 : u < 32
    · rw [ite_eq_left h32, h4.cfg_eq] at hF1
      have hP0 := forwardPool0Unit_empty_exact s4.sparse obs4 u hObs4
        ⟨(h4.valB_bound u hu).1, (h4.valB_bound u hu).2.1 h32, (h4.valB_bound u hu).2.2.1 h32⟩
        ⟨(h4.gateB_props u hu).1, (h4.gateB_props u hu).2.1 h32, (h4.gateB_props u hu).2.2.1 h32⟩
      rw [hF1]
      exact ⟨hP0.1, fun _ hEv => (hP0.2.2.2.1 hEv).1, fun _ => hP0.2.2.2.2.1, fun h => by omega⟩
    · rw [ite_eq_right h32, h4.cfg_eq] at hF1
      have hP1 := forwardPool1Unit_zeroObs_exact s4.sparse s4.cross obs4 fwdRec.2.2 u
        ((h4.valB_bound u hu).2.2.2 (by omega)) (hObs4 _)
        ⟨(h4.gateB_props u hu).1, ((h4.gateB_props u hu).2.2.2.1 (by omega)).trans (by norm_num)⟩
        (fun i hi => ⟨(h4.gwMem_eq (u - 32) i (by omega) hi).1, by
          rw [(h4.gwMem_eq (u - 32) i (by omega) hi).2]
          exact (hI.gateWMem (u - 32) i (by omega) hi).2.2.trans (by norm_num)⟩)
        (fun i hi => ⟨(hRecProps i hi).1, hH4Le1 i hi⟩)
      rw [hF1]
      have hF : (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps cfg
          s4.sparse s4.cross obs4 fwdRec.2.2 u).val.1.Finite ∧
          numerical32 (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps cfg
            s4.sparse s4.cross obs4 fwdRec.2.2 u).val.1 = 0 := by
        rcases hP1.1 with h | h <;> rw [h]
        · exact ⟨b32_zero_fin, b32_zero_num⟩
        · exact ⟨by decide, negZero32_num_s⟩
      exact ⟨hF.1, fun h => absurd h h32, fun h => absurd h h32, fun _ => hF.2⟩
  have hQDec := evalQValuesCslu_exact_decomp s4 obs4 fwdBank.1 fwdRec.2.2 a1 h4.cfg_eq
    ⟨h4.wBias_a1.1, by
      have h1 : |rSign rPos * numerical32 (getB32 s4.head.wBias a1.val)| =
          |numerical32 (getB32 s4.head.wBias a1.val)| := by rw [abs_mul, rSign_abs, one_mul]
      rw [← h1, abs_le]; constructor <;> linarith only [h4.wBias_a1.2.1, h4.wBias_a1.2.2]⟩
    (fun k hk => by
      have hW := h4.wLin_a1 k hk; refine ⟨hW.1, ?_⟩
      by_cases h32 : 32 ≤ k ∧ k < 36
      · have h1 := abs_le.mp (hW.2.1 h32); have hC := cPos32_bounds_p
        have hP : |-rSign rPos * numerical32 cPos32 / 512| ≤ 1 / 2 := by
          rw [abs_div, abs_mul, abs_neg, rSign_abs, one_mul,
            abs_of_nonneg (by linarith only [hC.1]), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
          linarith only [hC.2]
        have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
      · by_cases h48 : 48 ≤ k ∧ k < 52
        · have h1 := abs_le.mp (hW.2.2.1 h48); have hC := cPos32_bounds_p
          have hP : |rSign rPos * numerical32 cPos32 / 512| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, rSign_abs, one_mul,
              abs_of_nonneg (by linarith only [hC.1]), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 512)]
            linarith only [hC.2]
          have hP' := abs_le.mp hP
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
        · rw [hW.2.2.2 h32 h48, abs_zero]; norm_num)
    (fun i _ => ⟨by rw [hObs4 i]; exact b32_zero_fin,
      by rw [hObs4 i, b32_zero_num, abs_zero]; norm_num⟩)
    (fun u hu => by
      by_cases h32 : u < 32
      · exact ⟨(h4.wNl_p0_a1 u h32).1,
          (h4.wNl_p0_a1 u h32).2.1.trans (by linarith only [percB0_le_one hu])⟩
      · have hW := h4.wNl_p1 a1 u (by omega) hu; refine ⟨hW.1, ?_⟩
        rw [hW.2]; unfold percWNl0
        rcases (by have := a1.isLt; omega : a1.val = 0 ∨ a1.val = 1) with h0 | h1
        · rw [h0, Nat.zero_mul, Nat.zero_add]
          exact (hI.wNlP1 u (by omega) hu).2.2.1.trans (by norm_num)
        · rw [h1, Nat.one_mul]; exact (hI.wNlP1 u (by omega) hu).2.2.2.1.trans (by norm_num))
    (fun u hu => ⟨(hBankB u hu).1, by
      by_cases h32 : u < 32
      · exact ((hBankB u hu).2.2.1 h32).trans (by norm_num)
      · rw [(hBankB u hu).2.2.2 (by omega), abs_zero]; norm_num⟩)
    (fun i hi => ⟨(h4.wMem_a1 i hi).1, by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + i)))
        (percW0 seed a1 i)
      linarith only [h1, (h4.wMem_a1 i hi).2, percW0_abs_le seed a1 i hi]⟩)
    (fun i hi => ⟨(hRecProps i hi).1, hH4Le1 i hi⟩)
  dsimp only at hQDec
  have hLinZ : (∑ k ∈ Finset.range 64,
      numerical32 (getB32 s4.head.wLin (a1.val * 64 + k)) * numerical32 (getB32 obs4 k)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hObs4 k, b32_zero_num, mul_zero]
  have hNlB : |∑ u ∈ Finset.range 64,
      numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) *
        numerical32 (getB32 fwdBank.1 u)| ≤ 2 / 100000 := by
    have hSplit : (∑ u ∈ Finset.range 64,
        numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) *
          numerical32 (getB32 fwdBank.1 u)) =
        ∑ u ∈ Finset.range 32,
          numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) *
            numerical32 (getB32 fwdBank.1 u) := by
      rw [show (64 : Nat) = 32 + 32 by rfl, Finset.sum_range_add]
      have hZ : ∑ u ∈ Finset.range 32,
          numerical32 (getB32 s4.head.wNl (a1.val * 64 + (32 + u))) *
            numerical32 (getB32 fwdBank.1 (32 + u)) = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have := Finset.mem_range.mp hu
          rw [(hBankB (32 + u) (by omega)).2.2.2 (by omega), mul_zero]
      rw [hZ, add_zero]
    rw [hSplit]
    calc |∑ u ∈ Finset.range 32, _|
        ≤ ∑ u ∈ Finset.range 32, |numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) *
            numerical32 (getB32 fwdBank.1 u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.range 32, ((1 / 500) * (1 / 180) *
            (if u % 2 = 1 then percB0 u else 0)) := Finset.sum_le_sum fun u hu => by
          have hu32 : u < 32 := Finset.mem_range.mp hu
          by_cases hOdd : u % 2 = 1
          · rw [ite_eq_left hOdd, abs_mul]
            have h1 := (h4.wNl_p0_a1 u hu32).2.1
            have h2 := (hBankB u (by omega)).2.2.1 hu32
            have hM := mul_le_mul h1 h2 (abs_nonneg _) (by linarith only [percB0_nonneg u])
            linarith only [hM]
          · rw [ite_eq_right hOdd, (hBankB u (by omega)).2.1 hu32 (by omega),
              b32_zero_num, mul_zero, abs_zero, mul_zero]
      _ = (1 / 500) * (1 / 180) * ∑ u ∈ Finset.range 32, (if u % 2 = 1 then percB0 u else 0) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 / 100000 := by linarith only [sum_percB0_odd_p0_le]
  have hSumH4 : ∑ k ∈ Finset.range 8, |numerical32 (getB32 fwdRec.2.2 (2 * k))| ≤ 25 / 100 ∧
      ∑ k ∈ Finset.range 8, |numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| ≤ 25 / 100 := by
    have hHalf : ∀ off : Nat, off ≤ 1 →
        ∑ k ∈ Finset.range 8, |numerical32 (getB32 fwdRec.2.2 (2 * k + off))| ≤ 25 / 100 := by
      intro off hoff
      calc ∑ k ∈ Finset.range 8, |numerical32 (getB32 fwdRec.2.2 (2 * k + off))|
          ≤ ∑ k ∈ Finset.range 8, (g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 * (52 / 1000) +
              g0Val (2 * k) * (2 - g0Val (2 * k)) * (115 / 1000) + 2 / 100000) :=
            Finset.sum_le_sum fun k hk => by
              have hk8 : k < 8 := Finset.mem_range.mp hk
              have hP := (hRecProps (2 * k + off) (by omega)).2.1
              have hEqG : g0Val (2 * k + off) = g0Val (2 * k) := by
                rw [g0Val_eq_pair (2 * k + off), show (2 * k + off) / 2 = k by omega]
              rwa [hEqG] at hP
        _ = (52 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) +
            (115 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (2 - g0Val (2 * k))) +
            8 * (2 / 100000) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
            have hT1 : (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 *
                (52 / 1000)) = ∑ k ∈ Finset.range 8,
                (52 / 1000) * (g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) :=
              Finset.sum_congr rfl fun k _ => by ring
            have hT2 : (∑ k ∈ Finset.range 8, g0Val (2 * k) * (2 - g0Val (2 * k)) *
                (115 / 1000)) = ∑ k ∈ Finset.range 8,
                (115 / 1000) * (g0Val (2 * k) * (2 - g0Val (2 * k))) :=
              Finset.sum_congr rfl fun k _ => by ring
            rw [hT1, hT2]; norm_num
        _ ≤ 25 / 100 := by
            linarith only [sum_g0Val_even_mul_one_sub_sq_le, sum_g0Val_even_mul_two_sub_le]
    exact ⟨by simpa using hHalf 0 (by omega), hHalf 1 le_rfl⟩
  have hMemSplit : (∑ i ∈ Finset.range 16,
      numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + i)) *
        numerical32 (getB32 fwdRec.2.2 i)) =
      (∑ k ∈ Finset.range 8, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
        numerical32 (getB32 fwdRec.2.2 (2 * k))) +
      (∑ k ∈ Finset.range 8, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
        numerical32 (getB32 fwdRec.2.2 (2 * k + 1))) := by
    have hRec : ∀ n, (∑ i ∈ Finset.range (2 * n),
        numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + i)) *
          numerical32 (getB32 fwdRec.2.2 i)) =
        (∑ k ∈ Finset.range n, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdRec.2.2 (2 * k))) +
        (∑ k ∈ Finset.range n, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
          numerical32 (getB32 fwdRec.2.2 (2 * k + 1))) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    exact hRec 8
  have hMemOddB : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
        numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| ≤ 3 / 100000 := by
    have hS1 : |∑ k ∈ Finset.range 8,
        numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
          numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| ≤
        ∑ k ∈ Finset.range 8, (1 / 10000) * |numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => by
        have hk8 : k < 8 := Finset.mem_range.mp hk
        have hW := (h4.wMem_a1 (2 * k + 1) (by omega)).2
        have hZ : percW0 seed a1 (2 * k + 1) = 0 := by
          unfold percW0; rw [hI.wMemOdd a1 (2 * k + 1) (by omega) (by omega), b32_zero_num]
        rw [hZ, sub_zero] at hW
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hW (abs_nonneg _))
    have hMul : (1 / 10000 : ℚ) * ∑ k ∈ Finset.range 8,
        |numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| =
        ∑ k ∈ Finset.range 8, (1 / 10000 : ℚ) * |numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| :=
      Finset.mul_sum _ _ _
    linarith only [hS1, hMul, hSumH4.2]
  have hMemEvRange : -(37 / 10000) ≤ rSign rPos *
        ∑ k ∈ Finset.range 8, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdRec.2.2 (2 * k)) ∧
      rSign rPos *
        ∑ k ∈ Finset.range 8, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
          numerical32 (getB32 fwdRec.2.2 (2 * k)) ≤ 4 / 10000 := by
    rw [Finset.mul_sum]
    have hClose : ∀ k, k < 8 →
        |numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) +
          percW0 seed a0 (2 * k)| ≤ 11 / 100000 := fun k hk => by
      have h1 := (h4.wMem_a1 (2 * k) (by omega)).2
      have h2 := (percW0_other_close seed a0 (2 * k) (by omega)).2.2
      have hId : numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) +
            percW0 seed a0 (2 * k) =
          (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) -
            percW0 seed a1 (2 * k)) + (percW0 seed a0 (2 * k) + percW0 seed a1 (2 * k)) := by ring
      rw [hId]; exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    constructor
    · have hS : ∑ k ∈ Finset.range 8,
          (-((885 / 10000) * (g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 * (52 / 1000) +
            g0Val (2 * k) * (1 - g0Val (2 * k)) * (20 / 10000) + g0Val (2 * k) * (85 / 10000)) +
            20 / 1000000 + (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))|)) ≤
          ∑ k ∈ Finset.range 8, rSign rPos *
            (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
              numerical32 (getB32 fwdRec.2.2 (2 * k))) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 : k < 8 := Finset.mem_range.mp hk
          have hP := ((hRecProps (2 * k) (by omega)).2.2.1 (by omega)).1
          have hW := percW0_abs_le seed a0 (2 * k) (by omega)
          have hG := g0Val_all_bounds (2 * k) (by omega)
          have hC := hClose k hk8
          have hWAbs : |numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k))| ≤
              |percW0 seed a0 (2 * k)| + 11 / 100000 := by
            have h1 := abs_sub_abs_le_abs_sub
              (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)))
              (-percW0 seed a0 (2 * k))
            rw [abs_neg, sub_neg_eq_add] at h1; linarith only [h1, hC]
          have hProd : |rSign rPos *
              (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
                numerical32 (getB32 fwdRec.2.2 (2 * k)))| ≤
              |percW0 seed a0 (2 * k)| * |numerical32 (getB32 fwdRec.2.2 (2 * k))| +
              (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))| := by
            rw [abs_mul, abs_mul, rSign_abs, one_mul]
            have hM := mul_le_mul_of_nonneg_right hWAbs
              (abs_nonneg (numerical32 (getB32 fwdRec.2.2 (2 * k))))
            linarith only [hM]
          have hB1 := (abs_le.mp hProd).1
          have hG0NN : 0 ≤ g0Val (2 * k) := by linarith only [hG.1]
          have hG1NN : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) :=
            mul_nonneg hG0NN (by linarith only [hG.2.2])
          have hG2NN : 0 ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 :=
            mul_nonneg hG0NN (sq_nonneg _)
          nlinarith only [hB1, hP, hW, hG0NN, hG1NN, hG2NN]
      have hEval : ∑ k ∈ Finset.range 8,
          (-((885 / 10000) * (g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 * (52 / 1000) +
            g0Val (2 * k) * (1 - g0Val (2 * k)) * (20 / 10000) + g0Val (2 * k) * (85 / 10000)) +
            20 / 1000000 + (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))|)) =
          -(885 / 10000) * (52 / 1000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) -
          (885 / 10000) * (20 / 10000) *
            (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) -
          (885 / 10000) * (85 / 10000) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) -
          8 * (20 / 1000000) -
          (11 / 100000) * (∑ k ∈ Finset.range 8, |numerical32 (getB32 fwdRec.2.2 (2 * k))|) := by
        have h8 : 8 * (20 / 1000000 : ℚ) = ∑ _ ∈ Finset.range 8, (20 / 1000000 : ℚ) := by simp
        rw [h8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hEval] at hS
      linarith only [hS, sum_g0Val_even_mul_one_sub_sq_le, sum_g0Val_even_mul_one_sub_tight_le,
        sum_g0Val_even_tight_le, hSumH4.1]
    · have hS : ∑ k ∈ Finset.range 8, rSign rPos *
            (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
              numerical32 (getB32 fwdRec.2.2 (2 * k))) ≤
          ∑ k ∈ Finset.range 8, ((18 / 10000) * (885 / 10000) * g0Val (2 * k) + 17 / 1000000 +
            (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))|) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 : k < 8 := Finset.mem_range.mp hk
          have hP := ((hRecProps (2 * k) (by omega)).2.2.1 (by omega)).2
          have hW := percW0_abs_le seed a0 (2 * k) (by omega)
          have hG0 := (g0Val_all_bounds (2 * k) (by omega)).1
          have hC := hClose k hk8
          have hId : rSign rPos *
              (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
                numerical32 (getB32 fwdRec.2.2 (2 * k))) =
              -(rSign rPos * percW0 seed a0 (2 * k) * numerical32 (getB32 fwdRec.2.2 (2 * k))) +
              rSign rPos * (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) +
                percW0 seed a0 (2 * k)) * numerical32 (getB32 fwdRec.2.2 (2 * k)) := by ring
          have hDel : rSign rPos * (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) +
              percW0 seed a0 (2 * k)) * numerical32 (getB32 fwdRec.2.2 (2 * k)) ≤
              (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))| := by
            have hA : |rSign rPos * (numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) +
                percW0 seed a0 (2 * k)) * numerical32 (getB32 fwdRec.2.2 (2 * k))| ≤
                (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))| := by
              rw [abs_mul, abs_mul, rSign_abs, one_mul]
              exact mul_le_mul_of_nonneg_right hC (abs_nonneg _)
            exact (abs_le.mp hA).2
          rw [hId]; nlinarith only [hP, hW, hG0, hDel]
      have hEval : ∑ k ∈ Finset.range 8,
          ((18 / 10000) * (885 / 10000) * g0Val (2 * k) + 17 / 1000000 +
            (11 / 100000) * |numerical32 (getB32 fwdRec.2.2 (2 * k))|) =
          (18 / 10000) * (885 / 10000) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) +
          8 * (17 / 1000000) +
          (11 / 100000) * (∑ k ∈ Finset.range 8, |numerical32 (getB32 fwdRec.2.2 (2 * k))|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range]; simp [nsmul_eq_mul]
      rw [hEval] at hS; linarith only [hS, sum_g0Val_even_le, hSumH4.1]
  have hQErr : |rSign rPos * numerical32 (getB32
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwdBank.1 fwdRec.2.2).val
        a1.val) -
      (rSign rPos * numerical32 (getB32 s4.head.wBias a1.val) +
        rSign rPos * (∑ u ∈ Finset.range 64,
          numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) * numerical32 (getB32 fwdBank.1 u)) +
        rSign rPos * (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdRec.2.2 (2 * k))) +
        rSign rPos * (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
            numerical32 (getB32 fwdRec.2.2 (2 * k + 1))))| ≤ 1 / 10000 := by
    have h1 := hQDec.2; rw [hLinZ, add_zero, hMemSplit] at h1
    have hId : rSign rPos * (numerical32 (getB32 s4.head.wBias a1.val) +
          (∑ u ∈ Finset.range 64,
            numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) * numerical32 (getB32 fwdBank.1 u)) +
          ((∑ k ∈ Finset.range 8, numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
              numerical32 (getB32 fwdRec.2.2 (2 * k))) +
            (∑ k ∈ Finset.range 8,
              numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
                numerical32 (getB32 fwdRec.2.2 (2 * k + 1))))) =
        rSign rPos * numerical32 (getB32 s4.head.wBias a1.val) +
        rSign rPos * (∑ u ∈ Finset.range 64,
          numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) * numerical32 (getB32 fwdBank.1 u)) +
        rSign rPos * (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + 2 * k)) *
            numerical32 (getB32 fwdRec.2.2 (2 * k))) +
        rSign rPos * (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
            numerical32 (getB32 fwdRec.2.2 (2 * k + 1))) := by ring
    rw [← hId, ← mul_sub, abs_mul, rSign_abs, one_mul]; exact h1
  have hQE := abs_le.mp hQErr
  have hNlS : |rSign rPos * ∑ u ∈ Finset.range 64,
      numerical32 (getB32 s4.head.wNl (a1.val * 64 + u)) *
        numerical32 (getB32 fwdBank.1 u)| ≤ 2 / 100000 := by
    rw [abs_mul, rSign_abs, one_mul]; exact hNlB
  have hOddS : |rSign rPos * ∑ k ∈ Finset.range 8,
      numerical32 (getB32 s4.memHead.wMem (a1.val * 16 + (2 * k + 1))) *
        numerical32 (getB32 fwdRec.2.2 (2 * k + 1))| ≤ 3 / 100000 := by
    rw [abs_mul, rSign_abs, one_mul]; exact hMemOddB
  have hNl' := abs_le.mp hNlS; have hOdd' := abs_le.mp hOddS
  exact ⟨hRecProps, hQDec.1,
    by linarith only [hQE.1, h4.wBias_a1.2.1, hNl'.1, hMemEvRange.1, hOdd'.1],
    by linarith only [hQE.2, h4.wBias_a1.2.2, hNl'.2, hMemEvRange.2, hOdd'.2]⟩

end AcornVerif.V2.CsluPerceivingStep4
