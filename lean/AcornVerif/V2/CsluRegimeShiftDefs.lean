module

public import AcornVerif.V2.CsluZeroObsInit
public import AcornVerif.V2.CsluBridgePart3a
public import AcornVerif.V2.CsluZeroObs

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

set_option maxRecDepth 16384 in
theorem g0Val_lower_k (k : Nat) (hk : k < 8) :
    (k = 0 → 1 / 2 ≤ g0Val (2 * k)) ∧
    (k = 1 → 26 / 100 ≤ g0Val (2 * k)) ∧
    (k = 2 → 14 / 100 ≤ g0Val (2 * k)) ∧
    (k = 3 → 8 / 100 ≤ g0Val (2 * k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hEq : Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 0) = ⟨0x3f000000⟩ := by
      decide
    unfold g0Val; rw [hEq]
    change (1 : ℚ) / 2 ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int); norm_num
  · rintro rfl
    have hLt : (⟨0x3e880000⟩ : Binary32).less
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 2)) = true := by decide
    have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit 2)).1
    rw [numerical32_less _ _ (by decide) hF, decide_eq_true_eq] at hLt
    have hV : (26 : ℚ) / 100 ≤ numerical32 ⟨0x3e880000⟩ := by
      change (26 : ℚ) / 100 ≤ (1 : ℚ) * 8912896 * (2 : ℚ) ^ (-25 : Int); norm_num
    exact hV.trans (le_of_lt hLt)
  · rintro rfl
    have hLt : (⟨0x3e100000⟩ : Binary32).less
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 4)) = true := by decide
    have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit 4)).1
    rw [numerical32_less _ _ (by decide) hF, decide_eq_true_eq] at hLt
    have hV : (14 : ℚ) / 100 ≤ numerical32 ⟨0x3e100000⟩ := by
      change (14 : ℚ) / 100 ≤ (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-26 : Int); norm_num
    exact hV.trans (le_of_lt hLt)
  · rintro rfl
    have hLt : (⟨0x3da80000⟩ : Binary32).less
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 6)) = true := by decide
    have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit 6)).1
    rw [numerical32_less _ _ (by decide) hF, decide_eq_true_eq] at hLt
    have hV : (8 : ℚ) / 100 ≤ numerical32 ⟨0x3da80000⟩ := by
      change (8 : ℚ) / 100 ≤ (1 : ℚ) * 11010048 * (2 : ℚ) ^ (-27 : Int); norm_num
    exact hV.trans (le_of_lt hLt)

theorem initGateUpper_ge (i : Nat) (hi : i < 16) :
    (1 / 128 : ℚ) ≤ initGateUpper i := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
      i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
  unfold initGateUpper
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

def rsH6Upper (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 20 / 1000
  | 1 => 25 / 1000
  | 2 => 20 / 1000
  | 3 => 15 / 1000
  | 4 => 10 / 1000
  | 5 => 8 / 1000
  | 6 => 5 / 1000
  | _ => 4 / 1000

def rsH7Upper (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 47 / 1000
  | 1 => 40 / 1000
  | 2 => 29 / 1000
  | 3 => 21 / 1000
  | 4 => 14 / 1000
  | 5 => 11 / 1000
  | 6 => 7 / 1000
  | _ => 5 / 1000

theorem sum_rsH6Upper : ∑ k ∈ Finset.range 8, rsH6Upper (2 * k) = 107 / 1000 := by
  simp [Finset.sum_range_succ, rsH6Upper]; norm_num

theorem sum_rsH7Upper : ∑ k ∈ Finset.range 8, rsH7Upper (2 * k) = 174 / 1000 := by
  simp [Finset.sum_range_succ, rsH7Upper]; norm_num

def s0Sign (a0 : Fin 2) (hit1 : Bool) (wMem0 : Array Binary32) (i : Nat) : ℚ :=
  (if hit1 then 1 else -1) *
    (if 0 ≤ numerical32 (getB32 wMem0 (a0.val * 16 + i)) then 1 else -1)

theorem s0Sign_cases (a0 : Fin 2) (hit1 : Bool) (wMem0 : Array Binary32) (i : Nat) :
    s0Sign a0 hit1 wMem0 i = 1 ∨ s0Sign a0 hit1 wMem0 i = -1 := by
  by_cases h : 0 ≤ numerical32 (getB32 wMem0 (a0.val * 16 + i)) <;>
    cases hit1 <;> simp [s0Sign, h]

theorem s0Sign_wMem0 (a0 : Fin 2) (hit1 : Bool) (wMem0 : Array Binary32)
    (hInit : InitWMem2 binaryProbeWireInterface rfl wMem0) (i : Nat) (hi : i < 16)
    (hEv : i % 2 = 0) :
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (getB32 wMem0 (a0.val * 16 + i)).Finite ∧
    (getB32 wMem0 ((otherFin2 a0).val * 16 + i)).Finite ∧
    |w0| ≤ 885 / 10000 ∧
    |numerical32 (getB32 wMem0 ((otherFin2 a0).val * 16 + i))| ≤ 885 / 10000 ∧
    |w0 + numerical32 (getB32 wMem0 ((otherFin2 a0).val * 16 + i))| ≤ 1 / 100000 ∧
    s * ((if hit1 then (1 : ℚ) else -1) * w0) = |w0| ∧
    |w0| - 1 / 100000 ≤ s * numerical32 (getB32 wMem0 (a2.val * 16 + i)) ∧
    s * numerical32 (getB32 wMem0 (a2.val * 16 + i)) ≤ |w0| + 1 / 100000 ∧
    -|w0| - 1 / 100000 ≤ s * numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i)) ∧
    s * numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i)) ≤ -|w0| + 1 / 100000 := by
  obtain ⟨hF0, hF1, hB0, hB1, hSum⟩ := hInit i hi hEv
  have hA0C : a0 = ⟨0, by decide⟩ ∨ a0 = ⟨1, by decide⟩ := by
    rcases a0 with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hBase : (getB32 wMem0 (a0.val * 16 + i)).Finite ∧
      (getB32 wMem0 ((otherFin2 a0).val * 16 + i)).Finite ∧
      |numerical32 (getB32 wMem0 (a0.val * 16 + i))| ≤ 885 / 10000 ∧
      |numerical32 (getB32 wMem0 ((otherFin2 a0).val * 16 + i))| ≤ 885 / 10000 ∧
      |numerical32 (getB32 wMem0 (a0.val * 16 + i)) +
        numerical32 (getB32 wMem0 ((otherFin2 a0).val * 16 + i))| ≤ 1 / 100000 := by
    rcases hA0C with rfl | rfl
    · have hO : (otherFin2 ⟨0, by decide⟩).val = 1 := rfl
      rw [hO]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨hF0, hF1, hB0, hB1, hSum⟩
    · have hO : (otherFin2 ⟨1, by decide⟩).val = 0 := rfl
      rw [hO]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨hF1, hF0, hB1, hB0, by rw [add_comm]; exact hSum⟩
  have hS1 : s0Sign a0 hit1 wMem0 i *
      ((if hit1 then (1 : ℚ) else -1) * numerical32 (getB32 wMem0 (a0.val * 16 + i))) =
      |numerical32 (getB32 wMem0 (a0.val * 16 + i))| := by
    unfold s0Sign
    by_cases h0 : 0 ≤ numerical32 (getB32 wMem0 (a0.val * 16 + i))
    · rw [ite_eq_left h0, abs_of_nonneg h0]
      cases hit1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; ring)
    · rw [ite_eq_right h0, abs_of_neg (lt_of_not_ge h0)]
      cases hit1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; ring)
  have hSumA := abs_le.mp hBase.2.2.2.2
  have hSgnC := s0Sign_cases a0 hit1 wMem0 i
  refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2, hS1, ?_, ?_, ?_, ?_⟩
  · cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hS1 ⊢
    · rcases hSgnC with h | h <;> (rw [h] at hS1 ⊢; linarith)
    · linarith
  · cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hS1 ⊢
    · rcases hSgnC with h | h <;> (rw [h] at hS1 ⊢; linarith)
    · linarith
  · cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte, otherFin2_other] at hS1 ⊢
    · linarith
    · rcases hSgnC with h | h <;> (rw [h] at hS1 ⊢; linarith)
  · cases hit1 <;> simp only [Bool.false_eq_true, ↓reduceIte, otherFin2_other] at hS1 ⊢
    · linarith
    · rcases hSgnC with h | h <;> (rw [h] at hS1 ⊢; linarith)

theorem bBias_init_val :
    numerical32 r2a2BetaBiasInitConst = -(11629080 / 4194304) := by
  change (-1 : ℚ) * 11629080 * (2 : ℚ) ^ (-22 : Int) = -(11629080 / 4194304); norm_num

theorem bBias_init_le_max :
    numerical32 r2a2BetaBiasInitConst ≤ numerical32 r2a2BetaBiasMaxConst := by
  have h1 : r2a2BetaBiasInitConst.less r2a2BetaBiasMaxConst = true := by decide
  rw [numerical32_less _ _ (by decide) (by decide), decide_eq_true_eq] at h1
  exact le_of_lt h1

theorem exp_bound_502 : Real.exp ((502 / 10000 : ℚ) : ℝ) ≤ (106 / 100 : ℚ) := by
  push_cast
  exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem exp_bound_1004 : Real.exp ((1004 / 10000 : ℚ) : ℝ) ≤ (112 / 100 : ℚ) := by
  push_cast
  exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem exp_bound_1506 : Real.exp ((1506 / 10000 : ℚ) : ℝ) ≤ (118 / 100 : ℚ) := by
  push_cast
  exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem exp_bound_2008 : Real.exp ((2008 / 10000 : ℚ) : ℝ) ≤ (124 / 100 : ℚ) := by
  push_cast
  exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

theorem exp_bound_2510 : Real.exp ((2510 / 10000 : ℚ) : ℝ) ≤ (130 / 100 : ℚ) := by
  push_cast
  exact (exp_shift_bounds (by norm_num) (by norm_num)).2.trans (by norm_num)

structure RsCsluState3 (seed : UInt64) (a0 : Fin 2) (hit1 : Bool)
    (s3 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr3 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s3
  stepCnt : s3.stepCount = 3
  rng : s3.actRng = Rng.advance 6 (csluSeedToRng seed)
  sigmaR : s3.sigmaR = Binary32.one
  prev : s3.prev = some pr3
  prAct : pr3.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr3.prevH = s3.mem.dyn.hCur
  wBiasA0F : (getB32 s3.head.wBias a0.val).Finite
  wBiasA0V : |numerical32 (getB32 s3.head.wBias a0.val) -
      (if hit1 then 1 / 16 else -(1 / 16))| ≤ 2 / 100000
  wBiasA1F : (getB32 s3.head.wBias (otherFin2 a0).val).Finite
  wBiasA1V : (hit1 = true → 33 / 10000 ≤ numerical32 (getB32 s3.head.wBias (otherFin2 a0).val) ∧
      numerical32 (getB32 s3.head.wBias (otherFin2 a0).val) ≤ 45 / 10000) ∧
    (hit1 = false → |numerical32 (getB32 s3.head.wBias (otherFin2 a0).val)| ≤ 4 / 10000)
  bBiasA0F : (getB32 s3.head.betaBias a0.val).Finite
  bBiasA0V : numerical32 (getB32 s3.head.betaBias a0.val) = numerical32 r2a2BetaBiasInitConst
  bBiasA1F : (getB32 s3.head.betaBias (otherFin2 a0).val).Finite
  bBiasA1V : numerical32 (getB32 s3.head.betaBias (otherFin2 a0).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr3.base.qVal.Finite
  prQValV : |numerical32 pr3.base.qVal -
      numerical32 (getB32 s3.head.wBias (if hit1 then a0 else otherFin2 a0).val)| ≤ 57 / 10000
  wMemEq : ∀ idx, numerical32 (getB32 s3.memHead.wMem idx) =
    numerical32 (getB32 (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
      idx)
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s3.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s3.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s3.memHead.betaMem (a.val * 16 + i)) ≤ -458 / 100
  bg : ∀ i, i < 16 → (getB32 s3.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s3.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      502 / 10000
  bv : ∀ i, i < 16 → (getB32 s3.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s3.mem.params.bv i)| ≤ 1004 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s3.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s3.mem.dyn.hCur i)| ≤ (51 / 1000) * initGateUpper i ∧
    -(1 / 100000) ≤
      s0Sign a0 hit1
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem i *
        numerical32 (getB32 s3.mem.dyn.hCur i)
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s3.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s3.mem.traces.eBg i)| ≤ 3 / 100
  eBgSz : s3.mem.traces.eBg.size = 16
  eBvSz : s3.mem.traces.eBv.size = 16
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s3.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s3.mem.traces.eBv i) ∧
    (174 / 100) * g0Val i - 5 / 100000 ≤ numerical32 (getB32 s3.mem.traces.eBv i) ∧
    numerical32 (getB32 s3.mem.traces.eBv i) ≤ 3 * g0Val i + 5 / 100000
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s3.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s3.mem.traces.vBv i) ∧
    numerical32 (getB32 s3.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    ∃ gp1 v2 : Binary32,
      gp1.Finite ∧ v2.Finite ∧ 0 ≤ s * numerical32 gp1 ∧
      |numerical32 gp1 - (if hit1 then (1 : ℚ) else -1) * w0 * g0Val i| ≤ 3 / 1000000 ∧
      numerical32 v2 = |numerical32 gp1| ∧
      numerical32 (getB32 s3.mem.traces.vBv i) ≤ |numerical32 gp1| ∧
      -(8 / 1000) ≤ s * numerical32 (getB32 s3.mem.params.bv i) ∧
      (hit1 = true → s * numerical32 (getB32 s3.mem.params.bv i) ≤
        s * numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp1 v2) + 2 / 100000) ∧
      (hit1 = false → s * numerical32 (getB32 s3.mem.params.bv i) ≤
        s * numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp1 v2) + 13 / 10000)

theorem cslu_rs_q_abs_le {s : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {obs feats hNext : Array Binary32}
    (hInv : CsluZeroObsInv binaryProbeWireInterface s)
    (hObs : ∀ j, IsZero32 (getB32 obs j)) (hFeats : ∀ j, IsZero32 (getB32 feats j))
    (hBiasB : ∀ a : Fin 2, (getB32 s.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s.head.wBias a.val)| ≤ 10)
    {M H : ℚ} (hM0 : 0 ≤ M) (hML : M ≤ 1) (_hH0 : 0 ≤ H) (_hHL : H ≤ 1)
    (hWMemB : ∀ idx, |numerical32 (getB32 s.memHead.wMem idx)| ≤ M)
    (hHNextF : ∀ i, i < 16 → (getB32 hNext i).Finite ∧ |numerical32 (getB32 hNext i)| ≤ 1)
    (hHNextOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 hNext i))
    (hHNextG : ∀ i, i < 16 → i % 2 = 0 → |numerical32 (getB32 hNext i)| ≤ H * initGateUpper i)
    (a : Fin 2) :
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats hNext).val
    (getB32 qVals a.val).Finite ∧
    |numerical32 (getB32 qVals a.val) - numerical32 (getB32 s.head.wBias a.val)| ≤
      M * H * (145 / 128) + 1 / 10000 := by
  have hQ := evalQValuesCslu_zeroObs2_approx s obs feats hNext hInv hObs hFeats hBiasB
    (fun idx => (hWMemB idx).trans hML) hHNextF hHNextOdd a
  refine ⟨hQ.1, ?_⟩
  have hSumB : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 hNext (2 * k))| ≤ M * H * (145 / 128) := by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
              numerical32 (getB32 hNext (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8, M * H * initGateUpper (2 * k) := Finset.sum_le_sum fun k hk => by
          have hk8 := Finset.mem_range.mp hk
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hWMemB _) (hHNextG (2 * k) (by omega) (by omega)) (abs_nonneg _) hM0
      _ = M * H * ∑ k ∈ Finset.range 8, initGateUpper (2 * k) := by rw [← Finset.mul_sum]
      _ = M * H * (145 / 128) := by rw [sum_initGateUpper]
  have h1 := abs_le.mp hQ.2; have h2 := abs_le.mp hSumB
  rw [abs_le]; constructor <;> linarith

theorem csluStep_zeroObs_mem_cfg (s : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeWireInterface.iface)
    (hInv : CsluZeroObsInv binaryProbeWireInterface s)
    (hStepLt : s.stepCount < 127)
    (hTok : p.obs.tokens = [])
    (hMask : ∀ i : Fin binaryProbeWireInterface.iface.maxScalars, p.obs.scalarMask.get i = false)
    (pr : Acorn.Cslu.CsluPrevRecord 2) (hPr : s.prev = some pr)
    (sNext : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (obsArg : Array Binary32)
    (fwdRecArg : Array Binary32 × Array Binary32 × Array Binary32)
    (tdArg : Binary32)
    (hSNext : (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s p).2 = sNext)
    (hObsArg : (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val = obsArg)
    (hFwdArg : (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obsArg).val =
      fwdRecArg)
    (hTdArg : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg) s.cfg.baseCfg
          s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).2.add
        ((s.cfg.baseCfg.gamma.mul (getB32 (Acorn.Cslu.evalQValuesCsluCosted
            Acorn.Cslu.defaultCsluOps s obsArg
            (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obsArg
              fwdRecArg.2.2).val.1 fwdRecArg.2.2).val
          (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s.cfg.baseCfg
            (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obsArg
              (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obsArg
                fwdRecArg.2.2).val.1 fwdRecArg.2.2).val p.available s.actRng).val.1.val)).sub
          pr.base.qVal))).project Acorn.Cslu.defaultTdClip = tdArg) :
    let cfg := Acorn.Cslu.Config.forWire binaryProbeWireInterface
    let jPrev := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps cfg
      s.memHead.wMem s.head.wNl s.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val
    let recL := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s.mem jPrev tdArg).val
    let recA := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps cfg recL
      obsArg fwdRecArg.1 fwdRecArg.2.1 fwdRecArg.2.2).val
    sNext.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps cfg
      s.head s.memHead pr tdArg).val.2 ∧
    sNext.mem.params = recL.params ∧
    sNext.mem.traces.vBg = recL.traces.vBg ∧
    sNext.mem.traces.vBv = recL.traces.vBv ∧
    sNext.mem.traces.eBg = recA.traces.eBg ∧
    sNext.mem.traces.eBv = recA.traces.eBv ∧
    recL.traces.eBg = s.mem.traces.eBg ∧
    recL.traces.eBv = s.mem.traces.eBv ∧
    recL.dyn = s.mem.dyn := by
  subst hSNext; subst hTdArg; subst hFwdArg; subst hObsArg
  have h := (csluStep_zeroObs_mem_eq binaryProbeWireInterface s p
    hInv hStepLt hTok hMask).2.2 pr hPr
  rw [← csluWireFactory_step_eq] at h
  dsimp only at h ⊢
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg p.obs).val
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  set qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
    obs fwdB.1 fwdRec.2.2).val
  set act := (selectActionRawCosted defaultR2A2CapOps s.cfg.baseCfg qVals p.available
    s.actRng).val.1
  set rn := applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)
  set td := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    (rn.2.add ((s.cfg.baseCfg.gamma.mul (getB32 qVals act.val)).sub pr.base.qVal))).project
    Acorn.Cslu.defaultTdClip
  rwa [hInv.cfg_eq] at h

def CsluStepMemLink (s sNext : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr : Acorn.Cslu.CsluPrevRecord 2) (obsArg : Array Binary32)
    (fwdRecArg : Array Binary32 × Array Binary32 × Array Binary32) (tdArg : Binary32) : Prop :=
  let cfg := Acorn.Cslu.Config.forWire binaryProbeWireInterface
  let jPrev := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps cfg
    s.memHead.wMem s.head.wNl s.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val
  let recL := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg s.mem jPrev tdArg).val
  let recA := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps cfg recL
    obsArg fwdRecArg.1 fwdRecArg.2.1 fwdRecArg.2.2).val
  sNext.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps cfg
    s.head s.memHead pr tdArg).val.2 ∧
  sNext.mem.params = recL.params ∧
  sNext.mem.traces.vBg = recL.traces.vBg ∧
  sNext.mem.traces.vBv = recL.traces.vBv ∧
  sNext.mem.traces.eBg = recA.traces.eBg ∧
  sNext.mem.traces.eBv = recA.traces.eBv ∧
  recL.traces.eBg = s.mem.traces.eBg ∧
  recL.traces.eBv = s.mem.traces.eBv ∧
  recL.dyn = s.mem.dyn

theorem recAdvance_eSizes (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) rec obs fwdG fwdV fwdHNext).val
    out.traces.eBg.size = rec.traces.eBg.size ∧ out.traces.eBv.size = rec.traces.eBv.size := by
  unfold Acorn.Cslu.recAdvanceTracesCosted foldNatCosted
  dsimp only; rw [costedBind_val]
  have hLoop : ∀ rem start
      (acc : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32),
      let r := (foldNatRecCosted rem start acc fun (eBg, eBv, eWg, eWv) i =>
        let g := getB32 fwdG i; let v := getB32 fwdV i
        let g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps g)
        let v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
        let h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          (((v64.sub h64).mul g64).mul a64))
        let dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        let eBg' := setB32 eBg i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBg i) g dg)
        let eBv' := setB32 eBv i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBv i) g dv)
        CostedWith.bind (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface).sparseFanIn i g dg dv
          rec.wiring.inIdx obs eWg eWv) fun (eWg', eWv') =>
          CostedWith.op .sparseBackprop (eBg', eBv', eWg', eWv')).val
      r.1.size = acc.1.size ∧ r.2.1.size = acc.2.1.size := by
    intro rem; induction rem with
    | zero => intro start acc; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨rfl, rfl⟩
    | succ rem ih =>
      intro start acc
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      exact ⟨(ih (start + 1) _).1.trans (setB32_size _ _ _),
        (ih (start + 1) _).2.trans (setB32_size _ _ _)⟩
  rw [CostedWith.op_val]
  exact hLoop _ 0 (rec.traces.eBg, rec.traces.eBv, rec.traces.eWg, rec.traces.eWv)

set_option maxRecDepth 16384 in
private theorem unitAct32_gate_negZero :
    Acorn.Cslu.unitAct32 .gate ⟨0x80000000⟩ = ⟨0x3f000000⟩ := by decide

set_option maxRecDepth 16384 in
private theorem unitAct32_gate_zero :
    Acorn.Cslu.unitAct32 .gate .zero = ⟨0x3f000000⟩ := by decide

theorem unitAct32_gate_negZero_eq_zero :
    Acorn.Cslu.unitAct32 .gate ⟨0x80000000⟩ = Acorn.Cslu.unitAct32 .gate .zero :=
  unitAct32_gate_negZero.trans unitAct32_gate_zero.symm

theorem recLearn_bg_finite (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32)
    (td : Binary32) (i : Nat) (hBgF : (getB32 rec.params.bg i).Finite) :
    (getB32 (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) rec jPrev td).val.params.bg i).Finite :=
  by
  unfold Acorn.Cslu.recLearnCosted
  by_cases hTd : (td == .zero) = true
  · rw [CostedWith.ite_val, ite_eq_left hTd, CostedWith.op_val]; exact hBgF
  · rw [CostedWith.ite_val, ite_eq_right hTd, costedBind_val]
    by_cases hJ : (Acorn.Cslu.anyNonZeroCosted jPrev
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface).memUnits).val = true
    · rw [CostedWith.ite_val, ite_eq_left hJ,
        AcornVerif.V2.CsluBridge.recLearnCoreCosted_val]
      dsimp only
      unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; dsimp only
      have hLoop : ∀ (sc : Binary32) (rs : Array Binary32) (rem start : Nat)
          (arr : Array Binary32),
          (getB32 arr i).Finite →
          (getB32 (foldNatRecCosted rem start arr fun arr idx =>
            let r := getB32 rs idx
            let next :=
              if r == .zero then arr
              else
                let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                  (getB32 arr idx))
                let upd := Conversion.narrow (cur.add ((Conversion.widen (Acorn.Cslu.admitCsluOp
                  Acorn.Cslu.defaultCsluOps sc)).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
                  Acorn.Cslu.defaultCsluOps r))))
                setB32 arr idx (Acorn.Cslu.defaultCsluOps.clampParam
                  (Acorn.Cslu.Config.forWire binaryProbeWireInterface) .gateBias upd)
            CostedWith.op .sparseBackprop next).val i).Finite := by
        intro sc rs rem; induction rem with
        | zero => intro start arr hF; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hF
        | succ rem ih =>
          intro start arr hF
          unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
          apply ih (start + 1)
          by_cases hR : (getB32 rs start == .zero) = true
          · rw [ite_eq_left hR]; exact hF
          · rw [ite_eq_right hR]
            by_cases hEq : i = start
            · subst hEq
              by_cases hLt : i < arr.size
              · rw [getB32_setB32_eq arr i _ hLt]
                exact (AcornVerif.Intent.CsluImplementation.clampParam32_exact
                  binaryProbeWireInterface .gateBias _).1
              · unfold setB32; rw [dite_eq_right hLt]; exact hF
            · rw [getB32_setB32_ne arr start i _ hEq]; exact hF
      exact hLoop _ _ _ 0 rec.params.bg hBgF
    · rw [CostedWith.ite_val, ite_eq_right hJ, CostedWith.op_val]; exact hBgF

structure RsCsluState2 (seed : UInt64) (a0 : Fin 2) (hit1 : Bool)
    (s2 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr2 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s2
  stepCnt : s2.stepCount = 2
  rng : s2.actRng = Rng.advance 4 (csluSeedToRng seed)
  sigmaR : s2.sigmaR = Binary32.one
  prev : s2.prev = some pr2
  prAct : pr2.base.action = otherFin2 a0
  prQ0 : IsZero32 pr2.base.qVal
  prPrevH : pr2.prevH = s2.mem.dyn.hCur
  wBiasA0 : (getB32 s2.head.wBias a0.val).Finite ∧
    |numerical32 (getB32 s2.head.wBias a0.val) - (if hit1 then 1 / 16 else -(1 / 16))| ≤
      2 / 100000
  wBiasA1 : getB32 s2.head.wBias (otherFin2 a0).val = .zero
  bBiasA0 : (getB32 s2.head.betaBias a0.val).Finite ∧
    numerical32 (getB32 s2.head.betaBias a0.val) = numerical32 r2a2BetaBiasInitConst
  bBiasA1 : getB32 s2.head.betaBias (otherFin2 a0).val = r2a2BetaBiasInitConst
  hBiasA1 : getB32 s2.head.hBias (otherFin2 a0).val = .zero
  wMemEq : ∀ idx, numerical32 (getB32 s2.memHead.wMem idx) =
    numerical32 (getB32
      (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem idx)
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s2.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s2.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s2.memHead.betaMem (a.val * 16 + i)) ≤ -469 / 100
  bgEq : ∀ i, i < 16 → (getB32 s2.mem.params.bg i).Finite ∧
    numerical32 (getB32 s2.mem.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i)
  bvB : ∀ i, i < 16 → (getB32 s2.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s2.mem.params.bv i)| ≤ 502 / 10000
  bvSign : ∀ i, i < 16 → i % 2 = 0 →
    0 ≤ s0Sign a0 hit1
      (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem i *
      numerical32 (getB32 s2.mem.params.bv i)
  hCurZ : ∀ i, i < 16 → IsZero32 (getB32 s2.mem.dyn.hCur i)
  eBgSz : s2.mem.traces.eBg.size = 16
  eBvSz : s2.mem.traces.eBv.size = 16
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s2.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s2.mem.traces.eBg i)| ≤ 2 / 100000
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s2.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s2.mem.traces.eBv i) ∧
    |numerical32 (getB32 s2.mem.traces.eBv i) - (2 - g0Val i) * g0Val i| ≤ 5 / 100000
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s2.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s2.mem.traces.vBv i) ∧
    numerical32 (getB32 s2.mem.traces.vBv i) ≤ 1024
  big1 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
    ∃ gp1 : Binary32, gp1.Finite ∧
      0 ≤ s0Sign a0 hit1 wMem0 i * numerical32 gp1 ∧
      |numerical32 gp1 - (if hit1 then (1 : ℚ) else -1) *
        numerical32 (getB32 wMem0 (a0.val * 16 + i)) * g0Val i| ≤ 3 / 1000000 ∧
      numerical32 (getB32 s2.mem.traces.vBv i) = |numerical32 gp1| ∧
      |numerical32 (getB32 s2.mem.params.bv i) -
        numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp1 (getB32 s2.mem.traces.vBv i))| ≤ 1 / 100000


structure RsCsluState4 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s4 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr4 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s4
  stepCnt : s4.stepCount = 4
  rng : s4.actRng = Rng.advance 8 (csluSeedToRng seed)
  sigmaR : s4.sigmaR = Binary32.one
  prev : s4.prev = some pr4
  prAct : pr4.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr4.prevH = s4.mem.dyn.hCur
  wBiasA2F : (getB32 s4.head.wBias (if hit1 then a0 else otherFin2 a0).val).Finite
  wBiasA2B :
    let wA2 := numerical32 (getB32 s4.head.wBias (if hit1 then a0 else otherFin2 a0).val)
    (same = true → hit1 = true → 117 / 1000 ≤ wA2 ∧ wA2 ≤ 134 / 1000) ∧
    (same = true → hit1 = false → 54 / 1000 ≤ wA2 ∧ wA2 ≤ 72 / 1000) ∧
    (same = false → hit1 = true → -(9 / 1000) ≤ wA2 ∧ wA2 ≤ 71 / 10000) ∧
    (same = false → hit1 = false → -(72 / 1000) ≤ wA2 ∧ wA2 ≤ -(550 / 10000))
  wBiasOthF : (getB32 s4.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  wBiasOthB :
    let wO := numerical32 (getB32 s4.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val)
    (hit1 = true → 33 / 10000 ≤ wO ∧ wO ≤ 45 / 10000) ∧
    (hit1 = false → |wO + 1 / 16| ≤ 2 / 100000)
  bBiasA2F : (getB32 s4.head.betaBias (if hit1 then a0 else otherFin2 a0).val).Finite
  bBiasA2B :
    numerical32 r2a2BetaBiasInitConst - 91 / 1000 ≤
      numerical32 (getB32 s4.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ∧
    numerical32 (getB32 s4.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ≤
      numerical32 r2a2BetaBiasInitConst + 802 / 10000
  bBiasOthF : (getB32 s4.head.betaBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  bBiasOthV : numerical32 (getB32 s4.head.betaBias
    (otherFin2 (if hit1 then a0 else otherFin2 a0)).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr4.base.qVal.Finite
  prQValB :
    (hit1 = true → 6248 / 100000 - 9 / 1000 ≤ numerical32 pr4.base.qVal ∧
      numerical32 pr4.base.qVal ≤ 6252 / 100000 + 17 / 1000) ∧
    (hit1 = false → -(4 / 10000) - 9 / 1000 ≤ numerical32 pr4.base.qVal ∧
      numerical32 pr4.base.qVal ≤ 4 / 10000 + 17 / 1000)
  wMemOth : ∀ i, i < 16 →
    let a2 := if hit1 then a0 else otherFin2 a0
    numerical32 (getB32 s4.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        ((otherFin2 a2).val * 16 + i))
  wMemA2 : ∀ i, i < 16 → i % 2 = 0 →
    let a2 := if hit1 then a0 else otherFin2 a0
    |numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + i)) -
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        (a2.val * 16 + i))| ≤ (11 / 10000) * initGateUpper i + 1 / 100000
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s4.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s4.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s4.memHead.betaMem (a.val * 16 + i)) ≤ -447 / 100
  bg : ∀ i, i < 16 → (getB32 s4.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s4.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      1004 / 10000
  bv : ∀ i, i < 16 → (getB32 s4.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s4.mem.params.bv i)| ≤ 1506 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤ (160 / 1000) * initGateUpper i ∧
    |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤ 105 / 1000
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s4.mem.traces.eBg i)| ≤ 1
  eBgSz : s4.mem.traces.eBg.size = 16
  eBvSz : s4.mem.traces.eBv.size = 16
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s4.mem.traces.eBv i) ∧
    numerical32 (getB32 s4.mem.traces.eBv i) ≤ 3
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s4.mem.traces.vBv i) ∧
    numerical32 (getB32 s4.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    -(82 / 10000) ≤ s * numerical32 (getB32 s4.mem.dyn.hCur i) ∧
    (same = true → -(8 / 1000) ≤ s * numerical32 (getB32 s4.mem.params.bv i)) ∧
    (same = false → s * numerical32 (getB32 s4.mem.params.bv i) ≤ 2 / 1000)


structure RsCsluState5 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s5 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr5 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s5
  stepCnt : s5.stepCount = 5
  rng : s5.actRng = Rng.advance 10 (csluSeedToRng seed)
  sigmaR : s5.sigmaR = Binary32.one
  prev : s5.prev = some pr5
  prAct : pr5.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr5.prevH = s5.mem.dyn.hCur
  wBiasA2F : (getB32 s5.head.wBias (if hit1 then a0 else otherFin2 a0).val).Finite
  wBiasA2B :
    let wA2 := numerical32 (getB32 s5.head.wBias (if hit1 then a0 else otherFin2 a0).val)
    (same = true → hit1 = true → 167 / 1000 ≤ wA2 ∧ wA2 ≤ 225 / 1000) ∧
    (same = true → hit1 = false → 104 / 1000 ≤ wA2 ∧ wA2 ≤ 163 / 1000) ∧
    (same = false → hit1 = true → -(96 / 1000) ≤ wA2 ∧ wA2 ≤ -(46 / 1000)) ∧
    (same = false → hit1 = false → -(160 / 1000) ≤ wA2 ∧ wA2 ≤ -(108 / 1000))
  wBiasOthF : (getB32 s5.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  wBiasOthB :
    let wO := numerical32 (getB32 s5.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val)
    (hit1 = true → 33 / 10000 ≤ wO ∧ wO ≤ 45 / 10000) ∧
    (hit1 = false → |wO + 1 / 16| ≤ 2 / 100000)
  bBiasA2F : (getB32 s5.head.betaBias (if hit1 then a0 else otherFin2 a0).val).Finite
  bBiasA2B :
    numerical32 r2a2BetaBiasInitConst - 182 / 1000 ≤
      numerical32 (getB32 s5.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ∧
    numerical32 (getB32 s5.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ≤
      numerical32 r2a2BetaBiasInitConst + 1604 / 10000
  bBiasOthF : (getB32 s5.head.betaBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  bBiasOthV : numerical32 (getB32 s5.head.betaBias
    (otherFin2 (if hit1 then a0 else otherFin2 a0)).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr5.base.qVal.Finite
  prQValAbs : |numerical32 pr5.base.qVal| ≤ 2 / 10
  prQDiff :
    let a2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    (same = true →
      numerical32 pr5.base.qVal ≤ numerical32 (getB32 s5.head.wBias a2.val) - 16 / 1000) ∧
    (same = false →
      numerical32 (getB32 s5.head.wBias a2.val) + 52 / 1000 +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s5.mem.dyn.hCur (2 * k)) - 15 / 10000 ≤
        numerical32 pr5.base.qVal)
  wMemOth : ∀ i, i < 16 →
    let a2 := if hit1 then a0 else otherFin2 a0
    numerical32 (getB32 s5.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        ((otherFin2 a2).val * 16 + i))
  wMemA2 : ∀ i, i < 16 → i % 2 = 0 →
    let a2 := if hit1 then a0 else otherFin2 a0
    |numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + i)) -
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        (a2.val * 16 + i))| ≤ (49 / 10000) * initGateUpper i + 2 / 100000
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s5.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s5.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s5.memHead.betaMem (a.val * 16 + i)) ≤ -436 / 100
  bg : ∀ i, i < 16 → (getB32 s5.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s5.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      1506 / 10000
  bv : ∀ i, i < 16 → (getB32 s5.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s5.mem.params.bv i)| ≤ 2008 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ (330 / 1000) * initGateUpper i ∧
    |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ 155 / 1000
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s5.mem.traces.eBg i)| ≤ 2
  eBgSz : s5.mem.traces.eBg.size = 16
  eBvSz : s5.mem.traces.eBv.size = 16
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s5.mem.traces.eBv i) ∧
    numerical32 (getB32 s5.mem.traces.eBv i) ≤ 3
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s5.mem.traces.vBv i) ∧
    numerical32 (getB32 s5.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    (same = true →
      -(83 / 10000) ≤ s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
      -(8 / 1000) ≤ s * numerical32 (getB32 s5.mem.params.bv i)) ∧
    (same = false →
      s * numerical32 (getB32 s5.mem.params.bv i) ≤ 2 / 1000 ∧
      min (-(821 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
        (admit32 (getB32 s5.mem.params.bv i))) - 2 / 100000) ≤
        s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
      s * numerical32 (getB32 s5.mem.dyn.hCur i) ≤
        (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
          22 / 10000)


structure RsCsluState6 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s6 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr6 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s6
  stepCnt : s6.stepCount = 6
  rng : s6.actRng = Rng.advance 12 (csluSeedToRng seed)
  sigmaR : s6.sigmaR = Binary32.one
  prev : s6.prev = some pr6
  prAct : pr6.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr6.prevH = s6.mem.dyn.hCur
  wBiasA2F : (getB32 s6.head.wBias (if hit1 then a0 else otherFin2 a0).val).Finite
  wBiasA2B :
    let wA2 := numerical32 (getB32 s6.head.wBias (if hit1 then a0 else otherFin2 a0).val)
    (same = true → hit1 = true → 162 / 1000 ≤ wA2 ∧ wA2 ≤ 266 / 1000) ∧
    (same = true → hit1 = false → 99 / 1000 ≤ wA2 ∧ wA2 ≤ 204 / 1000) ∧
    (same = false → hit1 = true → -(137 / 1000) ≤ wA2 ∧ wA2 ≤ -(47 / 1000)) ∧
    (same = false → hit1 = false → -(201 / 1000) ≤ wA2 ∧ wA2 ≤ -(109 / 1000))
  wBiasOthF : (getB32 s6.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  wBiasOthB :
    let wO := numerical32 (getB32 s6.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val)
    (hit1 = true → 33 / 10000 ≤ wO ∧ wO ≤ 45 / 10000) ∧
    (hit1 = false → |wO + 1 / 16| ≤ 2 / 100000)
  bBiasA2F : (getB32 s6.head.betaBias (if hit1 then a0 else otherFin2 a0).val).Finite
  bBiasA2B :
    numerical32 r2a2BetaBiasInitConst - 273 / 1000 ≤
      numerical32 (getB32 s6.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ∧
    numerical32 (getB32 s6.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ≤
      numerical32 r2a2BetaBiasMaxConst
  bBiasOthF : (getB32 s6.head.betaBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  bBiasOthV : numerical32 (getB32 s6.head.betaBias
    (otherFin2 (if hit1 then a0 else otherFin2 a0)).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr6.base.qVal.Finite
  prQDiff :
    let a2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    (same = true →
      0 ≤ numerical32 pr6.base.qVal ∧
      numerical32 pr6.base.qVal ≤ numerical32 (getB32 s6.head.wBias a2.val) + 65 / 1000) ∧
    (same = false →
      numerical32 (getB32 s6.head.wBias a2.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s6.mem.dyn.hCur (2 * k)) - 15 / 10000 ≤
        numerical32 pr6.base.qVal ∧
      |numerical32 pr6.base.qVal| ≤ 3 / 10)
  wMemOth : ∀ i, i < 16 →
    let a2 := if hit1 then a0 else otherFin2 a0
    numerical32 (getB32 s6.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        ((otherFin2 a2).val * 16 + i))
  wMemA2 : ∀ i, i < 16 → i % 2 = 0 →
    let a2 := if hit1 then a0 else otherFin2 a0
    |numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + i)) -
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        (a2.val * 16 + i))| ≤ (82 / 10000) * initGateUpper i + 3 / 100000
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s6.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s6.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s6.memHead.betaMem (a.val * 16 + i)) ≤ -425 / 100
  bg : ∀ i, i < 16 → (getB32 s6.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s6.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      2008 / 10000
  bv : ∀ i, i < 16 → (getB32 s6.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s6.mem.params.bv i)| ≤ 2510 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s6.mem.dyn.hCur i)| ≤ (570 / 1000) * initGateUpper i ∧
    |numerical32 (getB32 s6.mem.dyn.hCur i)| ≤ 205 / 1000
  eBgSz : s6.mem.traces.eBg.size = 16
  eBvSz : s6.mem.traces.eBv.size = 16
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s6.mem.traces.eBg i)| ≤ 2
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s6.mem.traces.eBv i) ∧
    numerical32 (getB32 s6.mem.traces.eBv i) ≤ 4
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s6.mem.traces.vBv i) ∧
    numerical32 (getB32 s6.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    (same = true →
      -(84 / 10000) ≤ s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
      -(59 / 1000) ≤ s * numerical32 (getB32 s6.mem.params.bv i)) ∧
    (same = false →
      s * numerical32 (getB32 s6.mem.params.bv i) ≤ 2 / 1000 ∧
      min (-(822 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
        (admit32 (getB32 s6.mem.params.bv i))) - 4 / 100000) ≤
        s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
      s * numerical32 (getB32 s6.mem.dyn.hCur i) ≤
        (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
          221 / 100000)


structure RsCsluState7 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s7 : Acorn.Cslu.CsluState binaryProbeWireInterface) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s7
  rng : s7.actRng = Acorn.Rng.advance 14 (csluSeedToRng seed)
  stepCnt : s7.stepCount = 7
  wBiasGap :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 143 / 1000 ≤ numerical32 (getB32 s7.head.wBias a2.val) -
      numerical32 (getB32 s7.head.wBias (otherFin2 a2).val)) ∧
    (same = false → 435 / 10000 ≤ numerical32 (getB32 s7.head.wBias (otherFin2 a2).val) -
      numerical32 (getB32 s7.head.wBias a2.val))
  wBiasAll : ∀ a : Fin 2, (getB32 s7.head.wBias a.val).Finite ∧
    |numerical32 (getB32 s7.head.wBias a.val)| ≤ 10
  wMemOth :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    ∀ i, i < 16 →
      numerical32 (getB32 s7.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32
          (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
          ((otherFin2 a2).val * 16 + i))
  wMemA2 :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32
          (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
          (a2.val * 16 + i))| ≤ (162 / 10000) * initGateUpper i + 4 / 100000
  wMemB : ∀ idx, |numerical32 (getB32 s7.memHead.wMem idx)| ≤ 1 / 10
  bg : ∀ i, i < 16 → i % 2 = 0 → (getB32 s7.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s7.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      2510 / 10000
  bv : ∀ i, i < 16 → (getB32 s7.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s7.mem.params.bv i)| ≤ 3012 / 10000
  hCur :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s7.mem.dyn.hCur i).Finite ∧
      |numerical32 (getB32 s7.mem.dyn.hCur i)| ≤ (890 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 s7.mem.dyn.hCur i)| ≤ 256 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true →
          -(84 / 10000) - (60 / 1000) * ((124 / 100) * initGateUpper i + 1 / 100000) ≤
            s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.dyn.hCur i)) ∧
        (same = false → s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.dyn.hCur i) ≤
          rsH6Upper i))
  bvBig :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true → -(110 / 1000) ≤
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.params.bv i)) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.params.bv i) ≤ 523 / 10000)

theorem rsH6Upper_from_cube (k : Nat) (hk : k < 8) :
    (1 - (g0Val (2 * k) / (124 / 100) - 1 / 100000)) ^ 3 *
        ((160 / 1000) * initGateUpper (2 * k)) + 23 / 10000 ≤ rsH6Upper (2 * k) := by
  have hG0 := g0Val_bounds (2 * k) (by omega) (by omega)
  have hLo := g0Val_lower_k k hk
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hLo.1 rfl
    have hA : 1 - (g0Val 0 / (124 / 100) - 1 / 100000) ≤ 597 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 0 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (64 / 128)) + 23 / 10000 ≤ 20 / 1000; nlinarith
  · have h1 := hLo.2.1 rfl
    have hA : 1 - (g0Val 2 / (124 / 100) - 1 / 100000) ≤ 791 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 2 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (36 / 128)) + 23 / 10000 ≤ 25 / 1000; nlinarith
  · have h1 := hLo.2.2.1 rfl
    have hA : 1 - (g0Val 4 / (124 / 100) - 1 / 100000) ≤ 888 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 4 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (20 / 128)) + 23 / 10000 ≤ 20 / 1000; nlinarith
  · have h1 := hLo.2.2.2 rfl
    have hA : 1 - (g0Val 6 / (124 / 100) - 1 / 100000) ≤ 936 / 1000 := by linarith
    have h0 : 0 ≤ 1 - (g0Val 6 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (12 / 128)) + 23 / 10000 ≤ 15 / 1000; nlinarith
  · have hA : 1 - (g0Val 8 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 8 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (6 / 128)) + 23 / 10000 ≤ 10 / 1000; nlinarith
  · have hA : 1 - (g0Val 10 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 10 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (4 / 128)) + 23 / 10000 ≤ 8 / 1000; nlinarith
  · have hA : 1 - (g0Val 12 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 12 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (2 / 128)) + 23 / 10000 ≤ 5 / 1000; nlinarith
  · have hA : 1 - (g0Val 14 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 14 / (124 / 100) - 1 / 100000) := by linarith [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (1 / 128)) + 23 / 10000 ≤ 4 / 1000; nlinarith

theorem rsH7Upper_step (k : Nat) (hk : k < 8) (g7 : ℚ)
    (hGLo : g0Val (2 * k) / (130 / 100) - 1 / 100000 ≤ g7) (_hG0 : 0 ≤ g7)
    (hGHi : g7 ≤ (130 / 100) * initGateUpper (2 * k) + 1 / 100000) :
    (1 - g7) * rsH6Upper (2 * k) + g7 * (525 / 10000) + 1 / 1000000 ≤ rsH7Upper (2 * k) := by
  have hLo := g0Val_lower_k k hk
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hLo.1 rfl
    change (1 - g7) * (20 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 47 / 1000
    change g7 ≤ (130 / 100) * (64 / 128) + 1 / 100000 at hGHi; linarith
  · have h1 := hLo.2.1 rfl
    change (1 - g7) * (25 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 40 / 1000
    change g7 ≤ (130 / 100) * (36 / 128) + 1 / 100000 at hGHi; linarith
  · have h1 := hLo.2.2.1 rfl
    change (1 - g7) * (20 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 29 / 1000
    change g7 ≤ (130 / 100) * (20 / 128) + 1 / 100000 at hGHi; linarith
  · have h1 := hLo.2.2.2 rfl
    change (1 - g7) * (15 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 21 / 1000
    change g7 ≤ (130 / 100) * (12 / 128) + 1 / 100000 at hGHi; linarith
  · change (1 - g7) * (10 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 14 / 1000
    change g7 ≤ (130 / 100) * (6 / 128) + 1 / 100000 at hGHi; linarith
  · change (1 - g7) * (8 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 11 / 1000
    change g7 ≤ (130 / 100) * (4 / 128) + 1 / 100000 at hGHi; linarith
  · change (1 - g7) * (5 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 7 / 1000
    change g7 ≤ (130 / 100) * (2 / 128) + 1 / 100000 at hGHi; linarith
  · change (1 - g7) * (4 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 5 / 1000
    change g7 ≤ (130 / 100) * (1 / 128) + 1 / 100000 at hGHi; linarith

theorem rsSmallH7_le_big (k : Nat) (hk : k < 8) :
    (201 / 10000 : ℚ) * min (306 / 1000) ((1300 / 1000) * initGateUpper (2 * k)) ≤
      (1771 / 10000) * rsH7Upper (2 * k) := by
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold initGateUpper rsH7Upper; norm_num)

theorem rsSmallH6_le_big (k : Nat) (hk : k < 8) :
    (201 / 10000 : ℚ) * min (256 / 1000) ((890 / 1000) * initGateUpper (2 * k)) ≤
      (1771 / 10000) * rsH6Upper (2 * k) + 2 / 1000 := by
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold initGateUpper rsH6Upper; norm_num)


theorem cslu_rs_step6_sumDiff {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 false s6 pr6)
    (hNext : Array Binary32)
    (hF : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 hNext i)| ≤ 256 / 1000 ∧
      |numerical32 (getB32 hNext i) - numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        (58 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface
          seed).memHead.wMem (a0.val * 16 + i))| →
        s0Sign a0 hit1 (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
          i * (numerical32 (getB32 hNext i) - numerical32 (getB32 s6.mem.dyn.hCur i)) ≤
          (14 / 1000) * initGateUpper i + 1 / 100000)) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (∑ k ∈ Finset.range 8,
      numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 hNext (2 * k))) -
    (∑ k ∈ Finset.range 8,
      numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) ≤ 13 / 1000 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  rw [← Finset.sum_sub_distrib]
  calc ∑ k ∈ Finset.range 8, _
      ≤ ∑ k ∈ Finset.range 8,
          ((59 / 10000 + (82 / 10000) * (256 / 1000)) * initGateUpper (2 * k) +
           1 / 10000) := Finset.sum_le_sum fun k hk => by
        have hk8 := Finset.mem_range.mp hk
        have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
        have hFk := hF (2 * k) (by omega) (by omega)
        have hDW := hSt6.wMemA2 (2 * k) (by omega) (by omega)
        have hId : numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 hNext (2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s6.mem.dyn.hCur (2 * k)) =
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              (numerical32 (getB32 hNext (2 * k)) -
               numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) +
            (numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
             numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
              numerical32 (getB32 hNext (2 * k)) := by ring
        rw [hId]
        have hIU : 0 ≤ initGateUpper (2 * k) := by
          linarith only [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
            (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
        have hP2 : |(numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
            numerical32 (getB32 hNext (2 * k))| ≤
            ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000) := by
          rw [abs_mul]; exact mul_le_mul hDW hFk.1 (abs_nonneg _) (by linarith only [hIU])
        have hP1 : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            (numerical32 (getB32 hNext (2 * k)) -
             numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) ≤
            (59 / 10000) * initGateUpper (2 * k) + 5 / 100000 := by
          by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
          · have hDM := hFk.2.2 hBig
            have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
            have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                (numerical32 (getB32 hNext (2 * k)) -
                 numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) =
                (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 hNext (2 * k)) -
                 numerical32 (getB32 s6.mem.dyn.hCur (2 * k)))) := by
              calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                    (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                     (numerical32 (getB32 hNext (2 * k)) -
                      numerical32 (getB32 s6.mem.dyn.hCur (2 * k)))) := by rw [hS2, one_mul]
                _ = _ := by ring
            rw [hProd]
            have hWLo := hW.2.2.2.2.2.2.1
            have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) *
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) ≤ 885 / 10000 := by
              have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
                cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
                · exact hW.2.2.2.1
                · exact hW.2.2.1
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                (rw [hSC]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
                 linarith only [hB'.1, hB'.2])
            have hX0 : 0 ≤ s0Sign a0 hit1 wMem0 (2 * k) *
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) := by
              dsimp only [a2] at hWLo ⊢; linarith only [hWLo, hBig]
            have hR0 : 0 ≤ (14 / 1000 : ℚ) * initGateUpper (2 * k) + 1 / 100000 := by
              linarith only [hIU]
            have hM1 := mul_le_mul_of_nonneg_left hDM hX0
            have hM2 := mul_le_mul_of_nonneg_right hWA2 hR0
            linarith only [hM1, hM2, hIU]
          · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤
                1 / 100 + 1 / 100000 := by
              have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
              have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                lt_of_not_ge hBig
              have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| :=
                abs_nonneg _
              dsimp only [a2] at h1 h2 ⊢
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                (rw [hSC] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
                 rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
            have hP := mul_le_mul hWLe hFk.2.1 (abs_nonneg _) (by norm_num)
            rw [← abs_mul] at hP; linarith only [(abs_le.mp hP).2, hIU]
        linarith only [(abs_le.mp hP2).2, hP1]
    _ = (59 / 10000 + (82 / 10000) * (256 / 1000)) * (145 / 128) + 8 * (1 / 10000) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; norm_num
    _ ≤ 13 / 1000 := by norm_num

theorem binaryProbePercept_empty_obs (p : PolyPercept binaryProbeInterface) :
    p.obs.tokens = [] ∧
      ∀ i : Fin binaryProbeInterface.maxScalars, p.obs.scalarMask.get i = false := by
  rcases p with ⟨⟨toks, hToks, _, _⟩, _, _, _⟩
  exact ⟨List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks),
    fun i => (Nat.not_lt_zero i.val i.isLt).elim⟩

end AcornVerif.V2.CsluRegimeShift
