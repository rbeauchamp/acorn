module

public import AcornVerif.V2.CsluPerceivingStep4Part1a1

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

theorem unitAct32_value_gain_props (x : Binary32) (hx : x.Finite)
    (hxB : |numerical32 x| ≤ 1 / 3) :
    (Acorn.Cslu.unitAct32 .value x).Finite ∧
    |numerical32 (Acorn.Cslu.unitAct32 .value x)| ≤ |numerical32 x| + 1 / 4000000 ∧
    (∀ c B L : ℚ, 0 ≤ B → 0 ≤ L → B - L ≤ c * numerical32 x →
      (94 / 100) * B - L - |c| / 4000000 ≤ c * numerical32 (Acorn.Cslu.unitAct32 .value x)) := by
  have hU := AcornVerif.Intent.CsluImplementation.unitAct32_props x
  have hErr : |(numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ) -
      realTanh (numerical32 x : ℝ)| ≤ 1 / 4000000 :=
    (hU.2.2.2.2.2.2.2.2 hx).trans (by norm_num)
  have hMain := realTanh_abs_le (numerical32 x : ℝ)
  have hDiffR : |realTanh (numerical32 x : ℝ) - (numerical32 x : ℝ)| ≤
      |(numerical32 x : ℝ)| ^ 3 / 2 := by
    have hNonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → t - t ^ 3 / 2 ≤ realTanh t := by
      intro t ht0 ht1
      rw [realTanh_eq_expm1]
      have hDen : 0 < 2 + (Real.exp (2 * t) - 1) := by linarith only [Real.exp_pos (2 * t)]
      rw [le_div_iff₀ hDen]
      have hExp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith only [ht0]) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one] at hExp
      have hPoly : (1 - t + t ^ 3 / 2) * (1 + 2 * t + (2 * t) ^ 2 / 2 + (2 * t) ^ 3 / 6) -
          (1 + t - t ^ 3 / 2) = t ^ 3 * ((1 - t) / 3 + t ^ 2 + 2 / 3 * t ^ 3) := by ring
      have hPolyNN : 0 ≤ t ^ 3 * ((1 - t) / 3 + t ^ 2 + 2 / 3 * t ^ 3) :=
        mul_nonneg (pow_nonneg ht0 3) (by nlinarith only [ht0, ht1, pow_nonneg ht0 3])
      have hC : 0 ≤ 1 - t + t ^ 3 / 2 := by nlinarith only [ht0, ht1, pow_nonneg ht0 3]
      nlinarith only [hExp, hPoly, hPolyNN, hC]
    have hxR : |(numerical32 x : ℝ)| ≤ 1 / 3 := by simpa using cast_abs_le_real hxB
    by_cases hx0 : (0 : ℝ) ≤ (numerical32 x : ℝ)
    · have h1 := hNonneg _ hx0 (by rwa [abs_of_nonneg hx0] at hxR)
      have h2 := realTanh_abs_le (numerical32 x : ℝ)
      rw [abs_of_nonneg hx0, abs_of_nonneg (realTanh_nonneg_of_nonneg hx0)] at h2
      rw [abs_of_nonneg hx0, abs_le]; constructor <;> linarith only [h1, h2, pow_nonneg hx0 3]
    · push Not at hx0
      have hN : 0 ≤ -(numerical32 x : ℝ) := by linarith
      have h1 := hNonneg _ hN (by rwa [abs_of_neg hx0] at hxR)
      have h2 := realTanh_abs_le (-(numerical32 x : ℝ))
      rw [abs_of_nonneg hN, abs_of_nonneg (realTanh_nonneg_of_nonneg hN)] at h2
      have hOdd := realTanh_odd (numerical32 x : ℝ)
      rw [abs_of_neg hx0, show realTanh (numerical32 x : ℝ) - (numerical32 x : ℝ) =
        -(realTanh (-(numerical32 x : ℝ)) - (-(numerical32 x : ℝ))) by linarith only [hOdd],
        abs_neg, abs_le]
      constructor <;> linarith only [h1, h2, pow_nonneg hN 3]
  refine ⟨hU.2.2.2.1, ?_, fun c B L hB hL hCX => ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ)
      (realTanh (numerical32 x : ℝ))
    linarith only [h1, hErr, hMain]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hBR : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hCXR : (B : ℝ) - (L : ℝ) ≤ (c : ℝ) * (numerical32 x : ℝ) := by exact_mod_cast hCX
    have hxR : |(numerical32 x : ℝ)| ≤ 1 / 3 := by simpa using cast_abs_le_real hxB
    have hRT : (94 / 100 : ℝ) * (B : ℝ) - (L : ℝ) ≤ (c : ℝ) * realTanh (numerical32 x : ℝ) := by
      by_cases hSign : 0 ≤ (c : ℝ) * (numerical32 x : ℝ)
      · have hE1 : |(c : ℝ) * (realTanh (numerical32 x : ℝ) - (numerical32 x : ℝ))| ≤
            (1 / 18) * ((c : ℝ) * (numerical32 x : ℝ)) := by
          rw [abs_mul]
          have hP1 : |(numerical32 x : ℝ)| ^ 3 / 2 ≤ (1 / 18) * |(numerical32 x : ℝ)| := by
            have hSq : |(numerical32 x : ℝ)| ^ 2 ≤ 1 / 9 := by
              nlinarith only [hxR, abs_nonneg (numerical32 x : ℝ)]
            nlinarith only [hSq, abs_nonneg (numerical32 x : ℝ)]
          have hM := mul_le_mul_of_nonneg_left (hDiffR.trans hP1) (abs_nonneg (c : ℝ))
          have hRhs : |(c : ℝ)| * ((1 / 18 : ℝ) * |(numerical32 x : ℝ)|) =
              (1 / 18 : ℝ) * ((c : ℝ) * (numerical32 x : ℝ)) := by
            rw [← mul_assoc, mul_comm |(c : ℝ)| (1 / 18 : ℝ), mul_assoc, ← abs_mul,
              abs_of_nonneg hSign]
          rwa [hRhs] at hM
        have hE1' := (abs_le.mp hE1).1
        linarith only [hE1', hCXR, hBR, hLR]
      · have hAbs : |(c : ℝ) * realTanh (numerical32 x : ℝ)| ≤
            |(c : ℝ) * (numerical32 x : ℝ)| := by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hMain (abs_nonneg _)
        have hNeg : |(c : ℝ) * (numerical32 x : ℝ)| = -((c : ℝ) * (numerical32 x : ℝ)) :=
          abs_of_neg (lt_of_not_ge hSign)
        have hB1 := (abs_le.mp (hAbs.trans (le_of_eq hNeg))).1
        linarith only [hB1, hCXR, hBR]
    have hDiff : |(c : ℝ) * ((numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ) -
        realTanh (numerical32 x : ℝ))| ≤ |(c : ℝ)| / 4000000 := by
      rw [abs_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hErr) (abs_nonneg _)
    linarith only [hRT, (abs_le.mp hDiff).1]

theorem evalQValuesCslu_tight
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) (obs feats hNext : Array Binary32)
    (a : Fin 2)
    (hCfg : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hWB : (getB32 s.head.wBias a.val).Finite ∧ |numerical32 (getB32 s.head.wBias a.val)| ≤ 1)
    (hWLin : ∀ i, i < 64 → (getB32 s.head.wLin (a.val * 64 + i)).Finite ∧
      |numerical32 (getB32 s.head.wLin (a.val * 64 + i))| ≤ 1)
    (hObs : ∀ i, i < 64 → (getB32 obs i).Finite ∧ |numerical32 (getB32 obs i)| ≤ 1)
    (hWNl : ∀ u, u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
      |numerical32 (getB32 s.head.wNl (a.val * 64 + u))| ≤ 1)
    (hFeats : ∀ u, u < 64 → (getB32 feats u).Finite ∧ |numerical32 (getB32 feats u)| ≤ 1)
    (hWMem : ∀ i, i < 16 → (getB32 s.memHead.wMem (a.val * 16 + i)).Finite ∧
      |numerical32 (getB32 s.memHead.wMem (a.val * 16 + i))| ≤ 1)
    (hHNext : ∀ i, i < 16 → (getB32 hNext i).Finite ∧ |numerical32 (getB32 hNext i)| ≤ 1)
    (hSumSmall :
      |numerical32 (getB32 s.head.wBias a.val) +
        (∑ i ∈ Finset.range 64,
          numerical32 (getB32 s.head.wLin (a.val * 64 + i)) * numerical32 (getB32 obs i)) +
        (∑ u ∈ Finset.range 64,
          numerical32 (getB32 s.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats u)) +
        (∑ i ∈ Finset.range 16,
          numerical32 (getB32 s.memHead.wMem (a.val * 16 + i)) * numerical32 (getB32 hNext i))| ≤
        3 / 4) :
    let q := getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats
      hNext).val a.val
    let exactSum : ℚ :=
      numerical32 (getB32 s.head.wBias a.val) +
      (∑ i ∈ Finset.range 64,
        numerical32 (getB32 s.head.wLin (a.val * 64 + i)) * numerical32 (getB32 obs i)) +
      (∑ u ∈ Finset.range 64,
        numerical32 (getB32 s.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats u)) +
      (∑ i ∈ Finset.range 16,
        numerical32 (getB32 s.memHead.wMem (a.val * 16 + i)) * numerical32 (getB32 hNext i))
    q.Finite ∧ |numerical32 q - exactSum| ≤ 1 / 100000 := by
  dsimp only
  have hDotTight : ∀ (ws xs : Array Binary32) (count base : Nat) (init64 : Binary64),
      count ≤ 64 → init64.Finite → |numerical64 init64| ≤ 140 →
      (∀ i, i < count → (getB32 ws (base + i)).Finite ∧ |numerical32 (getB32 ws (base + i))| ≤ 1) →
      (∀ i, i < count → (getB32 xs i).Finite ∧ |numerical32 (getB32 xs i)| ≤ 1) →
      let out := (Acorn.Cslu.dotWideCosted ws xs count base init64).val
      out.Finite ∧ |numerical64 out - (numerical64 init64 +
        ∑ i ∈ Finset.range count, numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
          count * (1 / 100000000) := by
    intro ws xs count base init64 hCnt hIF hIB hWs hXs
    dsimp only; unfold Acorn.Cslu.dotWideCosted; rw [foldNatCosted_val]; unfold foldNat
    have hLoop : ∀ rem start (acc : Binary64), start + rem = count → acc.Finite →
        |numerical64 acc - (numerical64 init64 +
          ∑ i ∈ Finset.range start,
            numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
          start * (1 / 100000000) →
        let out := foldNatRec rem start acc fun a k =>
          (let wi := getB32 ws (base + k)
           let xi := getB32 xs k
           let next := if wi == .zero || xi == .zero then a
             else a.add ((Conversion.widen wi).mul (Conversion.widen xi))
           CostedWith.op R2A2CapSite.readoutDot next).val
        out.Finite ∧ |numerical64 out - (numerical64 init64 +
          ∑ i ∈ Finset.range count,
            numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
          count * (1 / 100000000) := by
      intro rem; induction rem with
      | zero =>
        intro start acc hS hAF hAE; have hEq : start = count := by omega
        subst hEq; exact ⟨hAF, hAE⟩
      | succ rem ih =>
        intro start acc hS hAF hAE
        unfold foldNatRec; dsimp only; rw [CostedWith.op_val]
        have hStLt : start < count := by omega
        have hSumS : ∑ i ∈ Finset.range (start + 1),
            numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i) =
            (∑ i ∈ Finset.range start,
              numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)) +
            numerical32 (getB32 ws (base + start)) * numerical32 (getB32 xs start) :=
          Finset.sum_range_succ _ _
        by_cases hZ : (getB32 ws (base + start) == .zero || getB32 xs start == .zero) = true
        · rw [ite_eq_left hZ]
          refine ih (start + 1) acc (by omega) hAF ?_
          have hP0 :
              numerical32 (getB32 ws (base + start)) * numerical32 (getB32 xs start) = 0 := by
            rcases Bool.or_eq_true_iff.mp hZ with hW0 | hX0
            · rw [beq_iff_eq.mp hW0, b32_zero_num, zero_mul]
            · rw [beq_iff_eq.mp hX0, b32_zero_num, mul_zero]
          rw [hSumS, hP0, add_zero]
          exact hAE.trans (by push_cast; linarith)
        · rw [ite_eq_right hZ]
          have hW := hWs start hStLt; have hX := hXs start hStLt
          have hAccB : |numerical64 acc| ≤ 210 := by
            have hSB : |∑ i ∈ Finset.range start,
                numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)| ≤ start := by
              calc |∑ i ∈ Finset.range start, _|
                  ≤ ∑ i ∈ Finset.range start, |numerical32 (getB32 ws (base + i)) *
                      numerical32 (getB32 xs i)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _ ∈ Finset.range start, (1 : ℚ) := Finset.sum_le_sum fun i hi => by
                    rw [abs_mul]
                    nlinarith [(hWs i (by have := Finset.mem_range.mp hi; omega)).2,
                      (hXs i (by have := Finset.mem_range.mp hi; omega)).2,
                      abs_nonneg (numerical32 (getB32 ws (base + i)))]
                _ = start := by simp
            have h1 := abs_le.mp hAE; have h2 := abs_le.mp hIB; have h3 := abs_le.mp hSB
            have hStLe : start ≤ 64 := by omega
            have hStQ : (start : ℚ) ≤ 64 := Nat.cast_le.mpr hStLe
            rw [abs_le]; constructor <;> linarith
          have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hW.1)
            (Conversion.widen_finite _ hX.1) (by
              rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1, abs_mul]
              nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))])
          have hMB : |numerical64 ((Conversion.widen (getB32 ws (base + start))).mul
              (Conversion.widen (getB32 xs start)))| ≤ 2 := by
            have h1 := abs_le.mp hM.2
            rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1] at h1
            have hP : |numerical32 (getB32 ws (base + start)) *
                numerical32 (getB32 xs start)| ≤ 1 := by
              rw [abs_mul]
              nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))]
            have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
          have hA := binary64_add_finite_error _ _ hAF hM.1 (by
            exact (abs_add_le _ _).trans (by linarith))
          refine ih (start + 1) _ (by omega) hA.1 ?_
          rw [hSumS]
          have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hM.2
          rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1] at h2
          have h3 := abs_le.mp hAE
          push_cast; rw [abs_le]; constructor <;> linarith
    exact hLoop count 0 init64 (Nat.zero_add count) hIF (by simp)
  have hSumB : ∀ (n : Nat) (f g : Nat → Binary32),
      (∀ i, i < n → |numerical32 (f i)| ≤ 1) → (∀ i, i < n → |numerical32 (g i)| ≤ 1) →
      |∑ i ∈ Finset.range n, numerical32 (f i) * numerical32 (g i)| ≤ n := fun n f g hf hg => by
    calc |∑ i ∈ Finset.range n, _|
        ≤ ∑ i ∈ Finset.range n, |numerical32 (f i) * numerical32 (g i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, (1 : ℚ) := Finset.sum_le_sum fun i hi => by
          rw [abs_mul]
          nlinarith [hf i (Finset.mem_range.mp hi), hg i (Finset.mem_range.mp hi),
            abs_nonneg (numerical32 (f i))]
      _ = n := by simp
  let evalOne := fun j =>
    let q0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 s.head.wBias j))
    let q1 := (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim
      (j * s.cfg.baseCfg.obsDim) q0).val
    let q2 := (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
      (j * s.cfg.baseCfg.bankSize) q1).val
    let q3 := (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits
      (j * s.cfg.memUnits) q2).val
    Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow q3)
  have hPush2 : getB32 (foldNatRec 2 0 (Array.mkEmpty 2) fun out j => out.push (evalOne j)) a.val =
      evalOne a.val := by
    rcases a with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  have hFoldEq : (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats
    hNext).val =
      foldNatRec 2 0 (Array.mkEmpty 2) (fun out j => out.push (evalOne j)) := by
    unfold Acorn.Cslu.evalQValuesCsluCosted
    rw [foldNatCosted_val]; unfold foldNat
    have hE : ∀ (out : Array Binary32) j,
        (CostedWith.bind
          (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim (j * s.cfg.baseCfg.obsDim)
            (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 s.head.wBias j))))
          fun q1 =>
            CostedWith.bind
              (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
                (j * s.cfg.baseCfg.bankSize) q1)
              fun q2 =>
                CostedWith.bind
                  (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits
                    (j * s.cfg.memUnits) q2)
                  fun q3 =>
                    CostedWith.op R2A2CapSite.readoutDot
                      (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                        (Conversion.narrow q3)))).val = out.push (evalOne j) := by
      intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
    change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
    unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
  rw [hFoldEq, hPush2]; dsimp only [evalOne]
  have hObsD : s.cfg.baseCfg.obsDim = 64 := by rw [hCfg]; rfl
  have hBnkS : s.cfg.baseCfg.bankSize = 64 := by rw [hCfg]; rfl
  have hMemU : s.cfg.memUnits = 16 := by rw [hCfg]; rfl
  rw [hObsD, hBnkS, hMemU]
  have hQ0F : (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 s.head.wBias a.val))).Finite := by
    rw [admitCsluOp_default, admit32_of_finite _ hWB.1]; exact Conversion.widen_finite _ hWB.1
  have hQ0V : numerical64 (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 s.head.wBias a.val))) = numerical32 (getB32 s.head.wBias a.val) := by
    rw [admitCsluOp_default, admit32_of_finite _ hWB.1, numerical_widen_exact _ hWB.1]
  have hD1 := hDotTight s.head.wLin obs 64 (a.val * 64) _ (by decide) hQ0F
    (by rw [hQ0V]; exact hWB.2.trans (by norm_num)) hWLin hObs
  set q1 := (Acorn.Cslu.dotWideCosted s.head.wLin obs 64 (a.val * 64) _).val
  have hS1B := hSumB 64 (fun i => getB32 s.head.wLin (a.val * 64 + i)) (fun i => getB32 obs i)
    (fun i hi => (hWLin i hi).2) (fun i hi => (hObs i hi).2)
  have hQ1B : |numerical64 q1| ≤ 70 := by
    have h1 := abs_le.mp hD1.2; rw [hQ0V] at h1
    have h2 := abs_le.mp hWB.2; have h3 := abs_le.mp hS1B; push_cast at h3
    rw [abs_le]; constructor <;> linarith
  have hD2 := hDotTight s.head.wNl feats 64 (a.val * 64) q1 (by decide) hD1.1
    (hQ1B.trans (by norm_num)) hWNl hFeats
  set q2 := (Acorn.Cslu.dotWideCosted s.head.wNl feats 64 (a.val * 64) q1).val
  have hS2B := hSumB 64 (fun i => getB32 s.head.wNl (a.val * 64 + i)) (fun i => getB32 feats i)
    (fun i hi => (hWNl i hi).2) (fun i hi => (hFeats i hi).2)
  have hQ2B : |numerical64 q2| ≤ 140 := by
    have h1 := abs_le.mp hD2.2; have h2 := abs_le.mp hQ1B
    have h3 := abs_le.mp hS2B; push_cast at h3
    rw [abs_le]; constructor <;> linarith
  have hD3 := hDotTight s.memHead.wMem hNext 16 (a.val * 16) q2 (by decide) hD2.1
    hQ2B hWMem hHNext
  set q3 := (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext 16 (a.val * 16) q2).val
  have hQ3Err : |numerical64 q3 - (numerical32 (getB32 s.head.wBias a.val) +
      (∑ i ∈ Finset.range 64,
        numerical32 (getB32 s.head.wLin (a.val * 64 + i)) * numerical32 (getB32 obs i)) +
      (∑ u ∈ Finset.range 64,
        numerical32 (getB32 s.head.wNl (a.val * 64 + u)) * numerical32 (getB32 feats u)) +
      (∑ i ∈ Finset.range 16,
        numerical32 (getB32 s.memHead.wMem (a.val * 16 + i)) * numerical32 (getB32 hNext i)))| ≤
      2 / 1000000 := by
    have h1 := abs_le.mp hD1.2; rw [hQ0V] at h1
    have h2 := abs_le.mp hD2.2; have h3 := abs_le.mp hD3.2
    rw [abs_le]; constructor <;> linarith
  have hQ3Small : |numerical64 q3| ≤ 1 := by
    have h1 := abs_le.mp hQ3Err; have h2 := abs_le.mp hSumSmall
    rw [abs_le]; constructor <;> linarith
  have hQ3R : |(numerical64 q3 : ℝ)| ≤ 1 := by exact_mod_cast hQ3Small
  have hNar := narrow_finite_and_error q3 hD3.1 (B := 1) (by norm_num) hQ3R
  rw [admitCsluOp_default, admit32_of_finite _ hNar.1]
  refine ⟨hNar.1, ?_⟩
  have hUlp := ulp32_le_one_p hQ3R
  have hNarQ : |numerical32 (Conversion.narrow q3) - numerical64 q3| ≤ 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h2 : ulp Float.Model.Format.binary32 (numerical64 q3 : ℝ) / 2 ≤ 1 / 1000000 := by
      norm_num at hUlp; linarith
    exact hNar.2.trans h2
  have h1 := abs_le.mp hNarQ; have h2 := abs_le.mp hQ3Err
  rw [abs_le]; constructor <;> linarith

end AcornVerif.V2.CsluPerceivingStep5
