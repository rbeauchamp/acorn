module

public import AcornVerif.V2.CsluZeroObsPart1a1
public import AcornVerif.V2.CsluPerceivingSelectPart1a

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)

theorem updateWeightSlice_zero_xs_preserves (td : Binary32) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBound : base + 64 ≤ 128) (hSz : ws.size = 128)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 256)
    (hXs : ∀ i, i < 64 → getB32 xs i = .zero ∨ getB32 xs i = ⟨0x80000000⟩)
    (hWs : ∀ i, (getB32 ws i).Finite ∧ |numerical32 (getB32 ws i)| ≤ 1)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst) :
    let res := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td Binary32.one 64 base xs ws betas hs).val
    res.1.size = 128 ∧
    (∀ i, (getB32 res.1 i).Finite ∧
      numerical32 (getB32 res.1 i) = numerical32 (getB32 ws i)) ∧
    (∀ i, (getB32 ws i = .zero ∨ numerical32 (getB32 ws i) ≠ 0) →
      getB32 res.1 i = getB32 ws i) := by
  dsimp only
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hAiTdF : (r2a2AlphaLinInitConst.mul td).Finite :=
    (binary32_rounded_mul r2a2AlphaLinInitConst td r2a2AlphaLinInit_fin hTdF (by
      rw [r2a2AlphaLinInit_num, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)]
      linarith)).1
  have hLoop : ∀ rem i (wArr hArr : Array Binary32), i + rem = 64 → wArr.size = 128 →
      (∀ j, (getB32 wArr j).Finite ∧
        numerical32 (getB32 wArr j) = numerical32 (getB32 ws j)) →
      (∀ j, (getB32 ws j = .zero ∨ numerical32 (getB32 ws j) ≠ 0) →
        getB32 wArr j = getB32 ws j) →
      let out := foldNatRec rem i (wArr, hArr) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let ai := admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps (getB32 betas idx)).mul Binary32.one)
        let step := (ai.mul td).mul xi
        let wNew := ((getB32 p.1 idx).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        let decay := clampNonnegOp defaultR2A2CapOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 p.2 idx).mul decay).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        (setB32 p.1 idx wNew, setB32 p.2 idx hNew))
      out.1.size = 128 ∧
      (∀ j, (getB32 out.1 j).Finite ∧
        numerical32 (getB32 out.1 j) = numerical32 (getB32 ws j)) ∧
      (∀ j, (getB32 ws j = .zero ∨ numerical32 (getB32 ws j) ≠ 0) →
        getB32 out.1 j = getB32 ws j) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ hS hP hE; exact ⟨hS, hP, hE⟩
    | succ rem ih =>
      intro i wArr hArr hSum hWsz hP hE
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hIdxLt : base + i < 128 := by omega
      rw [hBetas (base + i) hIdxLt, hAiEq]
      have hStepSZ : (r2a2AlphaLinInitConst.mul td).mul (getB32 xs i) = .zero ∨
          (r2a2AlphaLinInitConst.mul td).mul (getB32 xs i) = ⟨0x80000000⟩ :=
        b32_mul_signedZero_eq _ (getB32 xs i) hAiTdF (hXs i hiLt)
      have hOldP := hP (base + i)
      have hOldB : |numerical32 (getB32 wArr (base + i))| ≤ 1 := by
        rw [hOldP.2]; exact (hWs (base + i)).2
      have hAdd := b32_add_signedZero_num (getB32 wArr (base + i)) _ hOldP.1
        (hOldB.trans (by norm_num)) hStepSZ
      have hSat := saturate_weightBound_id _ hAdd.1
        (by rw [hAdd.2]; exact hOldB.trans (by norm_num))
      refine ih (i + 1) _ _ (by omega) (by rw [setB32_size_eq, hWsz]) (fun j => ?_) (fun j hj => ?_)
      · by_cases hEq : j = base + i
        · subst hEq; rw [getB32_setB32_eq wArr _ _ (by omega), hSat]
          exact ⟨hAdd.1, hAdd.2.trans hOldP.2⟩
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hP j
      · by_cases hEq : j = base + i
        · subst hEq; rw [getB32_setB32_eq wArr _ _ (by omega), hSat, hE _ hj]
          rcases hj with hZ | hNe
          · rw [hZ, b32_zero_add_signedZero _ hStepSZ]
          · exact b32_add_signedZero_exact (getB32 ws (base + i)) _ (hWs _).1 hNe
              ((hWs _).2.trans (by norm_num)) hStepSZ
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hE j hj
  unfold updateWeightSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  exact hLoop 64 0 ws hs rfl hSz (fun j => ⟨(hWs j).1, rfl⟩) (fun _ _ => rfl)

private theorem dotWide_sum_approx_wide (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (hCnt : count ≤ 64)
    (hInitF : init64.Finite) (hInitB : |numerical64 init64| ≤ 200)
    (hWsF : ∀ i, i < count → (getB32 ws (base + i)).Finite ∧
      |numerical32 (getB32 ws (base + i))| ≤ 1)
    (hXsF : ∀ i, i < count → (getB32 xs i).Finite ∧ |numerical32 (getB32 xs i)| ≤ 1) :
    let out := (Acorn.Cslu.dotWideCosted ws xs count base init64).val
    out.Finite ∧
    |numerical64 out - (numerical64 init64 +
      ∑ i ∈ Finset.range count,
        numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
      (count : ℚ) * (1 / 10000000) := by
  unfold Acorn.Cslu.dotWideCosted; rw [foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  have hLoop : ∀ rem start (acc : Binary64), start + rem = count → acc.Finite →
      |numerical64 acc - (numerical64 init64 +
        ∑ i ∈ Finset.range start,
          numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
        (start : ℚ) * (1 / 10000000) →
      let out := foldNatRec rem start acc (fun s i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        if wi == .zero || xi == .zero then s
        else s.add ((Conversion.widen wi).mul (Conversion.widen xi)))
      out.Finite ∧
      |numerical64 out - (numerical64 init64 +
        ∑ i ∈ Finset.range count,
          numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
        (count : ℚ) * (1 / 10000000) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc hSum hAF hAE
      have hEq : start = count := by omega
      subst hEq; exact ⟨hAF, hAE⟩
    | succ rem ih =>
      intro start acc hSum hAF hAE
      unfold foldNatRec; dsimp only
      have hLt : start < count := by omega
      have hNext : let nxt :=
          if getB32 ws (base + start) == .zero || getB32 xs start == .zero then acc
          else acc.add ((Conversion.widen (getB32 ws (base + start))).mul
            (Conversion.widen (getB32 xs start)))
          nxt.Finite ∧
          |numerical64 nxt - (numerical64 init64 +
            ∑ i ∈ Finset.range (start + 1),
              numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
            ((start + 1 : Nat) : ℚ) * (1 / 10000000) := by
        dsimp only
        rw [Finset.sum_range_succ]
        by_cases hC : ((getB32 ws (base + start) == .zero) || (getB32 xs start == .zero)) = true
        · rw [ite_eq_left hC]
          have hZero : numerical32 (getB32 ws (base + start)) *
              numerical32 (getB32 xs start) = 0 := by
            rcases Bool.or_eq_true_iff.mp hC with h1 | h2
            · rw [beq_iff_eq.mp h1, b32_zero_num, zero_mul]
            · rw [beq_iff_eq.mp h2, b32_zero_num, mul_zero]
          rw [hZero, add_zero]
          refine ⟨hAF, hAE.trans ?_⟩
          push_cast; linarith
        · rw [ite_eq_right hC]
          have hW := hWsF start hLt; have hX := hXsF start hLt
          have hW64F := Conversion.widen_finite _ hW.1
          have hX64F := Conversion.widen_finite _ hX.1
          have hW64V := numerical_widen_exact _ hW.1
          have hX64V := numerical_widen_exact _ hX.1
          have hProd := binary64_mul_finite_error _ _ hW64F hX64F (by
            rw [hW64V, hX64V, abs_mul]
            nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))])
          have hSumB : |∑ i ∈ Finset.range start,
              numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)| ≤ start := by
            calc |∑ i ∈ Finset.range start, _|
                ≤ ∑ i ∈ Finset.range start,
                    |numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ ∈ Finset.range start, (1 : ℚ) := Finset.sum_le_sum fun j hj => by
                  have hJ := Finset.mem_range.mp hj
                  have hw := (hWsF j (by omega)).2; have hx := (hXsF j (by omega)).2
                  rw [abs_mul]; nlinarith [abs_nonneg (numerical32 (getB32 ws (base + j)))]
              _ = start := by simp
          have hAccB : |numerical64 acc| ≤ 270 := by
            have h1 := abs_le.mp hAE; have h2 := abs_le.mp hInitB; have h3 := abs_le.mp hSumB
            have hSt : (start : ℚ) ≤ 64 := by exact_mod_cast (show start ≤ 64 by omega)
            rw [abs_le]; constructor <;> linarith
          have hProdB : |numerical64 ((Conversion.widen (getB32 ws (base + start))).mul
              (Conversion.widen (getB32 xs start)))| ≤ 2 := by
            have h1 := abs_le.mp hProd.2; rw [hW64V, hX64V] at h1
            have hP : |numerical32 (getB32 ws (base + start)) *
                numerical32 (getB32 xs start)| ≤ 1 := by
              rw [abs_mul]
              nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))]
            have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
          have hAdd := binary64_add_finite_error acc _ hAF hProd.1 (by
            have h1 := abs_le.mp hAccB; have h2 := abs_le.mp hProdB
            rw [abs_le]; constructor <;> linarith)
          refine ⟨hAdd.1, ?_⟩
          have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hProd.2; rw [hW64V, hX64V] at h2
          have h3 := abs_le.mp hAE
          push_cast; rw [abs_le]; constructor <;> linarith
      exact ih (start + 1) _ (by omega) hNext.1 hNext.2
  exact hLoop count 0 init64 (Nat.zero_add count) hInitF (by simp)

theorem evalQValuesCslu_exact_decomp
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
    (hHNext : ∀ i, i < 16 → (getB32 hNext i).Finite ∧ |numerical32 (getB32 hNext i)| ≤ 1) :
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
    q.Finite ∧ |numerical32 q - exactSum| ≤ 1 / 10000 := by
  dsimp only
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
                    CostedWith.op .readoutDot
                      (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                        (Conversion.narrow q3)))).val = out.push (evalOne j) := by
      intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
    change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
    unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
  rw [hFoldEq, hPush2]
  dsimp only [evalOne]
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
  have hD1 := dotWide_sum_approx_wide s.head.wLin obs 64 (a.val * 64) _ (by decide) hQ0F
    (by rw [hQ0V]; exact hWB.2.trans (by norm_num)) hWLin hObs
  set q1 := (Acorn.Cslu.dotWideCosted s.head.wLin obs 64 (a.val * 64) _).val
  have hS1B := hSumB 64 (fun i => getB32 s.head.wLin (a.val * 64 + i)) (fun i => getB32 obs i)
    (fun i hi => (hWLin i hi).2) (fun i hi => (hObs i hi).2)
  have hQ1B : |numerical64 q1| ≤ 70 := by
    have h1 := abs_le.mp hD1.2; rw [hQ0V] at h1
    have h2 := abs_le.mp hWB.2; have h3 := abs_le.mp hS1B; push_cast at h3
    rw [abs_le]; constructor <;> linarith
  have hD2 := dotWide_sum_approx_wide s.head.wNl feats 64 (a.val * 64) q1 (by decide) hD1.1
    (hQ1B.trans (by norm_num)) hWNl hFeats
  set q2 := (Acorn.Cslu.dotWideCosted s.head.wNl feats 64 (a.val * 64) q1).val
  have hS2B := hSumB 64 (fun i => getB32 s.head.wNl (a.val * 64 + i)) (fun i => getB32 feats i)
    (fun i hi => (hWNl i hi).2) (fun i hi => (hFeats i hi).2)
  have hQ2B : |numerical64 q2| ≤ 140 := by
    have h1 := abs_le.mp hD2.2; have h2 := abs_le.mp hQ1B
    have h3 := abs_le.mp hS2B; push_cast at h3
    rw [abs_le]; constructor <;> linarith
  have hD3 := dotWide_sum_approx_wide s.memHead.wMem hNext 16 (a.val * 16) q2 (by decide) hD2.1
    (hQ2B.trans (by norm_num)) hWMem hHNext
  set q3 := (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext 16 (a.val * 16) q2).val
  have hS3B := hSumB 16 (fun i => getB32 s.memHead.wMem (a.val * 16 + i)) (fun i => getB32 hNext i)
    (fun i hi => (hWMem i hi).2) (fun i hi => (hHNext i hi).2)
  have hQ3B : |numerical64 q3| ≤ 160 := by
    have h1 := abs_le.mp hD3.2; have h2 := abs_le.mp hQ2B
    have h3 := abs_le.mp hS3B; push_cast at h3
    rw [abs_le]; constructor <;> linarith
  have hNar := narrow_finite_and_error q3 hD3.1 (B := 160) (by norm_num) (cast_abs_le_real_s hQ3B)
  rw [admitCsluOp_default, admit32_of_finite _ hNar.1]
  refine ⟨hNar.1, ?_⟩
  have hUlp : ulp Format.binary32 (numerical64 q3 : ℝ) ≤ (2 : ℝ) ^ (-15 : Int) := by
    have h1 := cast_abs_le_real_s (hQ3B.trans (by norm_num : (160 : ℚ) ≤ 256))
    exact ulp32_le_of_abs_le_zpow (k := 8) (by norm_num) (by norm_num at h1 ⊢; exact h1)
  have hNarQ : |numerical32 (Conversion.narrow q3) - numerical64 q3| ≤ 2 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h2 : ulp Format.binary32 (numerical64 q3 : ℝ) / 2 ≤ 2 / 100000 := by
      norm_num at hUlp; linarith
    exact hNar.2.trans h2
  have h1 := abs_le.mp hNarQ
  have h2 := abs_le.mp hD1.2; rw [hQ0V] at h2
  have h3 := abs_le.mp hD2.2; have h4 := abs_le.mp hD3.2
  rw [abs_le]; constructor <;> linarith

theorem evalQValuesCslu_zero_exact
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) (obs feats hNext : Array Binary32)
    (a : Fin 2)
    (hCfg : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hWB : getB32 s.head.wBias a.val = .zero)
    (hWLin : ∀ i, i < 64 → getB32 s.head.wLin (a.val * 64 + i) = .zero)
    (hWNlP0 : ∀ u, u < 32 → getB32 s.head.wNl (a.val * 64 + u) = .zero)
    (hWNlP1 : ∀ u, 32 ≤ u → u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite)
    (hFeatsP1 : ∀ u, 32 ≤ u → u < 64 → getB32 feats u = .zero ∨ getB32 feats u = ⟨0x80000000⟩)
    (hHNext : ∀ i, i < 16 → getB32 hNext i = .zero) :
    let q := getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats
      hNext).val a.val
    q.Finite ∧ numerical32 q = 0 := by
  dsimp only
  have hDotZ : ∀ (ws xs : Array Binary32) (n base : Nat) (acc : Binary64),
      acc.Finite → numerical64 acc = 0 →
      (∀ i, i < n → getB32 ws (base + i) = .zero ∨ getB32 xs i = .zero ∨
        ((getB32 ws (base + i)).Finite ∧ getB32 xs i = ⟨0x80000000⟩)) →
      let out := (Acorn.Cslu.dotWideCosted ws xs n base acc).val
      out.Finite ∧ numerical64 out = 0 := by
    intro ws xs n base acc hAF hAZ hTerm
    unfold Acorn.Cslu.dotWideCosted; rw [foldNatCosted_val]; unfold foldNat
    simp only [CostedWith.op_val]
    have hLoop : ∀ rem i (cur : Binary64), i + rem = n → cur.Finite → numerical64 cur = 0 →
        let out := foldNatRec rem i cur (fun s j =>
          let wi := getB32 ws (base + j)
          let xi := getB32 xs j
          if wi == .zero || xi == .zero then s
          else s.add ((Conversion.widen wi).mul (Conversion.widen xi)))
        out.Finite ∧ numerical64 out = 0 := by
      intro rem; induction rem with
      | zero => intro _ cur _ hF hZ; exact ⟨hF, hZ⟩
      | succ rem ih =>
        intro i cur hSum hF hZ
        unfold foldNatRec; dsimp only
        rcases hTerm i (by omega) with hWZ | hX0 | ⟨hWF, hXNeg⟩
        · rw [hWZ]; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          exact ih (i + 1) cur (by omega) hF hZ
        · rw [hX0]; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
          exact ih (i + 1) cur (by omega) hF hZ
        · by_cases hC : ((getB32 ws (base + i) == .zero) || (getB32 xs i == .zero)) = true
          · rw [ite_eq_left hC]; exact ih (i + 1) cur (by omega) hF hZ
          · rw [ite_eq_right hC, hXNeg]
            have hM := mul64_zero_right (Conversion.widen_finite _ hWF)
              ⟨Conversion.widen_finite ⟨0x80000000⟩ (by decide),
                (numerical_widen_exact ⟨0x80000000⟩ (by decide)).trans (by decide)⟩
            have hA := binary64_add_finite_error cur _ hF hM.1 (by
              rw [hZ, hM.2, add_zero, abs_zero]; norm_num)
            have hR := binary64_add_roundNearestEven cur _ hF hM.1 hA.1
            rw [hZ, hM.2, Rat.cast_zero, add_zero, roundNearestEven_zero] at hR
            exact ih (i + 1) _ (by omega) hA.1 (by simpa using hR)
    exact hLoop n 0 acc (Nat.zero_add n) hAF hAZ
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
    unfold Acorn.Cslu.evalQValuesCsluCosted; rw [foldNatCosted_val]; unfold foldNat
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
                    CostedWith.op .readoutDot
                      (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                        (Conversion.narrow q3)))).val = out.push (evalOne j) := by
      intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
    change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
    unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
  rw [hFoldEq, hPush2]; dsimp only [evalOne]
  have hObsD : s.cfg.baseCfg.obsDim = 64 := by rw [hCfg]; rfl
  have hBnkS : s.cfg.baseCfg.bankSize = 64 := by rw [hCfg]; rfl
  have hMemU : s.cfg.memUnits = 16 := by rw [hCfg]; rfl
  rw [hObsD, hBnkS, hMemU, hWB]
  have hQ0 : (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      Binary32.zero)).Finite ∧
      numerical64 (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        Binary32.zero)) = 0 := by
    rw [admitCsluOp_default, admit32_of_finite Binary32.zero b32_zero_fin]
    exact ⟨Conversion.widen_finite _ b32_zero_fin,
      (numerical_widen_exact _ b32_zero_fin).trans b32_zero_num⟩
  have hD1 := hDotZ s.head.wLin obs 64 (a.val * 64) _ hQ0.1 hQ0.2 (fun i hi => Or.inl (hWLin i hi))
  have hD2 := hDotZ s.head.wNl feats 64 (a.val * 64) _ hD1.1 hD1.2 (fun u hu => by
    by_cases h32 : u < 32
    · exact Or.inl (hWNlP0 u h32)
    · rcases hFeatsP1 u (by omega) hu with hX0 | hXN
      · exact Or.inr (Or.inl hX0)
      · exact Or.inr (Or.inr ⟨hWNlP1 u (by omega) hu, hXN⟩))
  have hD3 := hDotZ s.memHead.wMem hNext 16 (a.val * 16) _ hD2.1 hD2.2
    (fun i hi => Or.inr (Or.inl (hHNext i hi)))
  have hZ3 := narrow_of_isZero64 hD3
  exact ⟨hZ3.1, hZ3.2⟩


end AcornVerif.V2.CsluPerceiving
