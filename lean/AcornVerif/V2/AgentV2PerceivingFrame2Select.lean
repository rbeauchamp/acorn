module

public import AcornVerif.V2.AgentV2PerceivingFrame2Rep

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Select

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2PerceivingFrame2Rep

theorem updateBlockBetas_zero_hs_unit_xs (block : Block)
    (base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBlock : block = .linear ∨ block = .nonlinear)
    (hBound : base + 64 ≤ 128) (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 1)
    (hXs : ∀ i, i < 64 → (getB32 xs i).Finite ∧ |numerical32 (getB32 xs i)| ≤ 1)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst)
    (hHs : ∀ i, i < 64 → getB32 hs (base + i) = .zero)
    (hVs : ∀ i, getB32 vs i = .zero) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let res := (updateBlockBetasCosted defaultR2A2CapOps cfg block 64 base td xs betas hs vs).val
    (∀ i, i < 128 → getB32 res.1 i = r2a2BetaLinInitConst) ∧
    (∀ i, i < 128 → getB32 res.2.1 i = r2a2BetaLinInitConst) ∧
    res.2.2.1 = Binary32.one ∧
    (∀ i, getB32 res.2.2.2 i = .zero) := by
  dsimp only
  let cfg := Config.forWire perceivingProbeWireInterface
  have hBetaMax : cfg.betaMaxOf block = r2a2BetaLinMaxConst := by
    rcases hBlock with rfl | rfl
    · exact cfgForWire_betaMaxLin perceivingProbeWireInterface
    · exact cfgForWire_betaMaxNl perceivingProbeWireInterface
  have hEtaEq : cfg.etaOf block = defaultEtaLin := by
    rcases hBlock with rfl | rfl <;> rfl
  have hDbZero : ∀ xi, xi.Finite → |numerical32 xi| ≤ 1 →
      computeDb defaultR2A2CapOps cfg td xi .zero .zero = (.zero, .zero) := by
    intro xi hXF hXB
    unfold computeDb
    by_cases hZ : (abs32 xi == .zero) = true
    · rw [ite_eq_left hZ]
    · rw [ite_eq_right hZ]
      have hMul1 := (b32_mul_rel td xi hTdF hXF (by
        rw [abs_mul]; nlinarith [abs_nonneg (numerical32 td), abs_nonneg (numerical32 xi)])).1
      have hG := b32_mul_signedZero_eq (td.mul xi) .zero hMul1 (Or.inl rfl)
      have hAdG : admitOp defaultR2A2CapOps ((td.mul xi).mul .zero) = .zero ∨
          admitOp defaultR2A2CapOps ((td.mul xi).mul .zero) = ⟨0x80000000⟩ := by
        rcases hG with h | h <;> rw [h]
        · left; unfold admitOp defaultR2A2CapOps; decide
        · right; unfold admitOp defaultR2A2CapOps; decide
      have hAbsG : abs32 (admitOp defaultR2A2CapOps ((td.mul xi).mul .zero)) = .zero := by
        rcases hAdG with h | h <;> rw [h] <;> decide
      have hV0 : maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV .zero .zero =
          .zero := by
        dsimp only [cfg]; rw [cfgForWire_lambdaV, cfgForWire_oneMinusLambdaV]
        unfold maxEmaUpdate admitOp defaultR2A2CapOps; decide
      have hN0 : maxEmaNorm defaultR2A2CapOps cfg.normMin
          (admitOp defaultR2A2CapOps ((td.mul xi).mul .zero)) .zero = .zero := by
        dsimp only [cfg]; rw [cfgForWire_normMin]
        unfold maxEmaNorm
        have hLt : Binary32.zero.less defaultNormMin = true := by decide
        rw [ite_eq_left hLt]
      have hLin0 : admitOp defaultR2A2CapOps (cfg.metaStep.mul .zero) = .zero := by
        dsimp only [cfg]; rw [cfgForWire_metaStep]; unfold admitOp defaultR2A2CapOps; decide
      have hDb0 : admitOp defaultR2A2CapOps
          (Binary32.zero.sub (admitOp defaultR2A2CapOps
            (cfg.itoKappa.mul (Binary32.zero.mul Binary32.zero)))) = .zero := by
        dsimp only [cfg]; rw [cfgForWire_itoKappa]; unfold admitOp defaultR2A2CapOps; decide
      dsimp (config := { zetaHave := true }) only
      rw [hAbsG, hV0, hN0, hLin0, hDb0]
  have hUpdBeta : updateBetaOp defaultR2A2CapOps cfg block r2a2BetaLinInitConst .zero =
      r2a2BetaLinInitConst := by
    unfold updateBetaOp defaultR2A2CapOps updateBeta32
    dsimp only
    rw [cfgForWire_betaMin, hBetaMax]; decide
  have hStepSz : stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst :=
    r2a2_stepSize_linInit
  have hSetConst : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, i < 128 → getB32 arr i = r2a2BetaLinInitConst) →
      ∀ i, i < 128 → getB32 (setB32 arr idx r2a2BetaLinInitConst) i = r2a2BetaLinInitConst := by
    intro arr idx hA i hi
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i _ hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i hi
    · rw [getB32_setB32_ne arr idx i _ hEq]; exact hA i hi
  have hSetZero : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, getB32 arr i = .zero) → ∀ i, getB32 (setB32 arr idx .zero) i = .zero := by
    intro arr idx hA i
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i .zero hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i
    · rw [getB32_setB32_ne arr idx i .zero hEq]; exact hA i
  have hLoop : ∀ (rem i : Nat) (bArr vArr : Array Binary32) (eff : Binary32),
      i + rem = 64 →
      (∀ j, j < 128 → getB32 bArr j = r2a2BetaLinInitConst) →
      (∀ j, getB32 vArr j = .zero) →
      eff.Finite → 0 ≤ numerical32 eff → numerical32 eff ≤ (i : ℚ) * (1 / 500) →
      let out := foldNatRec rem i (bArr, eff, vArr) (fun (bArr, acc, vArr) k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term), setB32 vArr idx vNew))
      (∀ j, j < 128 → getB32 out.1 j = r2a2BetaLinInitConst) ∧
      out.2.1.Finite ∧ numerical32 out.2.1 ≤ 64 * (1 / 500) ∧
      (∀ j, getB32 out.2.2 j = .zero) := by
    intro rem
    induction rem with
    | zero =>
      intro i bArr vArr eff hSum hB hV hEF _ hEHi
      have hi64 : i = 64 := by omega
      subst hi64; unfold foldNatRec; exact ⟨hB, hEF, by simpa using hEHi, hV⟩
    | succ rem ih =>
      intro i bArr vArr eff hSum hB hV hEF hELo hEHi
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hIdxLt : base + i < 128 := by omega
      have hX := hXs i hiLt
      rw [hHs i hiLt, hV (base + i), hDbZero _ hX.1 hX.2, hB (base + i) hIdxLt,
        hUpdBeta, hStepSz]
      have hSqAbs : |numerical32 (getB32 xs i) * numerical32 (getB32 xs i)| ≤ 1 := by
        rw [abs_mul]; nlinarith [hX.2, abs_nonneg (numerical32 (getB32 xs i))]
      have hSq := b32_mul_rel _ _ hX.1 hX.1 (hSqAbs.trans (by norm_num))
      have hSqLo : -(1 / 4000000 : ℚ) ≤ numerical32 ((getB32 xs i).mul (getB32 xs i)) := by
        have h1 := neg_le_abs (numerical32 ((getB32 xs i).mul (getB32 xs i)) -
          numerical32 (getB32 xs i) * numerical32 (getB32 xs i))
        nlinarith [sq_nonneg (numerical32 (getB32 xs i)), hSq.2]
      have hSqHi : numerical32 ((getB32 xs i).mul (getB32 xs i)) ≤ 1 + 1 / 4000000 := by
        have h1 := le_abs_self (numerical32 ((getB32 xs i).mul (getB32 xs i)) -
          numerical32 (getB32 xs i) * numerical32 (getB32 xs i))
        have h2 : numerical32 (getB32 xs i) * numerical32 (getB32 xs i) ≤ 1 := by
          nlinarith [abs_le.mp hX.2]
        linarith [hSq.2]
      have hSqPos : 0 ≤ numerical32 ((getB32 xs i).mul (getB32 xs i)) := by
        have hR := binary32_mul_roundNearestEven (getB32 xs i) (getB32 xs i) hX.1 hX.1 hSq.1
        have hM : (0 : ℝ) ≤ roundNearestEven Format.binary32
            ((numerical32 (getB32 xs i) : ℝ) * (numerical32 (getB32 xs i) : ℝ)) := by
          rw [← roundNearestEven_zero (spec := Format.binary32)]
          exact roundNearestEven_mono Format.binary32 (mul_self_nonneg _)
        rw [← hR] at hM; exact_mod_cast hM
      have hTermAbs : |numerical32 r2a2AlphaLinInitConst *
          numerical32 ((getB32 xs i).mul (getB32 xs i))| ≤ 1 / 500 := by
        rw [r2a2AlphaLinInit_num, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512),
          abs_of_nonneg hSqPos]
        linarith
      have hTerm := b32_mul_rel _ _ r2a2AlphaLinInit_fin hSq.1 (hTermAbs.trans (by norm_num))
      have hTermPos :
          0 ≤ numerical32 (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i))) := by
        have hR := binary32_mul_roundNearestEven r2a2AlphaLinInitConst _
          r2a2AlphaLinInit_fin hSq.1 hTerm.1
        have hM : (0 : ℝ) ≤ roundNearestEven Format.binary32
            ((numerical32 r2a2AlphaLinInitConst : ℝ) *
              (numerical32 ((getB32 xs i).mul (getB32 xs i)) : ℝ)) := by
          rw [← roundNearestEven_zero (spec := Format.binary32)]
          refine roundNearestEven_mono Format.binary32 (mul_nonneg ?_ ?_)
          · rw [r2a2AlphaLinInit_num]; norm_num
          · exact_mod_cast hSqPos
        rw [← hR] at hM; exact_mod_cast hM
      have hTermHi : numerical32 (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i))) ≤
          1 / 512 + 1 / 2000000 := by
        have h1 := le_abs_self
          (numerical32 (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i))) -
            numerical32 r2a2AlphaLinInitConst * numerical32 ((getB32 xs i).mul (getB32 xs i)))
        rw [r2a2AlphaLinInit_num] at h1 hTerm; linarith [hTerm.2, hSqHi]
      have hAdTerm : admitOp defaultR2A2CapOps
          (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i))) =
          r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i)) := admitOp_eq_self _ hTerm.1
      have hAddAbs : |numerical32 eff + numerical32 (r2a2AlphaLinInitConst.mul
          ((getB32 xs i).mul (getB32 xs i)))| ≤ 2 := by
        have hiQ : (i : ℚ) ≤ 64 := by
          have : i ≤ 64 := by omega
          exact_mod_cast this
        rw [abs_of_nonneg (add_nonneg hELo hTermPos)]; linarith
      have hAdd := b32_add_rel eff _ hEF hTerm.1 hAddAbs
      have hAdAdd : admitOp defaultR2A2CapOps
          (eff.add (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i)))) =
          eff.add (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i))) :=
        admitOp_eq_self _ hAdd.1
      have hAddPos : 0 ≤ numerical32 (eff.add (r2a2AlphaLinInitConst.mul
          ((getB32 xs i).mul (getB32 xs i)))) := by
        have hR := binary32_add_roundNearestEven eff _ hEF hTerm.1 hAdd.1
        have hM : (0 : ℝ) ≤ roundNearestEven Format.binary32
            ((numerical32 eff : ℝ) +
              (numerical32
                (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i))) : ℝ)) := by
          rw [← roundNearestEven_zero (spec := Format.binary32)]
          exact roundNearestEven_mono Format.binary32 (add_nonneg (by exact_mod_cast hELo)
            (by exact_mod_cast hTermPos))
        rw [← hR] at hM; exact_mod_cast hM
      have hAddHi : numerical32 (eff.add (r2a2AlphaLinInitConst.mul
          ((getB32 xs i).mul (getB32 xs i)))) ≤ ((i + 1 : Nat) : ℚ) * (1 / 500) := by
        have h1 := le_abs_self
          (numerical32 (eff.add (r2a2AlphaLinInitConst.mul ((getB32 xs i).mul (getB32 xs i)))) -
            (numerical32 eff + numerical32 (r2a2AlphaLinInitConst.mul
              ((getB32 xs i).mul (getB32 xs i)))))
        push_cast; linarith [hAdd.2]
      rw [hAdTerm, hAdAdd]
      exact ih (i + 1) _ _ _ (by omega) (hSetConst bArr _ hB) (hSetZero vArr _ hV)
        hAdd.1 hAddPos hAddHi
  unfold updateBlockBetasCosted
  dsimp (config := { zetaHave := true }) only
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  have hStepFn :
      (fun (p : Array Binary32 × Binary32 × Array Binary32) (i : Nat) =>
        (match p with
         | (bArr, acc, vArr) =>
           let idx := base + i
           let xi := getB32 xs i
           match computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx) with
           | (vNew, dB) =>
             let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
             let term := admitOp defaultR2A2CapOps
               ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
             CostedWith.op R2A2CapSite.metaBeta
               (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term),
                 setB32 vArr idx vNew)).val) =
      (fun (bArr, acc, vArr) k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term),
          setB32 vArr idx vNew)) := by
    funext ⟨bArr, acc, vArr⟩ i
    dsimp only
    cases computeDb defaultR2A2CapOps cfg td (getB32 xs i) (getB32 hs (base + i))
      (getB32 vArr (base + i))
    exact CostedWith.op_val _ _
  rw [hStepFn]
  have hL := hLoop 64 0 betas vs .zero rfl hBetas hVs b32_zero_fin
    (by rw [b32_zero_num]) (by rw [b32_zero_num]; norm_num)
  set fRes := foldNatRec 64 0 (betas, Binary32.zero, vs)
      (fun (bArr, acc, vArr) k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term),
          setB32 vArr idx vNew))
  rcases hFRes : fRes with ⟨b1, eff, vs1⟩
  rw [hFRes] at hL
  dsimp only
  have hNotLt : (cfg.etaOf block).less eff = false := by
    rw [hEtaEq, numerical32_less defaultEtaLin _ defaultEtaLin_fin hL.2.1, defaultEtaLin_num]
    exact decide_eq_false (not_lt.mpr (hL.2.2.1.trans (by norm_num)))
  rw [CostedWith.ite_val, ite_eq_right (by rw [hNotLt]; exact Bool.false_ne_true),
    CostedWith.op_val]
  exact ⟨hL.1, hL.1, rfl, hL.2.2.2⟩

theorem updateWeightSlice_perc_lin (rPos signPos : Bool) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBase : base = 0 ∨ base = 64)
    (hSz : ws.size = 128)
    (hXs : ∀ i, getB32 xs i =
      if 32 ≤ i ∧ i < 36 then (if signPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hWs : ∀ i, i < 64 → getB32 ws (base + i) = .zero)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst) :
    let td := if rPos then Binary32.one else perceivingNegOne32
    let res := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td Binary32.one 64 base xs ws betas hs).val
    res.1.size = 128 ∧
    (∀ i, i < 64 → getB32 res.1 (base + i) =
      if 32 ≤ i ∧ i < 36 then (if rPos == signPos then wStepP else wStepM)
      else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM)
      else .zero) ∧
    (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 res.1 j = getB32 ws j) := by
  dsimp only
  let td := if rPos then Binary32.one else perceivingNegOne32
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hStepZero : (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul .zero)).saturate
      defaultWeightBound.negate defaultWeightBound = .zero := by
    cases rPos <;> dsimp only [td] <;> decide
  have hStepVal : ∀ i, i < 64 →
      (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs i))).saturate
        defaultWeightBound.negate defaultWeightBound =
      (if 32 ≤ i ∧ i < 36 then (if rPos == signPos then wStepP else wStepM)
       else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM)
       else .zero) := by
    intro i _
    rw [hXs i]
    by_cases h1 : 32 ≤ i ∧ i < 36
    · rw [ite_eq_left h1, ite_eq_left h1]
      cases rPos <;> cases signPos <;> dsimp only [td]
      · exact wStep_neg_neg_eq
      · exact wStep_neg_pos_eq
      · exact wStep_pos_neg_eq
      · exact wStep_pos_eq
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : 48 ≤ i ∧ i < 52
      · rw [ite_eq_left h2, ite_eq_left h2]
        cases rPos <;> dsimp only [td]
        · exact wStep_neg_pos_eq
        · exact wStep_pos_eq
      · rw [ite_eq_right h2, ite_eq_right h2]; exact hStepZero
  have hLoop : ∀ rem i (wArr hArr : Array Binary32), i + rem = 64 → wArr.size = 128 →
      (∀ k, i ≤ k → k < 64 → getB32 wArr (base + k) = .zero) →
      (∀ k, k < i → getB32 wArr (base + k) =
        if 32 ≤ k ∧ k < 36 then (if rPos == signPos then wStepP else wStepM)
        else if 48 ≤ k ∧ k < 52 then (if rPos then wStepP else wStepM) else .zero) →
      (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 wArr j = getB32 ws j) →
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
      (∀ k, k < 64 → getB32 out.1 (base + k) =
        if 32 ≤ k ∧ k < 36 then (if rPos == signPos then wStepP else wStepM)
        else if 48 ≤ k ∧ k < 52 then (if rPos then wStepP else wStepM) else .zero) ∧
      (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 out.1 j = getB32 ws j) := by
    intro rem
    induction rem with
    | zero =>
      intro i wArr hArr hSum hWsz _ hDone hOut
      have hi64 : i = 64 := by omega
      subst hi64; exact ⟨hWsz, hDone, hOut⟩
    | succ rem ih =>
      intro i wArr hArr hSum hWsz hRem hDone hOut
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hIdxLt : base + i < 128 := by rcases hBase with rfl | rfl <;> omega
      rw [hBetas (base + i) hIdxLt, hAiEq, hRem i le_rfl hiLt, hStepVal i hiLt]
      refine ih (i + 1) _ _ (by omega) (by rw [setB32_size_eq, hWsz])
        (fun k hk1 hk2 => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem k (by omega) hk2)
        (fun k hk => by
          by_cases hEq : k = i
          · subst hEq; exact getB32_setB32_eq wArr (base + k) _ (by omega)
          · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hDone k (by omega))
        (fun j hj => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hOut j hj)
  unfold updateWeightSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  exact hLoop 64 0 ws hs rfl hSz (fun k _ hk => hWs k hk)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ => rfl)

theorem updateWeightSlice_perc_nl (rPos : Bool) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBase : base = 0 ∨ base = 64) (hSz : ws.size = 128)
    (hXs : ∀ u, u < 64 → (getB32 xs u).Finite ∧ |numerical32 (getB32 xs u)| ≤ percB0 u)
    (hWs : ∀ u, u < 64 → getB32 ws (base + u) = .zero)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst) :
    let td := if rPos then Binary32.one else perceivingNegOne32
    let res := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td Binary32.one 64 base xs ws betas hs).val
    res.1.size = 128 ∧
    (∀ u, u < 64 → (getB32 res.1 (base + u)).Finite ∧
      |numerical32 (getB32 res.1 (base + u))| ≤ percB0 u / 500) ∧
    (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 res.1 j = getB32 ws j) := by
  dsimp only
  let td := if rPos then Binary32.one else perceivingNegOne32
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hATd : (r2a2AlphaLinInitConst.mul td).Finite ∧
      |numerical32 (r2a2AlphaLinInitConst.mul td)| = 1 / 512 := by
    cases rPos <;> dsimp only [td]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : r2a2AlphaLinInitConst.mul perceivingNegOne32 = ⟨0xbb000000⟩ := by decide
      rw [hEq]
      refine ⟨by decide, ?_⟩
      have hN : numerical32 (⟨0xbb000000⟩ : Binary32) = -(1 / 512) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-32 : Int) = -(1 / 512); norm_num
      rw [hN]; norm_num
    · simp only [↓reduceIte]
      have hEq : r2a2AlphaLinInitConst.mul Binary32.one = r2a2AlphaLinInitConst := by decide
      rw [hEq]
      exact ⟨r2a2AlphaLinInit_fin, by rw [r2a2AlphaLinInit_num]; norm_num⟩
  have hStepBound : ∀ u, u < 64 →
      let wNew := (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))).saturate
        defaultWeightBound.negate defaultWeightBound
      wNew.Finite ∧ |numerical32 wNew| ≤ percB0 u / 500 := by
    intro u hu
    dsimp only
    have hX := hXs u hu
    have hB01 := percB0_le_one hu
    have hProdAbs : |numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 (getB32 xs u)| ≤
        percB0 u / 512 := by
      rw [abs_mul, hATd.2]; linarith [hX.2]
    have hMul := b32_mul_rel _ _ hATd.1 hX.1 (hProdAbs.trans (by linarith))
    have hAdd := b32_add_rel .zero _ b32_zero_fin hMul.1 (by
      rw [b32_zero_num, zero_add]
      have h1 := abs_sub_abs_le_abs_sub
        (numerical32 ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))
        (numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 (getB32 xs u))
      linarith [hMul.2])
    have hAddB : |numerical32 (Binary32.zero.add
        ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))| ≤ percB0 u / 500 := by
      by_cases hB0Z : percB0 u = 0
      · have hXN0 : numerical32 (getB32 xs u) = 0 := abs_nonpos_iff.mp (hB0Z ▸ hX.2)
        have hMulR := binary32_mul_roundNearestEven _ _ hATd.1 hX.1 hMul.1
        rw [hXN0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hMulR
        have hMN0 : numerical32 ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)) = 0 := by
          simpa using hMulR
        have hAddR := binary32_add_roundNearestEven .zero _ b32_zero_fin hMul.1 hAdd.1
        rw [b32_zero_num, hMN0, Rat.cast_zero, add_zero, roundNearestEven_zero] at hAddR
        have hAN0 : numerical32 (Binary32.zero.add
            ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))) = 0 := by simpa using hAddR
        rw [hAN0, abs_zero, hB0Z]; norm_num
      · have hGe := percB0_pos_ge hB0Z
        have h1 := abs_sub_abs_le_abs_sub
          (numerical32 (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))))
          (numerical32 Binary32.zero +
            numerical32 ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))
        have h2 := abs_sub_abs_le_abs_sub
          (numerical32 ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))
          (numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 (getB32 xs u))
        rw [b32_zero_num, zero_add] at h1 hAdd
        linarith [hAdd.2, hMul.2]
    have hSat := saturate_weightBound_id _ hAdd.1 (hAddB.trans (by linarith))
    rw [hSat]; exact ⟨hAdd.1, hAddB⟩
  have hLoop : ∀ rem i (wArr hArr : Array Binary32), i + rem = 64 → wArr.size = 128 →
      (∀ k, i ≤ k → k < 64 → getB32 wArr (base + k) = .zero) →
      (∀ k, k < i → (getB32 wArr (base + k)).Finite ∧
        |numerical32 (getB32 wArr (base + k))| ≤ percB0 k / 500) →
      (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 wArr j = getB32 ws j) →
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
      (∀ k, k < 64 → (getB32 out.1 (base + k)).Finite ∧
        |numerical32 (getB32 out.1 (base + k))| ≤ percB0 k / 500) ∧
      (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 out.1 j = getB32 ws j) := by
    intro rem
    induction rem with
    | zero =>
      intro i wArr hArr hSum hWsz _ hDone hOut
      have hi64 : i = 64 := by omega
      subst hi64; exact ⟨hWsz, hDone, hOut⟩
    | succ rem ih =>
      intro i wArr hArr hSum hWsz hRem hDone hOut
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hIdxLt : base + i < 128 := by rcases hBase with rfl | rfl <;> omega
      rw [hBetas (base + i) hIdxLt, hAiEq, hRem i le_rfl hiLt]
      refine ih (i + 1) _ _ (by omega) (by rw [setB32_size_eq, hWsz])
        (fun k hk1 hk2 => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem k (by omega) hk2)
        (fun k hk => by
          by_cases hEq : k = i
          · subst hEq
            rw [getB32_setB32_eq wArr (base + k) _ (by omega)]
            exact hStepBound k (by omega)
          · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hDone k (by omega))
        (fun j hj => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hOut j hj)
  unfold updateWeightSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  exact hLoop 64 0 ws hs rfl hSz (fun k _ hk => hWs k hk)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ => rfl)

theorem updateWeightSlice_zero_xs_preserves (td : Binary32) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBound : base + 64 ≤ 128) (hSz : ws.size = 128)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 256)
    (hXs : ∀ i, getB32 xs i = .zero)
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
  have hStepSZ : (r2a2AlphaLinInitConst.mul td).mul .zero = .zero ∨
      (r2a2AlphaLinInitConst.mul td).mul .zero = ⟨0x80000000⟩ :=
    b32_mul_signedZero_eq _ .zero hAiTdF (Or.inl rfl)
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
      have hIdxLt : base + i < 128 := by omega
      rw [hXs i, hBetas (base + i) hIdxLt, hAiEq]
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

theorem updateSparseBank_zero_action_wNl
    (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord perceivingProbeWireInterface.iface.maxActions.word.toNat) (td : Binary32)
    (hTdF : td.Finite) (hObsF : ∀ i, (getB32 pr.obs i).Finite)
    (hWNlAct : ∀ u, u < 64 → getB32 oldWNl (pr.action.val * 64 + u) = .zero)
    (hValB : ∀ u, getB32 sp.valB u = .zero) (hGateB : ∀ u, getB32 sp.gateB u = .zero)
    (hVSp : ∀ u, getB32 sp.vSp u = .zero)
    (hValW : ∀ k, (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hSizes : sp.valB.size = 64 ∧ sp.gateB.size = 64) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let sp' := (@updateSparseBankWeightsCosted perceivingProbeWireInterface
      defaultR2A2CapOps cfg sp oldWNl pr td).val
    sp'.valB.size = 64 ∧ sp'.gateB.size = 64 ∧
    (∀ u, getB32 sp'.valB u = .zero) ∧ (∀ u, getB32 sp'.gateB u = .zero) ∧
    (∀ u, getB32 sp'.vSp u = .zero) ∧
    (∀ k, (getB32 sp'.valW k).Finite ∧ |numerical32 (getB32 sp'.valW k)| ≤ 1 / 4) ∧
    (∀ k, (getB32 sp'.gateW k).Finite ∧ |numerical32 (getB32 sp'.gateW k)| ≤ 1 / 4) := by
  dsimp only
  let cfg := Config.forWire perceivingProbeWireInterface
  have hHalfPres : ∀ (u kOff rem k : Nat) (row : List Nat) (arr : Array Binary32),
      (∀ j, (getB32 arr j).Finite ∧ |numerical32 (getB32 arr j)| ≤ 1 / 4) →
      let res := (foldFanInHalfRecCosted 64 u kOff rem k row arr (fun a j idx =>
        CostedWith.op .sparseBackprop (setB32 a (u * 8 + j)
          (((getB32 a (u * 8 + j)).add (Binary32.zero.mul (getB32 pr.obs idx))).saturate
            defaultWeightBound.negate defaultWeightBound)))).val.1
      ∀ j, (getB32 res j).Finite ∧ |numerical32 (getB32 res j)| ≤ 1 / 4 := by
    intro u kOff rem
    induction rem with
    | zero => intro _ _ arr hA; unfold foldFanInHalfRecCosted; rw [CostedWith.op_val]; exact hA
    | succ rem ih =>
      intro k row arr hA
      unfold foldFanInHalfRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      cases row with
      | nil =>
        dsimp only
        set idx := (u * 17 + (kOff + k) * 5) % max 1 64
        have hOld := hA (u * 8 + k)
        have hSZ := b32_signedZero_mul .zero (getB32 pr.obs idx) (Or.inl rfl) (hObsF idx)
        have hAdd := b32_add_signedZero_num (getB32 arr (u * 8 + k)) _ hOld.1
          (hOld.2.trans (by norm_num)) hSZ
        have hSat := saturate_weightBound_id _ hAdd.1
          (by rw [hAdd.2]; exact hOld.2.trans (by norm_num))
        refine ih (k + 1) [] _ (fun j => ?_)
        by_cases hEq : j = u * 8 + k
        · subst hEq
          by_cases hLt : u * 8 + k < arr.size
          · rw [getB32_setB32_eq arr _ _ hLt, hSat, hAdd.2]; exact ⟨hAdd.1, hOld.2⟩
          · unfold setB32; rw [dite_eq_right hLt]; exact hA _
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hA j
      | cons idx rest =>
        dsimp only
        have hOld := hA (u * 8 + k)
        have hSZ := b32_signedZero_mul .zero (getB32 pr.obs idx) (Or.inl rfl) (hObsF idx)
        have hAdd := b32_add_signedZero_num (getB32 arr (u * 8 + k)) _ hOld.1
          (hOld.2.trans (by norm_num)) hSZ
        have hSat := saturate_weightBound_id _ hAdd.1
          (by rw [hAdd.2]; exact hOld.2.trans (by norm_num))
        refine ih (k + 1) rest _ (fun j => ?_)
        by_cases hEq : j = u * 8 + k
        · subst hEq
          by_cases hLt : u * 8 + k < arr.size
          · rw [getB32_setB32_eq arr _ _ hLt, hSat, hAdd.2]; exact ⟨hAdd.1, hOld.2⟩
          · unfold setB32; rw [dite_eq_right hLt]; exact hA _
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hA j
  have hZeroSat : (Binary32.zero.add Binary32.zero).saturate
      defaultWeightBound.negate defaultWeightBound = .zero := by decide
  have hSetZero : ∀ (arr : Array Binary32) (u : Nat), (∀ i, getB32 arr i = .zero) →
      ∀ i, getB32 (setB32 arr u .zero) i = .zero := by
    intro arr u hZ i
    by_cases hEq : i = u
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i .zero hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hZ i
    · rw [getB32_setB32_ne arr u i .zero hEq]; exact hZ i
  let spLr := admitOp defaultR2A2CapOps (defaultEtaSparse.div (Binary32.ofUInt64 16))
  have hRows : ∀ rem u rows (cur : SparseParams), u + rem = 64 →
      cur.valB.size = 64 → cur.gateB.size = 64 →
      (∀ i, getB32 cur.valB i = .zero) → (∀ i, getB32 cur.gateB i = .zero) →
      (∀ i, getB32 cur.vSp i = .zero) →
      (∀ k, (getB32 cur.valW k).Finite ∧ |numerical32 (getB32 cur.valW k)| ≤ 1 / 4) →
      (∀ k, (getB32 cur.gateW k).Finite ∧ |numerical32 (getB32 cur.gateW k)| ≤ 1 / 4) →
      let out := (foldRowsRecCosted rem u rows cur fun c k row =>
        let wOut := getB32 oldWNl (pr.action.val * 64 + k)
        let (stepP, stepQ, vSp') :=
          sparseUnitSteps defaultR2A2CapOps cfg td wOut (getB32 pr.pPre k) (getB32 pr.qPre k)
            spLr (getB32 c.vSp k) k
        let base := k * 8
        let stepHalf (step : Binary32) := fun acc j idx =>
          CostedWith.op .sparseBackprop (setB32 acc (base + j)
            (((getB32 acc (base + j)).add (step.mul (getB32 pr.obs idx))).saturate
              defaultWeightBound.negate defaultWeightBound))
        CostedWith.bind (foldFanInHalfRecCosted 64 k 0 8 0 row c.valW (stepHalf stepP))
          fun (vw1, qRow) =>
            CostedWith.bind (foldFanInHalfRecCosted 64 k 8 8 0 qRow c.gateW (stepHalf stepQ))
              fun (gw1, _) =>
                let vbNew := ((getB32 c.valB k).add stepP).saturate
                  defaultWeightBound.negate defaultWeightBound
                let gbNew := ((getB32 c.gateB k).add stepQ).saturate
                  defaultWeightBound.negate defaultWeightBound
                CostedWith.op .sparseBackprop
                  { valW := vw1, valB := setB32 c.valB k vbNew,
                    gateW := gw1, gateB := setB32 c.gateB k gbNew,
                    vSp := setB32 c.vSp k vSp' }).val
      out.valB.size = 64 ∧ out.gateB.size = 64 ∧
      (∀ i, getB32 out.valB i = .zero) ∧ (∀ i, getB32 out.gateB i = .zero) ∧
      (∀ i, getB32 out.vSp i = .zero) ∧
      (∀ k, (getB32 out.valW k).Finite ∧ |numerical32 (getB32 out.valW k)| ≤ 1 / 4) ∧
      (∀ k, (getB32 out.gateW k).Finite ∧ |numerical32 (getB32 out.gateW k)| ≤ 1 / 4) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ cur _ hS1 hS2 hVB hGB hVS hVW hGW
      unfold foldRowsRecCosted; rw [CostedWith.op_val]
      exact ⟨hS1, hS2, hVB, hGB, hVS, hVW, hGW⟩
    | succ rem ih =>
      intro u rows cur hSum hS1 hS2 hVB hGB hVS hVW hGW
      unfold foldRowsRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val]
      have huLt : u < 64 := by omega
      rw [hWNlAct u huLt, hVS u, sparseUnitSteps_zero_wOut cfg td (getB32 pr.pPre u)
        (getB32 pr.qPre u) u hTdF rfl rfl rfl]
      dsimp only
      rw [costedBind_val, costedBind_val, CostedWith.op_val, hVB u, hGB u, hZeroSat]
      exact ih (u + 1) _ _ (by omega) (by rw [setB32_size_eq, hS1]) (by rw [setB32_size_eq, hS2])
        (hSetZero cur.valB u hVB) (hSetZero cur.gateB u hGB) (hSetZero cur.vSp u hVS)
        (hHalfPres u 0 8 0 _ cur.valW hVW) (hHalfPres u 8 8 0 _ cur.gateW hGW)
  unfold updateSparseBankWeightsCosted
  dsimp (config := { zetaHave := true }) only
  simp only [costedBind_val, CostedWith.op_val]
  rw [cfgForWire_weightBound, cfgForWire_bankSize, cfgForWire_obsDim, cfgForWire_fanIn,
    cfgForWire_etaSparse]
  exact hRows 64 0 cfg.fanInIndices sp rfl hSizes.1 hSizes.2 hValB hGateB hVSp hValW hGateW

private theorem sparseUnitSteps_perc_zeroPre (td wOut vSpOld : Binary32) (u : Nat)
    (hTdF : td.Finite) (hWF : wOut.Finite) (hTdB : |numerical32 td| ≤ 1)
    (hWB : |numerical32 wOut| ≤ 1) (hEvVSp : u % 2 = 0 → vSpOld = .zero) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let res := sparseUnitSteps defaultR2A2CapOps cfg td wOut .zero .zero spLrConst vSpOld u
    res.1.Finite ∧ res.2.1.Finite ∧
    |numerical32 res.1| ≤ 95 / 10000 ∧ |numerical32 res.2.1| ≤ 95 / 10000 ∧
    (u % 2 = 0 → res = (.zero, .zero, .zero)) := by
  dsimp only
  let cfg := Config.forWire perceivingProbeWireInterface
  have hBaseF : (td.mul wOut).Finite :=
    (b32_mul_rel td wOut hTdF hWF (by
      rw [abs_mul]; nlinarith [abs_nonneg (numerical32 td), abs_nonneg (numerical32 wOut)])).1
  have hStepB : ∀ g v,
      let st := admitOp defaultR2A2CapOps
        (spLrConst.mul (maxEmaNorm defaultR2A2CapOps cfg.normMin g v))
      st.Finite ∧ |numerical32 st| ≤ 95 / 10000 := by
    intro g v; dsimp only
    rw [show cfg.normMin = defaultNormMin from rfl]
    have hN := maxEmaNorm_bounds g v
    have hProd :
        |numerical32 spLrConst *
          numerical32 (maxEmaNorm defaultR2A2CapOps defaultNormMin g v)| ≤
        10066330 / 1073741824 := by
      rw [abs_mul, spLrConst_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10066330 / 1073741824)]
      linarith [hN.2]
    have hM := b32_mul_rel spLrConst _ spLrConst_fin hN.1 (hProd.trans (by norm_num))
    rw [admitOp_eq_self _ hM.1]
    refine ⟨hM.1, ?_⟩
    have hTri := abs_sub_abs_le_abs_sub
      (numerical32 (spLrConst.mul (maxEmaNorm defaultR2A2CapOps defaultNormMin g v)))
      (numerical32 spLrConst * numerical32 (maxEmaNorm defaultR2A2CapOps defaultNormMin g v))
    linarith [hM.2]
  have hAd0 : admitOp defaultR2A2CapOps (Portable.tanh .zero) = .zero := by
    have hT0 : Portable.tanh .zero = .zero := by decide
    rw [hT0]; unfold admitOp defaultR2A2CapOps; decide
  have hAdSZ : ∀ z : Binary32, (z = .zero ∨ z = ⟨0x80000000⟩) →
      admitOp defaultR2A2CapOps z = .zero ∨ admitOp defaultR2A2CapOps z = ⟨0x80000000⟩ := by
    rintro z (rfl | rfl)
    · left; unfold admitOp defaultR2A2CapOps; decide
    · right; unfold admitOp defaultR2A2CapOps; decide
  have hAbsSZ : ∀ z : Binary32, (z = .zero ∨ z = ⟨0x80000000⟩) → abs32 z = .zero := by
    rintro z (rfl | rfl) <;> decide
  unfold sparseUnitSteps unitKindOf
  dsimp only
  by_cases hEv : u % 2 = 0
  · have hBeq : (u % 2 == 0) = true := by simp [hEv]
    rw [ite_eq_left hBeq, hAd0, hEvVSp hEv]
    dsimp only
    have hDT0 : admitOp defaultR2A2CapOps (Binary32.one.sub (Binary32.zero.mul Binary32.zero)) =
        Binary32.one := by
      unfold admitOp defaultR2A2CapOps; decide
    rw [hDT0]
    have hG1 := hAdSZ _ (b32_signedZero_mul _ Binary32.one
      (b32_mul_signedZero_eq _ .zero hBaseF (Or.inl rfl)) b32_one_fin)
    have hV0 :
        maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV .zero .zero = .zero := by
      dsimp only [cfg]; rw [cfgForWire_lambdaV, cfgForWire_oneMinusLambdaV]
      unfold maxEmaUpdate admitOp defaultR2A2CapOps; decide
    have hN0 : ∀ g, maxEmaNorm defaultR2A2CapOps cfg.normMin g .zero = .zero := fun g => by
      dsimp only [cfg]; rw [cfgForWire_normMin]; unfold maxEmaNorm
      have hLt : Binary32.zero.less defaultNormMin = true := by decide
      rw [ite_eq_left hLt]
    have hSpM0 : admitOp defaultR2A2CapOps (spLrConst.mul .zero) = .zero := by
      unfold admitOp defaultR2A2CapOps spLrConst; decide
    rw [hAbsSZ _ hG1]
    simp only [ite_self]
    rw [hV0, hN0 _, hSpM0]
    exact ⟨b32_zero_fin, b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num,
      by rw [b32_zero_num, abs_zero]; norm_num, fun _ => rfl⟩
  · have hBeq : (u % 2 == 0) = false := by simp [hEv]
    rw [ite_eq_right (by rw [hBeq]; exact Bool.false_ne_true)]
    dsimp only
    exact ⟨(hStepB _ _).1, (hStepB _ _).1, (hStepB _ _).2, (hStepB _ _).2,
      fun h => absurd h hEv⟩

theorem updateSparseBank_zeroObs_step
    (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord perceivingProbeWireInterface.iface.maxActions.word.toNat) (td : Binary32)
    (bOld : ℚ) (_hbOld0 : 0 ≤ bOld) (hbOldHi : bOld ≤ 96 / 10000)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 1)
    (hWNl : ∀ u, u < 64 → (getB32 oldWNl (pr.action.val * 64 + u)).Finite ∧
      |numerical32 (getB32 oldWNl (pr.action.val * 64 + u))| ≤ 1)
    (hPrObs : ∀ i, getB32 pr.obs i = .zero)
    (hPrP : ∀ u, getB32 pr.pPre u = .zero) (hPrQ : ∀ u, getB32 pr.qPre u = .zero)
    (hValB : ∀ u, (getB32 sp.valB u).Finite ∧ (u % 2 = 0 → getB32 sp.valB u = .zero) ∧
      |numerical32 (getB32 sp.valB u)| ≤ bOld)
    (hGateB : ∀ u, (getB32 sp.gateB u).Finite ∧ (u % 2 = 0 → getB32 sp.gateB u = .zero) ∧
      |numerical32 (getB32 sp.gateB u)| ≤ bOld)
    (hVSp : ∀ u, u % 2 = 0 → getB32 sp.vSp u = .zero)
    (hValW : ∀ k, (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hSizes : sp.valB.size = 64 ∧ sp.gateB.size = 64) :
    let cfg := Config.forWire perceivingProbeWireInterface
    let sp' := (@updateSparseBankWeightsCosted perceivingProbeWireInterface
      defaultR2A2CapOps cfg sp oldWNl pr td).val
    sp'.valB.size = 64 ∧ sp'.gateB.size = 64 ∧
    (∀ u, (getB32 sp'.valB u).Finite ∧ (u % 2 = 0 → getB32 sp'.valB u = .zero) ∧
      |numerical32 (getB32 sp'.valB u)| ≤ bOld + 96 / 10000) ∧
    (∀ u, (getB32 sp'.gateB u).Finite ∧ (u % 2 = 0 → getB32 sp'.gateB u = .zero) ∧
      |numerical32 (getB32 sp'.gateB u)| ≤ bOld + 96 / 10000) ∧
    (∀ u, u % 2 = 0 → getB32 sp'.vSp u = .zero) ∧
    (∀ k, (getB32 sp'.valW k).Finite ∧ |numerical32 (getB32 sp'.valW k)| ≤ 1 / 4) ∧
    (∀ k, (getB32 sp'.gateW k).Finite ∧ |numerical32 (getB32 sp'.gateW k)| ≤ 1 / 4) := by
  dsimp only
  let cfg := Config.forWire perceivingProbeWireInterface
  have hHalfPres : ∀ (step : Binary32) (hStF : step.Finite) (u kOff rem k : Nat)
      (row : List Nat) (arr : Array Binary32),
      (∀ j, (getB32 arr j).Finite ∧ |numerical32 (getB32 arr j)| ≤ 1 / 4) →
      let res := (foldFanInHalfRecCosted 64 u kOff rem k row arr (fun a j idx =>
        CostedWith.op .sparseBackprop (setB32 a (u * 8 + j)
          (((getB32 a (u * 8 + j)).add (step.mul (getB32 pr.obs idx))).saturate
            defaultWeightBound.negate defaultWeightBound)))).val.1
      ∀ j, (getB32 res j).Finite ∧ |numerical32 (getB32 res j)| ≤ 1 / 4 := by
    intro step hStF u kOff rem
    induction rem with
    | zero => intro _ _ arr hA; unfold foldFanInHalfRecCosted; rw [CostedWith.op_val]; exact hA
    | succ rem ih =>
      intro k row arr hA
      unfold foldFanInHalfRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      cases row with
      | nil =>
        dsimp only
        set idx := (u * 17 + (kOff + k) * 5) % max 1 64
        have hOld := hA (u * 8 + k)
        have hSZ := b32_mul_signedZero_eq step (getB32 pr.obs idx) hStF (Or.inl (hPrObs idx))
        have hAdd := b32_add_signedZero_num (getB32 arr (u * 8 + k)) _ hOld.1
          (hOld.2.trans (by norm_num)) hSZ
        have hSat := saturate_weightBound_id _ hAdd.1
          (by rw [hAdd.2]; exact hOld.2.trans (by norm_num))
        refine ih (k + 1) [] _ (fun j => ?_)
        by_cases hEq : j = u * 8 + k
        · subst hEq
          by_cases hLt : u * 8 + k < arr.size
          · rw [getB32_setB32_eq arr _ _ hLt, hSat, hAdd.2]; exact ⟨hAdd.1, hOld.2⟩
          · unfold setB32; rw [dite_eq_right hLt]; exact hA _
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hA j
      | cons idx rest =>
        dsimp only
        have hOld := hA (u * 8 + k)
        have hSZ := b32_mul_signedZero_eq step (getB32 pr.obs idx) hStF (Or.inl (hPrObs idx))
        have hAdd := b32_add_signedZero_num (getB32 arr (u * 8 + k)) _ hOld.1
          (hOld.2.trans (by norm_num)) hSZ
        have hSat := saturate_weightBound_id _ hAdd.1
          (by rw [hAdd.2]; exact hOld.2.trans (by norm_num))
        refine ih (k + 1) rest _ (fun j => ?_)
        by_cases hEq : j = u * 8 + k
        · subst hEq
          by_cases hLt : u * 8 + k < arr.size
          · rw [getB32_setB32_eq arr _ _ hLt, hSat, hAdd.2]; exact ⟨hAdd.1, hOld.2⟩
          · unfold setB32; rw [dite_eq_right hLt]; exact hA _
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hA j
  have hZeroSat : (Binary32.zero.add Binary32.zero).saturate
      defaultWeightBound.negate defaultWeightBound = .zero := by decide
  have hRows : ∀ rem u rows (cur : SparseParams), u + rem = 64 →
      cur.valB.size = 64 → cur.gateB.size = 64 →
      (∀ i, i ≥ u → (getB32 cur.valB i).Finite ∧
        (i % 2 = 0 → getB32 cur.valB i = .zero) ∧
        |numerical32 (getB32 cur.valB i)| ≤ bOld) →
      (∀ i, i < u → (getB32 cur.valB i).Finite ∧
        (i % 2 = 0 → getB32 cur.valB i = .zero) ∧
        |numerical32 (getB32 cur.valB i)| ≤ bOld + 96 / 10000) →
      (∀ i, i ≥ u → (getB32 cur.gateB i).Finite ∧
        (i % 2 = 0 → getB32 cur.gateB i = .zero) ∧
        |numerical32 (getB32 cur.gateB i)| ≤ bOld) →
      (∀ i, i < u → (getB32 cur.gateB i).Finite ∧
        (i % 2 = 0 → getB32 cur.gateB i = .zero) ∧
        |numerical32 (getB32 cur.gateB i)| ≤ bOld + 96 / 10000) →
      (∀ i, i % 2 = 0 → getB32 cur.vSp i = .zero) →
      (∀ k, (getB32 cur.valW k).Finite ∧ |numerical32 (getB32 cur.valW k)| ≤ 1 / 4) →
      (∀ k, (getB32 cur.gateW k).Finite ∧ |numerical32 (getB32 cur.gateW k)| ≤ 1 / 4) →
      let out := (foldRowsRecCosted rem u rows cur fun c k row =>
        let wOut := getB32 oldWNl (pr.action.val * 64 + k)
        let (stepP, stepQ, vSp') :=
          sparseUnitSteps defaultR2A2CapOps cfg td wOut (getB32 pr.pPre k) (getB32 pr.qPre k)
            spLrConst (getB32 c.vSp k) k
        let base := k * 8
        let stepHalf (step : Binary32) := fun acc j idx =>
          CostedWith.op .sparseBackprop (setB32 acc (base + j)
            (((getB32 acc (base + j)).add (step.mul (getB32 pr.obs idx))).saturate
              defaultWeightBound.negate defaultWeightBound))
        CostedWith.bind (foldFanInHalfRecCosted 64 k 0 8 0 row c.valW (stepHalf stepP))
          fun (vw1, qRow) =>
            CostedWith.bind (foldFanInHalfRecCosted 64 k 8 8 0 qRow c.gateW (stepHalf stepQ))
              fun (gw1, _) =>
                let vbNew := ((getB32 c.valB k).add stepP).saturate
                  defaultWeightBound.negate defaultWeightBound
                let gbNew := ((getB32 c.gateB k).add stepQ).saturate
                  defaultWeightBound.negate defaultWeightBound
                CostedWith.op .sparseBackprop
                  { valW := vw1, valB := setB32 c.valB k vbNew,
                    gateW := gw1, gateB := setB32 c.gateB k gbNew,
                    vSp := setB32 c.vSp k vSp' }).val
      out.valB.size = 64 ∧ out.gateB.size = 64 ∧
      (∀ i, (getB32 out.valB i).Finite ∧ (i % 2 = 0 → getB32 out.valB i = .zero) ∧
        |numerical32 (getB32 out.valB i)| ≤ bOld + 96 / 10000) ∧
      (∀ i, (getB32 out.gateB i).Finite ∧ (i % 2 = 0 → getB32 out.gateB i = .zero) ∧
        |numerical32 (getB32 out.gateB i)| ≤ bOld + 96 / 10000) ∧
      (∀ i, i % 2 = 0 → getB32 out.vSp i = .zero) ∧
      (∀ k, (getB32 out.valW k).Finite ∧ |numerical32 (getB32 out.valW k)| ≤ 1 / 4) ∧
      (∀ k, (getB32 out.gateW k).Finite ∧ |numerical32 (getB32 out.gateW k)| ≤ 1 / 4) := by
    intro rem
    induction rem with
    | zero =>
      intro u _ cur hSum hS1 hS2 hVBR hVBD hGBR hGBD hVS hVW hGW
      have hu64 : u = 64 := by omega
      subst hu64; unfold foldRowsRecCosted; rw [CostedWith.op_val]
      refine ⟨hS1, hS2, fun i => ?_, fun i => ?_, hVS, hVW, hGW⟩
      · by_cases hi : i < 64
        · exact hVBD i hi
        · have hR := hVBR i (by omega); exact ⟨hR.1, hR.2.1, by linarith [hR.2.2]⟩
      · by_cases hi : i < 64
        · exact hGBD i hi
        · have hR := hGBR i (by omega); exact ⟨hR.1, hR.2.1, by linarith [hR.2.2]⟩
    | succ rem ih =>
      intro u rows cur hSum hS1 hS2 hVBR hVBD hGBR hGBD hVS hVW hGW
      unfold foldRowsRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val]
      simp only [costedBind_val, CostedWith.op_val]
      have huLt : u < 64 := by omega
      have hW := hWNl u huLt
      rw [hPrP u, hPrQ u]
      have hSU := sparseUnitSteps_perc_zeroPre td (getB32 oldWNl (pr.action.val * 64 + u))
        (getB32 cur.vSp u) u hTdF hW.1 hTdB hW.2 (hVS u)
      set st := sparseUnitSteps defaultR2A2CapOps cfg td (getB32 oldWNl (pr.action.val * 64 + u))
        .zero .zero spLrConst (getB32 cur.vSp u) u
      have hVB0 := hVBR u le_rfl
      have hGB0 := hGBR u le_rfl
      have hAddV := b32_add_rel (getB32 cur.valB u) st.1 hVB0.1 hSU.1 (by
        have := abs_add_le (numerical32 (getB32 cur.valB u)) (numerical32 st.1)
        linarith [hVB0.2.2, hSU.2.2.1])
      have hAddVB : |numerical32 ((getB32 cur.valB u).add st.1)| ≤ bOld + 96 / 10000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 ((getB32 cur.valB u).add st.1))
          (numerical32 (getB32 cur.valB u) + numerical32 st.1)
        have h2 := abs_add_le (numerical32 (getB32 cur.valB u)) (numerical32 st.1)
        linarith [hAddV.2, hVB0.2.2, hSU.2.2.1]
      have hSatV := saturate_weightBound_id _ hAddV.1 (hAddVB.trans (by linarith))
      have hAddG := b32_add_rel (getB32 cur.gateB u) st.2.1 hGB0.1 hSU.2.1 (by
        have := abs_add_le (numerical32 (getB32 cur.gateB u)) (numerical32 st.2.1)
        linarith [hGB0.2.2, hSU.2.2.2.1])
      have hAddGB : |numerical32 ((getB32 cur.gateB u).add st.2.1)| ≤ bOld + 96 / 10000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 ((getB32 cur.gateB u).add st.2.1))
          (numerical32 (getB32 cur.gateB u) + numerical32 st.2.1)
        have h2 := abs_add_le (numerical32 (getB32 cur.gateB u)) (numerical32 st.2.1)
        linarith [hAddG.2, hGB0.2.2, hSU.2.2.2.1]
      have hSatG := saturate_weightBound_id _ hAddG.1 (hAddGB.trans (by linarith))
      refine ih (u + 1) _ _ (by omega) (by rw [setB32_size_eq, hS1]) (by rw [setB32_size_eq, hS2])
        (fun i hi => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hVBR i (by omega))
        (fun i hi => by
          by_cases hEq : i = u
          · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega), hSatV]
            refine ⟨hAddV.1, fun hEv => ?_, hAddVB⟩
            have hZ := hSU.2.2.2.2 hEv
            have hSt1 : st.1 = .zero := congrArg Prod.fst hZ
            rw [hVB0.2.1 hEv, hSt1]; decide
          · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVBD i (by omega))
        (fun i hi => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hGBR i (by omega))
        (fun i hi => by
          by_cases hEq : i = u
          · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega), hSatG]
            refine ⟨hAddG.1, fun hEv => ?_, hAddGB⟩
            have hZ := hSU.2.2.2.2 hEv
            have hSt2 : st.2.1 = .zero := congrArg (fun p => p.2.1) hZ
            rw [hGB0.2.1 hEv, hSt2]; decide
          · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hGBD i (by omega))
        (fun i hEv => by
          by_cases hEq : i = u
          · subst hEq
            have hZ : st.2.2 = .zero := congrArg (fun p => p.2.2) (hSU.2.2.2.2 hEv)
            rw [hZ]
            by_cases hLt : i < cur.vSp.size
            · exact getB32_setB32_eq _ _ _ hLt
            · unfold setB32; rw [dite_eq_right hLt]; exact hVS i hEv
          · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVS i hEv)
        (hHalfPres st.1 hSU.1 u 0 8 0 _ cur.valW hVW)
        (hHalfPres st.2.1 hSU.2.1 u 8 8 0 _ cur.gateW hGW)
  unfold updateSparseBankWeightsCosted
  dsimp (config := { zetaHave := true }) only
  simp only [costedBind_val, CostedWith.op_val]
  rw [cfgForWire_weightBound, cfgForWire_bankSize, cfgForWire_obsDim, cfgForWire_fanIn,
    cfgForWire_etaSparse, show (max 1 16 : Nat).toUInt64 = 16 from rfl, spLrConst_eq]
  exact hRows 64 0 cfg.fanInIndices sp rfl hSizes.1 hSizes.2
    (fun i _ => hValB i) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun i _ => hGateB i) (fun _ h => absurd h (Nat.not_lt_zero _)) hVSp hValW hGateW

theorem evalQValues_of_zeroObs_zeroFeats
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (obs feats : Array Binary32)
    (_hCfg : s.cfg = Config.forWire perceivingProbeWireInterface)
    (hObs : ∀ i, getB32 obs i = .zero) (hFeats : ∀ u, getB32 feats u = .zero)
    (hWLinF : ∀ i, (getB32 s.head.wLin i).Finite)
    (hWNlF : ∀ i, (getB32 s.head.wNl i).Finite)
    (a : Fin 2) (hWBFin : (getB32 s.head.wBias a.val).Finite)
    (hWBNe : numerical32 (getB32 s.head.wBias a.val) ≠ 0)
    (hWBB : |numerical32 (getB32 s.head.wBias a.val)| ≤ 1) :
    getB32 (evalQValuesCosted defaultR2A2CapOps s obs feats).val a.val =
      getB32 s.head.wBias a.val := by
  have hDotZero : ∀ (ws xs : Array Binary32) (hWF : ∀ k, (getB32 ws k).Finite)
      (hXZ : ∀ k, getB32 xs k = .zero) (base rem i : Nat) (acc : Binary32),
      acc.Finite → numerical32 acc ≠ 0 → |numerical32 acc| ≤ 1 →
      foldNatRec rem i acc (fun cur j =>
        let wi := getB32 ws (base + j)
        if wi == .zero then cur else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 xs j)))) =
      acc := by
    intro ws xs hWF hXZ base rem
    induction rem with
    | zero => intro _ _ _ _ _; rfl
    | succ rem ih =>
      intro i acc hAF hANe hAB
      unfold foldNatRec; dsimp only
      by_cases hZ : (getB32 ws (base + i) == .zero) = true
      · rw [ite_eq_left hZ]; exact ih (i + 1) acc hAF hANe hAB
      · rw [ite_eq_right hZ]
        have hSZ := b32_mul_signedZero_eq (getB32 ws (base + i)) (getB32 xs i)
          (hWF _) (Or.inl (hXZ i))
        have hEq := b32_add_signedZero_exact acc _ hAF hANe (hAB.trans (by norm_num)) hSZ
        rw [hEq, admitOp_eq_self acc hAF]
        exact ih (i + 1) acc hAF hANe hAB
  have hPush2 : ∀ (f : Nat → Binary32),
      getB32 (foldNatRec 2 0 (Array.mkEmpty 2) fun out j => out.push (f j)) a.val = f a.val := by
    intro f
    rcases a with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  unfold evalQValuesCosted
  rw [foldNatCosted_val]; unfold foldNat
  have hStep : ∀ j, j = a.val →
      (CostedWith.bind
        (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
          let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
          CostedWith.op .readoutDot
            (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
        fun q1 =>
          CostedWith.bind
            (foldNatCosted s.cfg.bankSize q1 fun cur i =>
              let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
              CostedWith.op .readoutDot
                (if wi == .zero then cur
                 else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
            fun q2 => CostedWith.op .readoutDot q2).val = getB32 s.head.wBias j := by
    intro j hj; subst hj
    simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val]
    unfold foldNat
    rw [hDotZero s.head.wLin obs hWLinF hObs _ _ 0 _ hWBFin hWBNe hWBB,
      hDotZero s.head.wNl feats hWNlF hFeats _ _ 0 _ hWBFin hWBNe hWBB]
  let evalOne := fun j =>
    (CostedWith.bind
      (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
        let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
        CostedWith.op .readoutDot
          (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
      fun q1 =>
        CostedWith.bind
          (foldNatCosted s.cfg.bankSize q1 fun cur i =>
            let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
            CostedWith.op .readoutDot
              (if wi == .zero then cur
               else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
          fun q2 => CostedWith.op .readoutDot q2).val
  have hFoldEq : foldNatRec 2 0 (Array.mkEmpty 2) (fun out j =>
      (CostedWith.bind
        (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
          let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
          CostedWith.op .readoutDot
            (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
        fun q1 =>
          CostedWith.bind
            (foldNatCosted s.cfg.bankSize q1 fun cur i =>
              let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
              CostedWith.op .readoutDot
                (if wi == .zero then cur
                 else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
            fun q2 => CostedWith.op .readoutDot (out.push q2)).val) =
      foldNatRec 2 0 (Array.mkEmpty 2) (fun out j => out.push (evalOne j)) := by
    have hE : ∀ (out : Array Binary32) j,
        (CostedWith.bind
          (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
            let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
            CostedWith.op .readoutDot
              (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
          fun q1 =>
            CostedWith.bind
              (foldNatCosted s.cfg.bankSize q1 fun cur i =>
                let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
                CostedWith.op .readoutDot
                  (if wi == .zero then cur
                   else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
              fun q2 => CostedWith.op .readoutDot (out.push q2)).val = out.push (evalOne j) := by
      intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
    change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
    unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
  change getB32 (foldNatRec 2 0 (Array.mkEmpty 2) _) a.val = _
  rw [hFoldEq, hPush2 evalOne]
  exact hStep a.val rfl

theorem evalQValues_t4_approx
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (obs feats : Array Binary32)
    (a : Fin 2) (hCfg : s.cfg = Config.forWire perceivingProbeWireInterface)
    (hObs : ∀ i, getB32 obs i = .zero)
    (hWLinF : ∀ i, (getB32 s.head.wLin i).Finite)
    (hWNl : ∀ u, u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
      |numerical32 (getB32 s.head.wNl (a.val * 64 + u))| ≤ percB0 u / 500)
    (hFeats : ∀ u, u < 64 →
      (getB32 feats u).Finite ∧ |numerical32 (getB32 feats u)| ≤ 1 / 180)
    (hWBFin : (getB32 s.head.wBias a.val).Finite)
    (hWBB : |numerical32 (getB32 s.head.wBias a.val)| ≤ 1 / 10) :
    let q := getB32 (evalQValuesCosted defaultR2A2CapOps s obs feats).val a.val
    q.Finite ∧ |numerical32 q - numerical32 (getB32 s.head.wBias a.val)| ≤ 1 / 2000 := by
  dsimp only
  have hLinPres : ∀ rem i (acc : Binary32), acc.Finite → |numerical32 acc| ≤ 1 / 10 →
      let out := foldNatRec rem i acc (fun cur j =>
        let wi := getB32 s.head.wLin (a.val * 64 + j)
        if wi == .zero then cur else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs j))))
      out.Finite ∧ numerical32 out = numerical32 acc := by
    intro rem; induction rem with
    | zero => intro _ acc hF _; exact ⟨hF, rfl⟩
    | succ rem ih =>
      intro i acc hF hB
      unfold foldNatRec; dsimp only
      by_cases hZ : (getB32 s.head.wLin (a.val * 64 + i) == .zero) = true
      · rw [ite_eq_left hZ]; exact ih (i + 1) acc hF hB
      · rw [ite_eq_right hZ]
        have hSZ := b32_mul_signedZero_eq (getB32 s.head.wLin (a.val * 64 + i)) (getB32 obs i)
          (hWLinF _) (Or.inl (hObs i))
        have hAdd := b32_add_signedZero_num acc _ hF (hB.trans (by norm_num)) hSZ
        rw [admitOp_eq_self _ hAdd.1]
        have hRec := ih (i + 1) _ hAdd.1 (by rw [hAdd.2]; exact hB)
        exact ⟨hRec.1, hRec.2.trans hAdd.2⟩
  have hNlApprox : ∀ rem i (acc : Binary32) (accErr : ℚ), i + rem = 64 →
      acc.Finite → |numerical32 acc - numerical32 (getB32 s.head.wBias a.val)| ≤ accErr →
      0 ≤ accErr →
      accErr + ((List.range rem).map (fun j => percB0 (i + j) / 90000 + 1 / 2000000)).sum ≤
        1 / 2000 →
      let out := foldNatRec rem i acc (fun cur j =>
        let wi := getB32 s.head.wNl (a.val * 64 + j)
        if wi == .zero then cur else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats j))))
      out.Finite ∧ |numerical32 out - numerical32 (getB32 s.head.wBias a.val)| ≤ 1 / 2000 := by
    intro rem; induction rem with
    | zero =>
      intro i acc accErr _ hF hE _ hSum
      simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero] at hSum
      exact ⟨hF, hE.trans hSum⟩
    | succ rem ih =>
      intro i acc accErr hSum hAF hAE hErr0 hRemB
      have hRS :
          ((List.range (rem + 1)).map (fun j => percB0 (i + j) / 90000 + 1 / 2000000)).sum =
          (percB0 i / 90000 + 1 / 2000000) +
          ((List.range rem).map (fun j => percB0 (i + 1 + j) / 90000 + 1 / 2000000)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        refine congrArg₂ HAdd.hAdd (by simp only [Nat.add_zero]) ?_
        congr 1; apply List.map_congr_left; intro j _
        simp only [Function.comp_apply]
        have hIdx : i + (j + 1) = i + 1 + j := by omega
        rw [hIdx]
      rw [hRS] at hRemB
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hStepPos : 0 ≤ percB0 i / 90000 + 1 / 2000000 := by linarith [percB0_nonneg i]
      by_cases hZ : (getB32 s.head.wNl (a.val * 64 + i) == .zero) = true
      · rw [ite_eq_left hZ]
        exact ih (i + 1) acc (accErr + (percB0 i / 90000 + 1 / 2000000)) (by omega) hAF
          (hAE.trans (by linarith)) (by linarith) (by linarith)
      · rw [ite_eq_right hZ]
        have hW := hWNl i hiLt
        have hF := hFeats i hiLt
        have hProdB :
            |numerical32 (getB32 s.head.wNl (a.val * 64 + i)) * numerical32 (getB32 feats i)| ≤
            percB0 i / 90000 := by
          rw [abs_mul]
          have hM := mul_le_mul hW.2 hF.2 (abs_nonneg _) (by linarith [percB0_nonneg i])
          linarith
        have hB01 := percB0_le_one hiLt
        have hMul := b32_mul_rel _ _ hW.1 hF.1 (hProdB.trans (by linarith))
        have hMulB : |numerical32 ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i))| ≤
            percB0 i / 90000 + 1 / 4000000 := by
          have := abs_sub_abs_le_abs_sub
            (numerical32 ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i)))
            (numerical32 (getB32 s.head.wNl (a.val * 64 + i)) * numerical32 (getB32 feats i))
          linarith [hMul.2]
        have hAccB : |numerical32 acc| ≤ 1 := by
          have h1 := abs_sub_abs_le_abs_sub (numerical32 acc)
            (numerical32 (getB32 s.head.wBias a.val))
          have hNonnegTail : 0 ≤ ((List.range rem).map
              (fun j => percB0 (i + 1 + j) / 90000 + 1 / 2000000)).sum :=
            List.sum_nonneg (fun x hx => by
              rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; linarith [percB0_nonneg (i + 1 + j)])
          linarith
        have hAdd := b32_add_rel acc _ hAF hMul.1 (by
          have := abs_add_le (numerical32 acc)
            (numerical32 ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i)))
          linarith)
        rw [admitOp_eq_self _ hAdd.1]
        have hNextE :
            |numerical32 (acc.add ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i))) -
              numerical32 (getB32 s.head.wBias a.val)| ≤
            accErr + (percB0 i / 90000 + 1 / 2000000) := by
          set m := (getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i)
          have hSplit : numerical32 (acc.add m) - numerical32 (getB32 s.head.wBias a.val) =
              ((numerical32 (acc.add m) - (numerical32 acc + numerical32 m)) +
                (numerical32 acc - numerical32 (getB32 s.head.wBias a.val))) +
              numerical32 m := by ring
          rw [hSplit]
          have h1 := abs_add_le
            ((numerical32 (acc.add m) - (numerical32 acc + numerical32 m)) +
              (numerical32 acc - numerical32 (getB32 s.head.wBias a.val)))
            (numerical32 m)
          have h2 := abs_add_le
            (numerical32 (acc.add m) - (numerical32 acc + numerical32 m))
            (numerical32 acc - numerical32 (getB32 s.head.wBias a.val))
          linarith [hAdd.2]
        exact ih (i + 1) _ (accErr + (percB0 i / 90000 + 1 / 2000000)) (by omega)
          hAdd.1 hNextE (by linarith) (by linarith)
  have hSumB0 :
      ((List.range 64).map (fun j => percB0 (0 + j) / 90000 + 1 / 2000000)).sum ≤ 1 / 2000 := by
    have hFoldEq : ∀ (xs : List Nat) (init : ℚ),
        xs.foldl (fun acc u => acc + percB0 u) init = init + (xs.map percB0).sum := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    have hB0S : (List.range 64 |>.map percB0).sum ≤ 20 := by
      have h := perc_b0_sum_le; rw [hFoldEq, zero_add] at h; exact h
    have hMapSum : ((List.range 64).map (fun j => percB0 (0 + j) / 90000 + 1 / 2000000)).sum =
        ((List.range 64).map percB0).sum / 90000 + 64 / 2000000 := by
      have hL : ∀ xs : List Nat, (xs.map (fun j => percB0 (0 + j) / 90000 + 1 / 2000000)).sum =
          (xs.map percB0).sum / 90000 + (xs.length : ℚ) / 2000000 := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          rw [ih, Nat.zero_add]
          ring
      simpa using hL (List.range 64)
    rw [hMapSum]; linarith
  let evalOne := fun j =>
    (CostedWith.bind
      (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
        let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
        CostedWith.op .readoutDot
          (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
      fun q1 =>
        CostedWith.bind
          (foldNatCosted s.cfg.bankSize q1 fun cur i =>
            let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
            CostedWith.op .readoutDot
              (if wi == .zero then cur
               else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
          fun q2 => CostedWith.op .readoutDot q2).val
  have hPush2 : getB32 (foldNatRec 2 0 (Array.mkEmpty 2) fun out j => out.push (evalOne j)) a.val =
      evalOne a.val := by
    rcases a with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  have hFoldEq : (evalQValuesCosted defaultR2A2CapOps s obs feats).val =
      foldNatRec 2 0 (Array.mkEmpty 2) (fun out j => out.push (evalOne j)) := by
    unfold evalQValuesCosted; rw [foldNatCosted_val]; unfold foldNat
    have hE : ∀ (out : Array Binary32) j,
        (CostedWith.bind
          (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
            let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
            CostedWith.op .readoutDot
              (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
          fun q1 =>
            CostedWith.bind
              (foldNatCosted s.cfg.bankSize q1 fun cur i =>
                let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
                CostedWith.op .readoutDot
                  (if wi == .zero then cur
                   else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
              fun q2 => CostedWith.op .readoutDot (out.push q2)).val = out.push (evalOne j) := by
      intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
    change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
    unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
  rw [hFoldEq, hPush2]
  dsimp only [evalOne]
  simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val, hCfg, cfgForWire_obsDim,
    cfgForWire_bankSize]
  unfold foldNat
  have hL1 := hLinPres 64 0 (getB32 s.head.wBias a.val) hWBFin hWBB
  exact hNlApprox 64 0 _ 0 rfl hL1.1 (by rw [hL1.2, sub_self, abs_zero]) le_rfl (by linarith)

theorem evalQValues_t5_approx
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (obs feats : Array Binary32)
    (a : Fin 2) (rPos cPos isA0 : Bool)
    (hCfg : s.cfg = Config.forWire perceivingProbeWireInterface)
    (hObs : ∀ i, getB32 obs i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hWLin : ∀ i, i < 64 → getB32 s.head.wLin (a.val * 64 + i) =
      if 32 ≤ i ∧ i < 36 then (if rPos == isA0 then wStepP else wStepM)
      else if 48 ≤ i ∧ i < 52 then (if rPos then wStepP else wStepM) else .zero)
    (hWNl : ∀ u, u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
      |numerical32 (getB32 s.head.wNl (a.val * 64 + u))| ≤ percB0 u / 500)
    (hFeats : ∀ u, u < 64 →
      (getB32 feats u).Finite ∧ |numerical32 (getB32 feats u)| ≤ percB5 u)
    (hWBFin : (getB32 s.head.wBias a.val).Finite)
    (hWBB : |numerical32 (getB32 s.head.wBias a.val)| ≤ 1 / 10) :
    let q := getB32 (evalQValuesCosted defaultR2A2CapOps s obs feats).val a.val
    let linTarget : ℚ :=
      4 * ((if (rPos == isA0) == cPos then 1 else -1) *
            (numerical32 wStepP * numerical32 cPos32) +
           (if rPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32))
    q.Finite ∧
    |numerical32 q - (numerical32 (getB32 s.head.wBias a.val) + linTarget)| ≤ 14 / 10000 := by
  dsimp only
  let linTerm (i : Nat) : ℚ :=
    if 32 ≤ i ∧ i < 36 then
      (if (rPos == isA0) == cPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32)
    else if 48 ≤ i ∧ i < 52 then
      (if rPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32)
    else 0
  have hLinStep : ∀ (rem i : Nat) (acc : Binary32) (accVal accErr : ℚ), i + rem = 64 →
      acc.Finite → |numerical32 acc - accVal| ≤ accErr →
      |accVal| ≤ 1 / 10 + (i : ℚ) * (2 / 1000) →
      0 ≤ accErr → accErr ≤ (i : ℚ) * (1 / 2000000) →
      let out := foldNatRec rem i acc (fun cur j =>
        let wi := getB32 s.head.wLin (a.val * 64 + j)
        if wi == .zero then cur else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs j))))
      out.Finite ∧
      |numerical32 out - (accVal + ((List.range rem).map (fun j => linTerm (i + j))).sum)| ≤
        64 * (1 / 2000000) := by
    intro rem; induction rem with
    | zero =>
      intro i acc accVal accErr hSum hF hE _ _ hEB
      have hi64 : i = 64 := by omega
      subst hi64; simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero]
      exact ⟨hF, hE.trans hEB⟩
    | succ rem ih =>
      intro i acc accVal accErr hSum hAF hAE hAV hE0 hEB
      have hiLt : i < 64 := by omega
      have hRS : ((List.range (rem + 1)).map (fun j => linTerm (i + j))).sum =
          linTerm i + ((List.range rem).map (fun j => linTerm (i + 1 + j))).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        refine congrArg₂ HAdd.hAdd (by simp only [Nat.add_zero]) ?_
        congr 1; apply List.map_congr_left; intro j _
        simp only [Function.comp_apply]; congr 1; omega
      rw [hRS, ← add_assoc]
      unfold foldNatRec; dsimp only
      rw [hWLin i hiLt, hObs i]
      by_cases h1 : 32 ≤ i ∧ i < 36
      · rw [ite_eq_left h1, ite_eq_left h1]
        have hWNe : ((if rPos == isA0 then wStepP else wStepM) == .zero) = false := by
          cases rPos <;> cases isA0 <;> decide
        rw [ite_eq_right (by rw [hWNe]; exact Bool.false_ne_true)]
        have hWF : (if rPos == isA0 then wStepP else wStepM).Finite := by
          cases rPos <;> cases isA0
          · exact wStepP_fin
          · exact wStepM_fin
          · exact wStepM_fin
          · exact wStepP_fin
        have hOF : (if cPos then cPos32 else cNeg32).Finite := by
          cases cPos <;> [exact cNeg32_fin; exact cPos32_fin]
        have hProdEq : numerical32 (if rPos == isA0 then wStepP else wStepM) *
            numerical32 (if cPos then cPos32 else cNeg32) = linTerm i := by
          dsimp only [linTerm]; rw [ite_eq_left h1]
          have hW : ∀ b : Bool, numerical32 (if b then wStepP else wStepM) =
              (if b then 1 else -1) * numerical32 wStepP := by
            intro b; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, wStepP_num, wStepM_num]; ring
            · simp only [↓reduceIte]; ring
          have hC : ∀ b : Bool, numerical32 (if b then cPos32 else cNeg32) =
              (if b then 1 else -1) * numerical32 cPos32 := by
            intro b; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, cPos32_num, cNeg32_num]; ring
            · simp only [↓reduceIte]; ring
          rw [hW, hC]
          generalize (rPos == isA0) = b
          cases b <;> cases cPos
          · simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; ring
          · rw [show (false == true) = false from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · rw [show (true == false) = false from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · simp only [beq_self_eq_true, ↓reduceIte]; ring
        have hTermSmall : |linTerm i| ≤ 2 / 1000 := by
          dsimp only [linTerm]; rw [ite_eq_left h1, wStepP_num, cPos32_num]
          cases (rPos == isA0) == cPos <;> norm_num
        have hMul := b32_mul_rel _ _ hWF hOF (by rw [hProdEq]; linarith)
        set m1 := (if rPos == isA0 then wStepP else wStepM).mul
          (if cPos then cPos32 else cNeg32)
        have hAddAbs : |numerical32 acc + numerical32 m1| ≤ 2 := by
          have hiQ : (i : ℚ) ≤ 64 := by
            have : i ≤ 64 := by omega
            exact_mod_cast this
          have h1' := abs_sub_abs_le_abs_sub (numerical32 acc) accVal
          have h2' := abs_sub_abs_le_abs_sub (numerical32 m1) (linTerm i)
          rw [hProdEq] at hMul
          have h3' := abs_add_le (numerical32 acc) (numerical32 m1)
          linarith [hMul.2]
        have hAdd := b32_add_rel acc m1 hAF hMul.1 hAddAbs
        rw [admitOp_eq_self _ hAdd.1]
        have hNextE : |numerical32 (acc.add m1) - (accVal + linTerm i)| ≤
            accErr + 1 / 2000000 := by
          have hSplit : numerical32 (acc.add m1) - (accVal + linTerm i) =
              ((numerical32 (acc.add m1) - (numerical32 acc + numerical32 m1)) +
                (numerical32 acc - accVal)) +
              (numerical32 m1 - linTerm i) := by ring
          rw [hSplit]
          have h1' := abs_add_le
            ((numerical32 (acc.add m1) - (numerical32 acc + numerical32 m1)) +
              (numerical32 acc - accVal))
            (numerical32 m1 - linTerm i)
          have h2' := abs_add_le
            (numerical32 (acc.add m1) - (numerical32 acc + numerical32 m1))
            (numerical32 acc - accVal)
          rw [hProdEq] at hMul; linarith [hAdd.2, hMul.2]
        have hNextVal : |accVal + linTerm i| ≤ 1 / 10 + ((i + 1 : Nat) : ℚ) * (2 / 1000) := by
          have := abs_add_le accVal (linTerm i)
          push_cast; linarith [hAV, hTermSmall]
        exact ih (i + 1) _ (accVal + linTerm i) (accErr + 1 / 2000000) (by omega) hAdd.1 hNextE
          hNextVal (by linarith) (by push_cast; linarith)
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : 48 ≤ i ∧ i < 52
        · rw [ite_eq_left h2, ite_eq_left h2]
          have hWNe : ((if rPos then wStepP else wStepM) == .zero) = false := by
            cases rPos <;> decide
          rw [ite_eq_right (by rw [hWNe]; exact Bool.false_ne_true)]
          have hWF : (if rPos then wStepP else wStepM).Finite := by
            cases rPos <;> [exact wStepM_fin; exact wStepP_fin]
          have hProdEq : numerical32 (if rPos then wStepP else wStepM) * numerical32 cPos32 =
              linTerm i := by
            dsimp only [linTerm]; rw [ite_eq_right h1, ite_eq_left h2]
            cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepP_num, wStepM_num,
              cPos32_num] <;> ring
          have hTermSmall : |linTerm i| ≤ 2 / 1000 := by
            dsimp only [linTerm]; rw [ite_eq_right h1, ite_eq_left h2, wStepP_num, cPos32_num]
            cases rPos <;> norm_num
          have hMul := b32_mul_rel _ cPos32 hWF cPos32_fin (by rw [hProdEq]; linarith)
          set m2 := (if rPos then wStepP else wStepM).mul cPos32
          have hAddAbs : |numerical32 acc + numerical32 m2| ≤ 2 := by
            have hiQ : (i : ℚ) ≤ 64 := by
              have : i ≤ 64 := by omega
              exact_mod_cast this
            have h1' := abs_sub_abs_le_abs_sub (numerical32 acc) accVal
            have h2' := abs_sub_abs_le_abs_sub (numerical32 m2) (linTerm i)
            rw [hProdEq] at hMul
            have h3' := abs_add_le (numerical32 acc) (numerical32 m2)
            linarith [hMul.2]
          have hAdd := b32_add_rel acc m2 hAF hMul.1 hAddAbs
          rw [admitOp_eq_self _ hAdd.1]
          have hNextE :
              |numerical32 (acc.add m2) - (accVal + linTerm i)| ≤ accErr + 1 / 2000000 := by
            have hSplit : numerical32 (acc.add m2) - (accVal + linTerm i) =
                ((numerical32 (acc.add m2) - (numerical32 acc + numerical32 m2)) +
                  (numerical32 acc - accVal)) +
                (numerical32 m2 - linTerm i) := by ring
            rw [hSplit]
            have h1' := abs_add_le
              ((numerical32 (acc.add m2) - (numerical32 acc + numerical32 m2)) +
                (numerical32 acc - accVal))
              (numerical32 m2 - linTerm i)
            have h2' := abs_add_le
              (numerical32 (acc.add m2) - (numerical32 acc + numerical32 m2))
              (numerical32 acc - accVal)
            rw [hProdEq] at hMul; linarith [hAdd.2, hMul.2]
          have hNextVal : |accVal + linTerm i| ≤ 1 / 10 + ((i + 1 : Nat) : ℚ) * (2 / 1000) := by
            have := abs_add_le accVal (linTerm i); push_cast; linarith [hAV, hTermSmall]
          exact ih (i + 1) _ (accVal + linTerm i) (accErr + 1 / 2000000) (by omega) hAdd.1 hNextE
            hNextVal (by linarith) (by push_cast; linarith)
        · rw [ite_eq_right h2, ite_eq_right h2]
          have hT0 : linTerm i = 0 := by dsimp only [linTerm]; rw [ite_eq_right h1, ite_eq_right h2]
          rw [hT0, add_zero]
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ih (i + 1) acc accVal accErr (by omega) hAF hAE
            (by push_cast; linarith) hE0 (by push_cast; linarith)
  have hLinSum : ((List.range 64).map (fun j => linTerm (0 + j))).sum =
      4 * ((if (rPos == isA0) == cPos then 1 else -1) *
            (numerical32 wStepP * numerical32 cPos32) +
           (if rPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32)) := by
    let p1 : ℚ :=
      (if (rPos == isA0) == cPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32)
    let p2 : ℚ := (if rPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32)
    have hGen : ∀ (a b : ℚ),
        ((List.range 64).map (fun j =>
          if 32 ≤ j ∧ j < 36 then a
          else if 48 ≤ j ∧ j < 52 then b else 0)).sum = 4 * (a + b) := by
      intro a b
      have hEval : ∀ (xs : List Nat),
          (xs.map (fun j =>
            if 32 ≤ j ∧ j < 36 then a
            else if 48 ≤ j ∧ j < 52 then b else 0)).sum =
          ((xs.filter (fun j => decide (32 ≤ j ∧ j < 36))).length : ℚ) * a +
          ((xs.filter (fun j => decide (48 ≤ j ∧ j < 52))).length : ℚ) * b := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons]
          by_cases h1 : 32 ≤ x ∧ x < 36
          · have h2 : ¬ (48 ≤ x ∧ x < 52) := by omega
            rw [ite_eq_left h1, decide_eq_true h1, decide_eq_false h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih,
              Nat.cast_add, Nat.cast_one]
            ring
          · by_cases h2 : 48 ≤ x ∧ x < 52
            · rw [ite_eq_right h1, ite_eq_left h2, decide_eq_false h1, decide_eq_true h2]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih,
                Nat.cast_add, Nat.cast_one]
              ring
            · rw [ite_eq_right h1, ite_eq_right h2, decide_eq_false h1, decide_eq_false h2]
              simp only [Bool.false_eq_true, ↓reduceIte, ih, zero_add]
      rw [hEval]
      have hC1 :
          ((List.range 64).filter (fun j => decide (32 ≤ j ∧ j < 36))).length = 4 := by decide
      have hC2 :
          ((List.range 64).filter (fun j => decide (48 ≤ j ∧ j < 52))).length = 4 := by decide
      rw [hC1, hC2]; push_cast; ring
    simpa only [Nat.zero_add, linTerm] using hGen p1 p2
  have hNlBound : ∀ rem i (acc : Binary32) (baseVal accErr : ℚ), i + rem = 64 →
      acc.Finite → |numerical32 acc - baseVal| ≤ accErr → |baseVal| ≤ 1 / 2 →
      0 ≤ accErr →
      accErr + ((List.range rem).map (fun j =>
          percB0 (i + j) * percB5 (i + j) / 500 + 1 / 2000000)).sum ≤
        14 / 10000 →
      let out := foldNatRec rem i acc (fun cur j =>
        let wi := getB32 s.head.wNl (a.val * 64 + j)
        if wi == .zero then cur
        else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats j))))
      out.Finite ∧ |numerical32 out - baseVal| ≤ 14 / 10000 := by
    intro rem; induction rem with
    | zero =>
      intro _ acc baseVal accErr _ hF hE _ _ hSum
      simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero] at hSum
      exact ⟨hF, hE.trans hSum⟩
    | succ rem ih =>
      intro i acc baseVal accErr hSum hAF hAE hBV hE0 hRemB
      have hRS : ((List.range (rem + 1)).map (fun j =>
            percB0 (i + j) * percB5 (i + j) / 500 + 1 / 2000000)).sum =
          (percB0 i * percB5 i / 500 + 1 / 2000000) +
          ((List.range rem).map (fun j =>
            percB0 (i + 1 + j) * percB5 (i + 1 + j) / 500 + 1 / 2000000)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        refine congrArg₂ HAdd.hAdd (by simp only [Nat.add_zero]) ?_
        congr 1; apply List.map_congr_left; intro j _; simp only [Function.comp_apply]
        have hIdx : i + (j + 1) = i + 1 + j := by omega
        rw [hIdx]
      rw [hRS] at hRemB
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hStepPos : 0 ≤ percB0 i * percB5 i / 500 + 1 / 2000000 := by
        have := mul_nonneg (percB0_nonneg i) (percB5_nonneg i); linarith
      by_cases hZ : (getB32 s.head.wNl (a.val * 64 + i) == .zero) = true
      · rw [ite_eq_left hZ]
        exact ih (i + 1) acc baseVal (accErr + (percB0 i * percB5 i / 500 + 1 / 2000000))
          (by omega) hAF (hAE.trans (by linarith)) hBV (by linarith) (by linarith)
      · rw [ite_eq_right hZ]
        have hW := hWNl i hiLt
        have hF := hFeats i hiLt
        have hProdB :
            |numerical32 (getB32 s.head.wNl (a.val * 64 + i)) * numerical32 (getB32 feats i)| ≤
            percB0 i * percB5 i / 500 := by
          rw [abs_mul]
          have hM := mul_le_mul hW.2 hF.2 (abs_nonneg _) (by linarith [percB0_nonneg i])
          linarith
        have hB01 := percB0_le_one hiLt
        have hB51 := percB5_le_one hiLt
        have hProd1 : percB0 i * percB5 i / 500 ≤ 1 / 500 := by
          nlinarith [percB0_nonneg i, percB5_nonneg i]
        have hMul := b32_mul_rel _ _ hW.1 hF.1 (hProdB.trans (by linarith))
        have hMulB : |numerical32 ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i))| ≤
            percB0 i * percB5 i / 500 + 1 / 4000000 := by
          have := abs_sub_abs_le_abs_sub
            (numerical32 ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i)))
            (numerical32 (getB32 s.head.wNl (a.val * 64 + i)) * numerical32 (getB32 feats i))
          linarith [hMul.2]
        have hAccB : |numerical32 acc| ≤ 1 := by
          have h1 := abs_sub_abs_le_abs_sub (numerical32 acc) baseVal
          have hTailNn : 0 ≤ ((List.range rem).map (fun j =>
              percB0 (i + 1 + j) * percB5 (i + 1 + j) / 500 + 1 / 2000000)).sum :=
            List.sum_nonneg (fun x hx => by
              rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
              have := mul_nonneg (percB0_nonneg (i + 1 + j)) (percB5_nonneg (i + 1 + j))
              linarith)
          linarith
        have hAdd := b32_add_rel acc _ hAF hMul.1 (by
          have := abs_add_le (numerical32 acc)
            (numerical32 ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i)))
          linarith)
        rw [admitOp_eq_self _ hAdd.1]
        have hNextE :
            |numerical32 (acc.add ((getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i))) -
              baseVal| ≤ accErr + (percB0 i * percB5 i / 500 + 1 / 2000000) := by
          set m := (getB32 s.head.wNl (a.val * 64 + i)).mul (getB32 feats i)
          have hSplit : numerical32 (acc.add m) - baseVal =
              ((numerical32 (acc.add m) - (numerical32 acc + numerical32 m)) +
                (numerical32 acc - baseVal)) +
              numerical32 m := by ring
          rw [hSplit]
          have h1 := abs_add_le
            ((numerical32 (acc.add m) - (numerical32 acc + numerical32 m)) +
              (numerical32 acc - baseVal))
            (numerical32 m)
          have h2 := abs_add_le
            (numerical32 (acc.add m) - (numerical32 acc + numerical32 m))
            (numerical32 acc - baseVal)
          linarith [hAdd.2]
        exact ih (i + 1) _ baseVal (accErr + (percB0 i * percB5 i / 500 + 1 / 2000000))
          (by omega) hAdd.1 hNextE hBV (by linarith) (by linarith)
  have hNlSum : 64 * (1 / 2000000 : ℚ) +
      ((List.range 64).map (fun j =>
        percB0 (0 + j) * percB5 (0 + j) / 500 + 1 / 2000000)).sum ≤
      14 / 10000 := by
    have hFoldEq : ∀ (xs : List Nat) (init : ℚ),
        xs.foldl (fun acc u => acc + percB0 u * percB5 u) init =
          init + (xs.map (fun u => percB0 u * percB5 u)).sum := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    have hPS : ((List.range 64).map (fun u => percB0 u * percB5 u)).sum ≤ 65 / 100 := by
      have h := perc_sumProd_le; rw [hFoldEq, zero_add] at h; exact h
    have hMapSum : ((List.range 64).map (fun j =>
        percB0 (0 + j) * percB5 (0 + j) / 500 + 1 / 2000000)).sum =
        ((List.range 64).map (fun u => percB0 u * percB5 u)).sum / 500 + 64 / 2000000 := by
      have hL : ∀ xs : List Nat,
          (xs.map (fun j => percB0 (0 + j) * percB5 (0 + j) / 500 + 1 / 2000000)).sum =
          (xs.map (fun u => percB0 u * percB5 u)).sum / 500 + (xs.length : ℚ) / 2000000 := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          rw [ih, Nat.zero_add]
          ring
      simpa using hL (List.range 64)
    rw [hMapSum]; linarith
  let evalOne := fun j =>
    (CostedWith.bind
      (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
        let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
        CostedWith.op .readoutDot
          (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
      fun q1 =>
        CostedWith.bind
          (foldNatCosted s.cfg.bankSize q1 fun cur i =>
            let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
            CostedWith.op .readoutDot
              (if wi == .zero then cur
               else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
          fun q2 => CostedWith.op .readoutDot q2).val
  have hPush2 : getB32 (foldNatRec 2 0 (Array.mkEmpty 2) fun out j => out.push (evalOne j)) a.val =
      evalOne a.val := by
    rcases a with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  have hFoldEq : (evalQValuesCosted defaultR2A2CapOps s obs feats).val =
      foldNatRec 2 0 (Array.mkEmpty 2) (fun out j => out.push (evalOne j)) := by
    unfold evalQValuesCosted; rw [foldNatCosted_val]; unfold foldNat
    have hE : ∀ (out : Array Binary32) j,
        (CostedWith.bind
          (foldNatCosted s.cfg.obsDim (getB32 s.head.wBias j) fun cur i =>
            let wi := getB32 s.head.wLin (j * s.cfg.obsDim + i)
            CostedWith.op .readoutDot
              (if wi == .zero then cur
           else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 obs i)))))
          fun q1 =>
            CostedWith.bind
              (foldNatCosted s.cfg.bankSize q1 fun cur i =>
                let wi := getB32 s.head.wNl (j * s.cfg.bankSize + i)
                CostedWith.op .readoutDot
                  (if wi == .zero then cur
                   else admitOp defaultR2A2CapOps (cur.add (wi.mul (getB32 feats i)))))
              fun q2 => CostedWith.op .readoutDot (out.push q2)).val = out.push (evalOne j) := by
      intro out j; simp [evalOne, costedBind_val, CostedWith.op_val]
    change foldNatRec 2 0 (Array.mkEmpty 2) _ = _
    unfold foldNatRec; dsimp only; rw [hE]; unfold foldNatRec; dsimp only; rw [hE]; rfl
  rw [hFoldEq, hPush2]
  dsimp only [evalOne]
  simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val, hCfg, cfgForWire_obsDim,
    cfgForWire_bankSize]
  unfold foldNat
  have hL1 := hLinStep 64 0 (getB32 s.head.wBias a.val) (numerical32 (getB32 s.head.wBias a.val)) 0
    rfl hWBFin (by rw [sub_self, abs_zero])
    (by simp only [Nat.cast_zero, zero_mul, add_zero]; exact hWBB) le_rfl (by norm_num)
  rw [hLinSum] at hL1
  have hBaseValB : |numerical32 (getB32 s.head.wBias a.val) +
      4 * ((if (rPos == isA0) == cPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32) +
           (if rPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32))| ≤ 1 / 2 := by
    have h1 := abs_add_le (numerical32 (getB32 s.head.wBias a.val))
      (4 * ((if (rPos == isA0) == cPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32) +
            (if rPos then 1 else -1) * (numerical32 wStepP * numerical32 cPos32)))
    have h2 :
        |4 * ((if (rPos == isA0) == cPos then 1 else -1) *
              (numerical32 wStepP * numerical32 cPos32) +
              (if rPos then 1 else -1) *
                (numerical32 wStepP * numerical32 cPos32))| ≤ 1 / 10 := by
      rw [wStepP_num, cPos32_num]
      cases (rPos == isA0) == cPos <;> cases rPos <;> norm_num
    linarith
  exact hNlBound 64 0 _ _ (64 * (1 / 2000000)) rfl hL1.1 hL1.2 hBaseValB (by norm_num) hNlSum

theorem selectTie_of_gap (qWin qLose : Binary32)
    (hWF : qWin.Finite) (hLF : qLose.Finite)
    (hWB : |numerical32 qWin| ≤ 1) (hLB : |numerical32 qLose| ≤ 1)
    (hGap : 1 / 1000 ≤ numerical32 qWin - numerical32 qLose) :
    qLose.less qWin = true ∧
    qWin.less qLose = false ∧
    qWin.less qWin = false ∧
    selectTieOp defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) qWin qWin = true ∧
    selectTieOp defaultR2A2CapOps
      (Config.forWire perceivingProbeWireInterface) qLose qWin = false := by
  have hFinBits : ∀ x : Binary32, x.Finite → isFiniteBits32 x.bits = true := fun x hx => by
    have hEq := admitOp_eq_self x hx
    unfold admitOp defaultR2A2CapOps admitWord32 at hEq
    dsimp only at hEq
    by_cases h : isFiniteBits32 x.bits = true
    · exact h
    · rw [ite_eq_right h] at hEq
      have h0 : x.bits = 0 := congrArg Binary32.bits hEq.symm
      rw [h0] at h; exact absurd (by decide : isFiniteBits32 0 = true) h
  have hDiffSelf : qWin.sub qWin = .zero ∨ qWin.sub qWin = ⟨0x80000000⟩ := by
    have hS := b32_sub_rel qWin qWin hWF hWF (by rw [sub_self, abs_zero]; norm_num)
    have hR := binary32_sub_roundNearestEven qWin qWin hWF hWF hS.1
    rw [sub_self, roundNearestEven_zero] at hR
    have hN0 : numerical32 (qWin.sub qWin) = 0 := by simpa using hR
    have hMag0 : (qWin.sub qWin).magnitude = 0 := by
      by_contra hNe
      have hK := le_antisymm
        ((numerical32_order (qWin.sub qWin) .zero hS.1 b32_zero_fin).mp
          (le_of_eq (hN0.trans b32_zero_num.symm)))
        ((numerical32_order .zero (qWin.sub qWin) b32_zero_fin hS.1).mp
          (le_of_eq (b32_zero_num.trans hN0.symm)))
      rw [Binary32.key_eq_negative] at hK
      cases hN : (qWin.sub qWin).negative <;> rw [hN] at hK
      · rw [ite_eq_right Bool.false_ne_true] at hK; exact hNe (Int.ofNat.inj (hK.trans rfl))
      · rw [ite_eq_left rfl] at hK; change _ = (0 : Int) at hK; omega
    have hLt := (qWin.sub qWin).bits.toNat_lt
    have hMod : (qWin.sub qWin).bits.toNat % 2 ^ 31 = 0 := by
      have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
      have hA : ((qWin.sub qWin).bits &&& 0x7fffffff).toNat = 0 := hMag0
      rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hA; exact hA
    have hCases : (qWin.sub qWin).bits.toNat = 0 ∨ (qWin.sub qWin).bits.toNat = 2 ^ 31 := by omega
    rcases hCases with h0 | h1
    · left; cases hE : qWin.sub qWin with
      | mk b => rw [hE] at h0; exact congrArg Binary32.mk (UInt32.toNat_inj.mp h0)
    · right; cases hE : qWin.sub qWin with
      | mk b =>
        rw [hE] at h1; exact congrArg Binary32.mk (UInt32.toNat_inj.mp (h1.trans (by decide)))
  have hSubWL := b32_sub_rel qWin qLose hWF hLF (by
    have := abs_sub (numerical32 qWin) (numerical32 qLose); linarith)
  have hDiffGe : 9 / 10000 ≤ numerical32 (qWin.sub qLose) := by
    have := neg_le_abs (numerical32 (qWin.sub qLose) - (numerical32 qWin - numerical32 qLose))
    linarith [hSubWL.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [numerical32_less qLose qWin hLF hWF]; exact decide_eq_true (by linarith)
  · rw [numerical32_less qWin qLose hWF hLF]; exact decide_eq_false (by linarith)
  · rw [numerical32_less qWin qWin hWF hWF]; exact decide_eq_false (lt_irrefl _)
  · unfold selectTieOp defaultR2A2CapOps selectTie32
    dsimp (config := { zetaHave := true }) only
    rw [hFinBits qWin hWF, cfgForWire_tieWindow]
    rcases hDiffSelf with hD | hD <;> rw [hD] <;> decide
  · unfold selectTieOp defaultR2A2CapOps selectTie32
    dsimp (config := { zetaHave := true }) only
    rw [hFinBits qLose hLF, hFinBits qWin hWF, hFinBits _ hSubWL.1, cfgForWire_tieWindow]
    have hGt : defaultTieWindow.less (qWin.sub qLose) = true := by
      rw [numerical32_less defaultTieWindow _ defaultTieWindow_fin hSubWL.1, defaultTieWindow_num]
      exact decide_eq_true (by linarith)
    simp [hGt]

theorem r2a2_updateUtilities_preserves
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface) (feats : Array Binary32) :
    let st := (updateUtilitiesCosted defaultR2A2CapOps s feats).val
    st.cfg = s.cfg ∧ st.rng = s.rng ∧ st.stepCount = s.stepCount ∧
    st.gtAccrual = s.gtAccrual ∧ st.sigmaR = s.sigmaR ∧
    st.sparse = s.sparse ∧ st.head = s.head ∧ st.prev = s.prev := by
  simp only [updateUtilitiesCosted, costedBind_val, CostedWith.op_val, and_self]

theorem r2a2_applyGt_noReplace
    (s : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (hMat : s.stepCount < s.cfg.maturity) (hAcc : s.gtAccrual = .zero) :
    (applyGtReplacementCosted defaultR2A2CapOps s).val = (s, none) := by
  unfold applyGtReplacementCosted; dsimp only
  have hNotLe : ¬ (s.cfg.maturity ≤ s.stepCount) := Nat.not_le_of_lt hMat
  rw [ite_eq_right hNotLe, hAcc]
  have hAd0 : admitOp defaultR2A2CapOps Binary32.zero = .zero := by
    unfold admitOp defaultR2A2CapOps; decide
  rw [hAd0]
  have hLt1 : Binary32.zero.less Binary32.one = true := by decide
  rw [CostedWith.ite_val, ite_eq_left hLt1, CostedWith.op_val]
  cases s; cases hAcc; rfl


end AcornVerif.V2.AgentV2PerceivingFrame2Select
