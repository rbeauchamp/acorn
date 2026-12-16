module

public import AcornVerif.V2.CsluPerceivingRepPart1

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
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)

theorem cast_abs_le_real_s {q b : ℚ} (h : |q| ≤ b) : |(q : ℝ)| ≤ (b : ℝ) := by
  exact_mod_cast h

theorem updateBlockBetasCosted_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config)
    (block : Block) (count base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32) :
    (updateBlockBetasCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg
      block count base td xs betas hs vs).val =
    (updateBlockBetasCosted defaultR2A2CapOps cfg.baseCfg
      block count base td xs betas hs vs).val := by
  unfold updateBlockBetasCosted Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
  rfl

theorem updateWeightSliceCosted_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config)
    (wLo wHi td scale : Binary32) (count base : Nat) (xs ws betas hs : Array Binary32) :
    (updateWeightSliceCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg)
      wLo wHi td scale count base xs ws betas hs).val =
    (updateWeightSliceCosted defaultR2A2CapOps
      wLo wHi td scale count base xs ws betas hs).val := by
  unfold updateWeightSliceCosted Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
  rfl

theorem selectActionRawCosted_r2a2OpsFor_eq {w : WireInterface} (cfg : Acorn.Cslu.Config)
    (qVals : Array Binary32) (avail : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256) :
    (@selectActionRawCosted w (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg)
      cfg.baseCfg qVals avail rng).val =
    (@selectActionRawCosted w defaultR2A2CapOps cfg.baseCfg qVals avail rng).val := by
  unfold selectActionRawCosted Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
  rfl

theorem updateBlockBetas_zero_hs_unit_xs (block : Block)
    (base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBlock : block = .linear ∨ block = .nonlinear)
    (hBound : base + 64 ≤ 128) (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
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

theorem updateWeightSlice_perc_lin_approx (td : Binary32) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBase : base = 0 ∨ base = 64) (hSz : ws.size = 128)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
    (hXs : ∀ i, getB32 xs i =
      if 32 ≤ i ∧ i < 36 then cNeg32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (hWs : ∀ i, i < 64 → getB32 ws (base + i) = .zero)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst) :
    let res := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td Binary32.one 64 base xs ws betas hs).val
    res.1.size = 128 ∧
    (∀ i, i < 64 →
      let w := getB32 res.1 (base + i)
      w.Finite ∧
      (32 ≤ i ∧ i < 36 →
        |numerical32 w - (numerical32 td / 512) * numerical32 cNeg32| ≤ 1 / 1000000) ∧
      (48 ≤ i ∧ i < 52 →
        |numerical32 w - (numerical32 td / 512) * numerical32 cPos32| ≤ 1 / 1000000) ∧
      (¬ (32 ≤ i ∧ i < 36) → ¬ (48 ≤ i ∧ i < 52) → numerical32 w = 0)) ∧
    (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 res.1 j = getB32 ws j) := by
  dsimp only
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hATd := b32_mul_rel r2a2AlphaLinInitConst td r2a2AlphaLinInit_fin hTdF (by
    rw [abs_mul, r2a2AlphaLinInit_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)]
    linarith)
  have hATdB : |numerical32 (r2a2AlphaLinInitConst.mul td)| ≤ 1 / 500 := by
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (r2a2AlphaLinInitConst.mul td))
      (numerical32 r2a2AlphaLinInitConst * numerical32 td)
    have h2 := hATd.2
    rw [r2a2AlphaLinInit_num] at h1 h2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)] at h1
    linarith
  have hStepB : ∀ i, i < 64 →
      let w := (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs i))).saturate
        defaultWeightBound.negate defaultWeightBound
      w.Finite ∧
      (32 ≤ i ∧ i < 36 →
        |numerical32 w - (numerical32 td / 512) * numerical32 cNeg32| ≤ 1 / 1000000) ∧
      (48 ≤ i ∧ i < 52 →
        |numerical32 w - (numerical32 td / 512) * numerical32 cPos32| ≤ 1 / 1000000) ∧
      (¬ (32 ≤ i ∧ i < 36) → ¬ (48 ≤ i ∧ i < 52) → numerical32 w = 0) := by
    intro i _; dsimp only; rw [hXs i]
    have hActive : ∀ x : Binary32, x.Finite → |numerical32 x| ≤ 1 →
        let w := (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul x)).saturate
          defaultWeightBound.negate defaultWeightBound
        w.Finite ∧ |numerical32 w - (numerical32 td / 512) * numerical32 x| ≤ 1 / 1000000 := by
      intro x hxF hxB; dsimp only
      have hP1 : |numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 x| ≤ 1 / 500 := by
        rw [abs_mul]; nlinarith [hATdB, hxB, abs_nonneg (numerical32 x)]
      have hM := b32_mul_rel _ x hATd.1 hxF (hP1.trans (by norm_num))
      have hMB : |numerical32 ((r2a2AlphaLinInitConst.mul td).mul x)| ≤ 1 / 400 := by
        have := abs_sub_abs_le_abs_sub
          (numerical32 ((r2a2AlphaLinInitConst.mul td).mul x))
          (numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 x)
        linarith [hM.2]
      have hA := b32_add_rel .zero _ b32_zero_fin hM.1 (by
        rw [b32_zero_num, zero_add]; exact hMB.trans (by norm_num))
      have hAB : |numerical32 (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul x))| ≤ 1 := by
        have := abs_sub_abs_le_abs_sub
          (numerical32 (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul x)))
          (numerical32 Binary32.zero + numerical32 ((r2a2AlphaLinInitConst.mul td).mul x))
        rw [b32_zero_num, zero_add] at this hA; linarith [hA.2]
      rw [saturate_weightBound_id _ hA.1 (hAB.trans (by norm_num))]
      refine ⟨hA.1, ?_⟩
      have hE1 := abs_le.mp hATd.2; rw [r2a2AlphaLinInit_num] at hE1
      have hE2 := abs_le.mp hM.2; have hE3 := abs_le.mp hA.2
      rw [b32_zero_num, zero_add] at hE3
      have hDiff : |(numerical32 (r2a2AlphaLinInitConst.mul td) - numerical32 td / 512) *
          numerical32 x| ≤ 1 / 4000000 := by
        rw [abs_mul]
        have hD : |numerical32 (r2a2AlphaLinInitConst.mul td) - numerical32 td / 512| ≤
            1 / 4000000 := by rw [abs_le]; constructor <;> linarith
        exact (mul_le_mul hD hxB (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hD' := abs_le.mp hDiff
      have hId : numerical32 (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul x)) -
          numerical32 td / 512 * numerical32 x =
          (numerical32 (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul x)) -
            numerical32 ((r2a2AlphaLinInitConst.mul td).mul x)) +
          (numerical32 ((r2a2AlphaLinInitConst.mul td).mul x) -
            numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 x) +
          (numerical32 (r2a2AlphaLinInitConst.mul td) - numerical32 td / 512) * numerical32 x := by
        ring
      rw [hId, abs_le]; constructor <;> linarith
    by_cases h1 : 32 ≤ i ∧ i < 36
    · rw [ite_eq_left h1]
      have hA := hActive cNeg32 cNeg32_fin (by rw [cNeg32_num]; norm_num)
      exact ⟨hA.1, fun _ => hA.2, fun h2 => by omega, fun hN _ => absurd h1 hN⟩
    · rw [ite_eq_right h1]
      by_cases h2 : 48 ≤ i ∧ i < 52
      · rw [ite_eq_left h2]
        have hA := hActive cPos32 cPos32_fin (by rw [cPos32_num]; norm_num)
        exact ⟨hA.1, fun h1' => absurd h1' h1, fun _ => hA.2, fun _ hN => absurd h2 hN⟩
      · rw [ite_eq_right h2]
        have hSZ := b32_mul_signedZero_eq _ .zero hATd.1 (Or.inl rfl)
        have hAd := b32_add_signedZero_num .zero _ b32_zero_fin
          (by rw [b32_zero_num, abs_zero]; norm_num) hSZ
        rw [saturate_weightBound_id _ hAd.1 (by rw [hAd.2, b32_zero_num, abs_zero]; norm_num)]
        exact ⟨hAd.1, fun h1' => absurd h1' h1, fun h2' => absurd h2' h2,
          fun _ _ => hAd.2.trans b32_zero_num⟩
  have hLoop : ∀ rem i (wArr hArr : Array Binary32), i + rem = 64 → wArr.size = 128 →
      (∀ k, i ≤ k → k < 64 → getB32 wArr (base + k) = .zero) →
      (∀ k, k < i →
        let w := getB32 wArr (base + k)
        w.Finite ∧
        (32 ≤ k ∧ k < 36 →
          |numerical32 w - (numerical32 td / 512) * numerical32 cNeg32| ≤ 1 / 1000000) ∧
        (48 ≤ k ∧ k < 52 →
          |numerical32 w - (numerical32 td / 512) * numerical32 cPos32| ≤ 1 / 1000000) ∧
        (¬ (32 ≤ k ∧ k < 36) → ¬ (48 ≤ k ∧ k < 52) → numerical32 w = 0)) →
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
      (∀ k, k < 64 →
        let w := getB32 out.1 (base + k)
        w.Finite ∧
        (32 ≤ k ∧ k < 36 →
          |numerical32 w - (numerical32 td / 512) * numerical32 cNeg32| ≤ 1 / 1000000) ∧
        (48 ≤ k ∧ k < 52 →
          |numerical32 w - (numerical32 td / 512) * numerical32 cPos32| ≤ 1 / 1000000) ∧
        (¬ (32 ≤ k ∧ k < 36) → ¬ (48 ≤ k ∧ k < 52) → numerical32 w = 0)) ∧
      (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 out.1 j = getB32 ws j) := by
    intro rem; induction rem with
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
          · subst hEq; rw [getB32_setB32_eq wArr (base + k) _ (by omega)]; exact hStepB k hiLt
          · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hDone k (by omega))
        (fun j hj => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hOut j hj)
  unfold updateWeightSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  exact hLoop 64 0 ws hs rfl hSz (fun k _ hk => hWs k hk)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ => rfl)

theorem updateWeightSlice_perc_nl_cslu (td : Binary32) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hBase : base = 0 ∨ base = 64) (hSz : ws.size = 128)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 101 / 100)
    (hXsP0 : ∀ u, u < 32 → (getB32 xs u).Finite ∧ |numerical32 (getB32 xs u)| ≤ percB0 u)
    (hXsP1 : ∀ u, 32 ≤ u → u < 64 → getB32 xs u = .zero ∨ getB32 xs u = ⟨0x80000000⟩)
    (hWsP0 : ∀ u, u < 32 → getB32 ws (base + u) = .zero)
    (hWsP1 : ∀ u, 32 ≤ u → u < 64 →
      (getB32 ws (base + u)).Finite ∧ |numerical32 (getB32 ws (base + u))| ≤ 1)
    (hBetas : ∀ i, i < 128 → getB32 betas i = r2a2BetaLinInitConst) :
    let res := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate
      defaultWeightBound td Binary32.one 64 base xs ws betas hs).val
    res.1.size = 128 ∧
    (∀ u, u < 32 → (getB32 res.1 (base + u)).Finite ∧
      |numerical32 (getB32 res.1 (base + u))| ≤ percB0 u / 500) ∧
    (∀ u, 32 ≤ u → u < 64 → (getB32 res.1 (base + u)).Finite ∧
      numerical32 (getB32 res.1 (base + u)) = numerical32 (getB32 ws (base + u))) ∧
    (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 res.1 j = getB32 ws j) := by
  dsimp only
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hATd := b32_mul_rel r2a2AlphaLinInitConst td r2a2AlphaLinInit_fin hTdF (by
    rw [abs_mul, r2a2AlphaLinInit_num, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)]
    linarith)
  have hATdB : |numerical32 (r2a2AlphaLinInitConst.mul td)| ≤ 101 / 51200 + 1 / 4000000 := by
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (r2a2AlphaLinInitConst.mul td))
      (numerical32 r2a2AlphaLinInitConst * numerical32 td)
    have h2 := hATd.2
    rw [r2a2AlphaLinInit_num] at h1 h2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)] at h1
    linarith
  have hStepP0 : ∀ u, u < 32 →
      let wNew := (Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))).saturate
        defaultWeightBound.negate defaultWeightBound
      wNew.Finite ∧ |numerical32 wNew| ≤ percB0 u / 500 := by
    intro u hu; dsimp only
    have hX := hXsP0 u hu
    have hB01 := percB0_le_one (by omega : u < 64)
    have hProdAbs : |numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 (getB32 xs u)| ≤
        (101 / 51200 + 1 / 4000000) * percB0 u := by
      rw [abs_mul]
      exact mul_le_mul hATdB hX.2 (abs_nonneg _) (by norm_num)
    have hMul := b32_mul_rel _ _ hATd.1 hX.1 (hProdAbs.trans (by linarith))
    have hAdd := b32_add_rel .zero _ b32_zero_fin hMul.1 (by
      rw [b32_zero_num, zero_add]
      have h1 := abs_sub_abs_le_abs_sub
        (numerical32 ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u)))
        (numerical32 (r2a2AlphaLinInitConst.mul td) * numerical32 (getB32 xs u))
      linarith [hMul.2, hB01])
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
  have hStepP1 : ∀ u, 32 ≤ u → u < 64 →
      let wNew := ((getB32 ws (base + u)).add
        ((r2a2AlphaLinInitConst.mul td).mul (getB32 xs u))).saturate
        defaultWeightBound.negate defaultWeightBound
      wNew.Finite ∧ numerical32 wNew = numerical32 (getB32 ws (base + u)) := by
    intro u hLo hHi; dsimp only
    have hW := hWsP1 u hLo hHi
    have hSZ := b32_mul_signedZero_eq _ (getB32 xs u) hATd.1 (hXsP1 u hLo hHi)
    have hAd := b32_add_signedZero_num (getB32 ws (base + u)) _ hW.1 (hW.2.trans (by norm_num)) hSZ
    rw [saturate_weightBound_id _ hAd.1 (by rw [hAd.2]; exact hW.2.trans (by norm_num))]
    exact hAd
  have hLoop : ∀ rem i (wArr hArr : Array Binary32), i + rem = 64 → wArr.size = 128 →
      (∀ k, i ≤ k → k < 64 → getB32 wArr (base + k) = getB32 ws (base + k)) →
      (∀ k, k < i → k < 32 → (getB32 wArr (base + k)).Finite ∧
        |numerical32 (getB32 wArr (base + k))| ≤ percB0 k / 500) →
      (∀ k, k < i → 32 ≤ k → k < 64 → (getB32 wArr (base + k)).Finite ∧
        numerical32 (getB32 wArr (base + k)) = numerical32 (getB32 ws (base + k))) →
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
      (∀ k, k < 32 → (getB32 out.1 (base + k)).Finite ∧
        |numerical32 (getB32 out.1 (base + k))| ≤ percB0 k / 500) ∧
      (∀ k, 32 ≤ k → k < 64 → (getB32 out.1 (base + k)).Finite ∧
        numerical32 (getB32 out.1 (base + k)) = numerical32 (getB32 ws (base + k))) ∧
      (∀ j, (j < base ∨ base + 64 ≤ j) → getB32 out.1 j = getB32 ws j) := by
    intro rem; induction rem with
    | zero =>
      intro i wArr hArr hSum hWsz _ hD0 hD1 hOut
      have hi64 : i = 64 := by omega
      subst hi64
      exact ⟨hWsz, fun k hk => hD0 k (by omega) hk, fun k h1 h2 => hD1 k h2 h1 h2, hOut⟩
    | succ rem ih =>
      intro i wArr hArr hSum hWsz hRem hD0 hD1 hOut
      unfold foldNatRec; dsimp only
      have hiLt : i < 64 := by omega
      have hIdxLt : base + i < 128 := by rcases hBase with rfl | rfl <;> omega
      rw [hBetas (base + i) hIdxLt, hAiEq, hRem i le_rfl hiLt]
      refine ih (i + 1) _ _ (by omega) (by rw [setB32_size_eq, hWsz])
        (fun k hk1 hk2 => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem k (by omega) hk2)
        (fun k hk hk32 => by
          by_cases hEq : k = i
          · subst hEq; rw [getB32_setB32_eq wArr (base + k) _ (by omega), hWsP0 k hk32]
            exact hStepP0 k hk32
          · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hD0 k (by omega) hk32)
        (fun k hk h32 hk64 => by
          by_cases hEq : k = i
          · subst hEq; rw [getB32_setB32_eq wArr (base + k) _ (by omega)]
            exact hStepP1 k h32 hk64
          · rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hD1 k (by omega) h32 hk64)
        (fun j hj => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hOut j hj)
  unfold updateWeightSliceCosted
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  exact hLoop 64 0 ws hs rfl hSz (fun _ _ _ => rfl)
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ => rfl)


end AcornVerif.V2.CsluPerceiving
