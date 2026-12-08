module
public import AcornContractsVerif.LeanIntentBridge
public import AcornVerif.Intent.R2A2CapTypes
import Mathlib.Tactic.Linarith
@[expose] public section
namespace AcornVerif.Intent.R2A2Cap
open LeanIntent

def withinWindow (q qMax win : Rat) : Prop := -win ≤ qMax - q ∧ qMax - q ≤ win
def sparseFeatureBank : Clause Model :=
  ⟨"sparse bilinear/TanhGLU bank has positive dims, even bounded fan-in, distinct wiring, \
    positive work, and bounded responsive activations in [-1, 1]", fun w =>
    (0 < w.cfg.obsDim ∧ 0 < w.cfg.bankSize ∧ 2 ≤ w.cfg.fanIn ∧ w.cfg.fanIn ≤ w.cfg.obsDim ∧
      w.cfg.fanIn % 2 = 0 ∧ 0 < w.cfg.actCount ∧ 0 < w.cfg.workPerStep ∧
      w.cfg.fanInIndices.length = w.cfg.bankSize ∧
      ∀ idxs ∈ w.cfg.fanInIndices,
        idxs.length = w.cfg.fanIn ∧ idxs.Nodup ∧ ∀ j ∈ idxs, j < w.cfg.obsDim) ∧
      ((∀ k p q, -1 ≤ w.sparseUnit (k, p, q) ∧ w.sparseUnit (k, p, q) ≤ 1) ∧
        (∀ k q, w.sparseUnit (k, 0, q) = 0) ∧ (∀ p, w.sparseUnit (.bilinear, p, 0) = 0) ∧
        (∀ p, p ≠ 0 → w.sparseUnit (.tanhGlu, p, 0) ≠ 0) ∧
        (∀ p, p ≠ 0 → ∃ q, w.sparseUnit (.bilinear, p, q) ≠ 0))⟩

def cappedStepSizes : Clause Model :=
  ⟨"sub-unity block overshoot budgets, sparse GD in (0, 1), scale-symmetric cold start, monotone \
    positive stepSize capped at eta per block, and exact clamped updateBeta on [betaMin, betaMax]",
    fun w =>
      (0 < w.cfg.etaLin ∧ 0 < w.cfg.etaNl ∧ 0 < w.cfg.etaBias ∧
        w.cfg.etaLin + w.cfg.etaNl + w.cfg.etaBias < 1 ∧ 0 < w.cfg.etaSparse ∧
        w.cfg.etaSparse < 1 ∧ 0 < w.cfg.alphaInitLin ∧
        w.cfg.alphaInitLin * w.cfg.obsDim ≤ w.cfg.etaLin ∧ 0 < w.cfg.alphaInitNl ∧
        w.cfg.alphaInitNl * w.cfg.bankSize ≤ w.cfg.etaNl ∧ 0 < w.cfg.alphaInitBias ∧
        w.cfg.alphaInitBias ≤ w.cfg.etaBias) ∧
      ((∀ b : Block, w.cfg.betaMin < w.cfg.betaMaxOf b) ∧
        (∀ β, w.cfg.betaMin ≤ β → 0 < w.stepSize β) ∧
        (∀ β₁ β₂, w.cfg.betaMin ≤ β₁ → β₁ < β₂ → w.stepSize β₁ < w.stepSize β₂) ∧
        (∀ b : Block, w.stepSize (w.cfg.betaMaxOf b) ≤ w.cfg.etaOf b) ∧
        (∀ b β dβ,
          (β + dβ < w.cfg.betaMin → w.updateBeta (b, β, dβ) = w.cfg.betaMin) ∧
          (w.cfg.betaMaxOf b < β + dβ → w.updateBeta (b, β, dβ) = w.cfg.betaMaxOf b) ∧
          (w.cfg.betaMin ≤ β + dβ → β + dβ ≤ w.cfg.betaMaxOf b →
            w.updateBeta (b, β, dβ) = β + dβ)))⟩
def varianceBellmanUtility : Clause Model :=
  ⟨"Bellman-perturbation utility is nonnegative, vanishes at zero variance or zero weight, and \
    strictly increases in std dev under positive weight", fun w =>
    (∀ σ ws, 0 ≤ w.perturbationUtil (σ, ws)) ∧ (∀ ws, w.perturbationUtil (0, ws) = 0) ∧
      (∀ σ, w.perturbationUtil (σ, 0) = 0) ∧
      (∀ σ₁ σ₂ ws, 0 ≤ σ₁ → σ₁ < σ₂ → 0 < ws →
        w.perturbationUtil (σ₁, ws) < w.perturbationUtil (σ₂, ws))⟩
def continualGtReplacement : Clause Model :=
  ⟨"G&T eligibility requires accrual, positive maturity, confidence, and below-median utility, \
    and bias transfer clamps wBias + fMean * wUnit onto [-weightBound, weightBound]", fun w =>
    (0 < w.cfg.maturity ∧ 1 ≤ w.cfg.confFactor ∧
      ∀ q, w.gtEligible q = true ↔
        (q.accrualReady = true ∧ w.cfg.maturity ≤ q.age ∧
          q.meanAlpha ≤ w.cfg.confFactor * q.medAlpha ∧ q.rankUtil ≤ q.medUtil)) ∧
      (0 < w.cfg.weightBound ∧
        ∀ wb fm wu,
          (wb + fm * wu < -w.cfg.weightBound →
            w.biasTransfer (wb, fm, wu) = -w.cfg.weightBound) ∧
          (w.cfg.weightBound < wb + fm * wu →
            w.biasTransfer (wb, fm, wu) = w.cfg.weightBound) ∧
          (-w.cfg.weightBound ≤ wb + fm * wu → wb + fm * wu ≤ w.cfg.weightBound →
            w.biasTransfer (wb, fm, wu) = wb + fm * wu))⟩
def binary32FinitenessAndTieWindow : Clause Model :=
  ⟨"Binary32 admission preserves every finite word unchanged and maps non-finite words to zero, \
    and tie-window selection matches withinWindow", fun w =>
    (∀ b, isFiniteBits32 b = true → w.admitWord32 b = b) ∧
      (∀ b, isFiniteBits32 b = false → w.admitWord32 b = 0) ∧
      0 ≤ w.cfg.tieWindow ∧
      (∀ q qMax, w.selectTie (q, qMax) = true ↔ withinWindow q qMax w.cfg.tieWindow)⟩
def mStepSize : Member Model := ⟨"stepSize", Rat, Rat, fun w => w.stepSize⟩
def mUpdateBeta : Member Model := ⟨"updateBeta", Block × Rat × Rat, Rat, fun w => w.updateBeta⟩
def mSparseUnit : Member Model := ⟨"sparseUnit", UnitKind × Rat × Rat, Rat, fun w => w.sparseUnit⟩
def mPerturbationUtil : Member Model :=
  ⟨"perturbationUtil", Rat × Rat, Rat, fun w => w.perturbationUtil⟩
def mGtEligible : Member Model := ⟨"gtEligible", GtQuery, Bool, fun w => w.gtEligible⟩
def mBiasTransfer : Member Model := ⟨"biasTransfer", Rat × Rat × Rat, Rat, fun w => w.biasTransfer⟩
def mAdmitWord32 : Member Model := ⟨"admitWord32", UInt32, UInt32, fun w => w.admitWord32⟩
def mSelectTie : Member Model := ⟨"selectTie", Rat × Rat, Bool, fun w => w.selectTie⟩
def r2a2Cap : IntentRecord Model where
  shape := .bundle (fun w => w.cfg) mStepSize
    [mUpdateBeta, mSparseUnit, mPerturbationUtil, mGtEligible, mBiasTransfer, mAdmitWord32,
      mSelectTie]
  dom := []
  props := [sparseFeatureBank, cappedStepSizes, varianceBellmanUtility, continualGtReplacement,
    binary32FinitenessAndTieWindow]
  vocab := [
    ⟨"finite Binary32 word", UInt32, fun b => isFiniteBits32 b = true⟩,
    ⟨"updated step size stays within block overshoot budget", Model × Block × Rat × Rat,
      fun x => x.1.stepSize (x.1.updateBeta (x.2.1, x.2.2.1, x.2.2.2)) ≤ x.1.cfg.etaOf x.2.1⟩,
    ⟨"unit is eligible for continual G&T replacement", Model × GtQuery,
      fun x => x.1.gtEligible x.2 = true⟩]
theorem r2a2Cap_meets {w : Model} :
    r2a2Cap.Meets w ↔
      sparseFeatureBank.holds w ∧ cappedStepSizes.holds w ∧ varianceBellmanUtility.holds w ∧
        continualGtReplacement.holds w ∧ binary32FinitenessAndTieWindow.holds w := by
  simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, r2a2Cap, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, true_and]
def clampRat (lo hi x : Rat) : Rat := if x < lo then lo else if hi < x then hi else x
def maxZero (x : Rat) : Rat := if 0 ≤ x then x else 0
def baseConfig : Config :=
  { obsDim := 4, bankSize := 2, fanIn := 2, actCount := 2, fanInIndices := [[0, 1], [2, 3]],
    etaLin := 3 / 20, etaNl := 3 / 20, etaBias := 2 / 25, etaSparse := 3 / 20,
    betaMin := -16, betaMaxLin := -2, betaMaxNl := -2, betaMaxBias := -9,
    alphaInitLin := 1 / 40, alphaInitNl := 1 / 20, alphaInitBias := 1 / 25,
    weightBound := 512, maturity := 400, confFactor := 21 / 20,
    tieWindow := 1 / 1000000, workPerStep := 16 }
def baseModel : Model where
  cfg := baseConfig
  stepSize := fun β => (β + 17) / 100
  updateBeta := fun (b, β, dβ) => clampRat baseConfig.betaMin (baseConfig.betaMaxOf b) (β + dβ)
  sparseUnit := fun (k, p, q) => match k with
    | .bilinear => clampRat (-1) 1 p * clampRat (-1) 1 q
    | .tanhGlu => clampRat (-1) 1 p * ((1 + clampRat (-1) 1 q) / 2)
  perturbationUtil := fun (σ, ws) => maxZero σ * maxZero ws
  gtEligible := fun q => q.accrualReady && decide (baseConfig.maturity ≤ q.age) &&
    decide (q.meanAlpha ≤ baseConfig.confFactor * q.medAlpha) && decide (q.rankUtil ≤ q.medUtil)
  biasTransfer := fun (wb, fm, wu) =>
    clampRat (-baseConfig.weightBound) baseConfig.weightBound (wb + fm * wu)
  admitWord32 := fun b => if isFiniteBits32 b then b else 0
  selectTie := fun (q, qMax) =>
    decide (-baseConfig.tieWindow ≤ qMax - q ∧ qMax - q ≤ baseConfig.tieWindow)

theorem clampRat_bounds {lo hi : Rat} (hle : lo ≤ hi) (x : Rat) :
    lo ≤ clampRat lo hi x ∧ clampRat lo hi x ≤ hi := by
  unfold clampRat
  split <;> first | exact ⟨le_rfl, hle⟩ | (split <;> first | exact ⟨hle, le_rfl⟩ |
    (constructor <;> linarith))
theorem clampRat_spec {lo hi : Rat} (hle : lo ≤ hi) (x : Rat) :
    (x < lo → clampRat lo hi x = lo) ∧ (hi < x → clampRat lo hi x = hi) ∧
      (lo ≤ x → x ≤ hi → clampRat lo hi x = x) := by
  unfold clampRat
  refine ⟨fun h => ite_eq_left h, fun h => by rw [ite_eq_right (by linarith), ite_eq_left h],
    fun h1 h2 => by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩
theorem clampUnit_ne_zero {p : Rat} (hp : p ≠ 0) : clampRat (-1) 1 p ≠ 0 := by
  unfold clampRat; by_cases h1 : p < -1
  · rw [ite_eq_left h1]; norm_num
  · rw [ite_eq_right h1]; by_cases h2 : 1 < p
    · rw [ite_eq_left h2]; norm_num
    · rw [ite_eq_right h2]; exact hp
theorem mul_in_unit {a b : Rat} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a * b ∧ a * b ≤ 1 := by constructor <;> nlinarith
theorem baseModel_meets : r2a2Cap.Meets baseModel := by
  refine r2a2Cap_meets.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun idxs h => by
        simp only [baseModel, baseConfig, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide⟩
  · refine ⟨fun k p q => by
        have hp := clampRat_bounds (lo := (-1 : Rat)) (hi := 1) (by norm_num) p
        have hq := clampRat_bounds (lo := (-1 : Rat)) (hi := 1) (by norm_num) q
        cases k with
        | bilinear => exact mul_in_unit hp hq
        | tanhGlu => exact mul_in_unit hp ⟨by linarith, by linarith⟩,
      fun k q => by cases k <;> simp [baseModel, clampRat] <;> norm_num,
      fun p => by simp [baseModel, clampRat]; norm_num,
      fun p hp => by
        have h0 : clampRat (-1) 1 0 = 0 := by unfold clampRat; norm_num
        simp only [baseModel, h0]; intro h; exact clampUnit_ne_zero hp (by linarith),
      fun p hp => ⟨1, by
        have h1 : clampRat (-1) 1 1 = 1 := by unfold clampRat; norm_num
        simp only [baseModel, h1, mul_one]; exact clampUnit_ne_zero hp⟩⟩
  · simp only [baseModel, baseConfig]; norm_num
  · refine ⟨fun b => by cases b <;> simp [baseModel, baseConfig, Config.betaMaxOf] <;> norm_num,
      fun β h => by simp only [baseModel, baseConfig] at h ⊢; linarith,
      fun β₁ β₂ _ h => by simp only [baseModel]; linarith,
      fun b => by
        cases b <;> simp [baseModel, baseConfig, Config.betaMaxOf, Config.etaOf] <;> norm_num,
      fun b _ _ => clampRat_spec (by
        cases b <;> simp [baseModel, baseConfig, Config.betaMaxOf] <;> norm_num) _⟩
  · refine ⟨fun σ ws => mul_nonneg (by unfold maxZero; split <;> linarith)
        (by unfold maxZero; split <;> linarith),
      fun ws => by simp [baseModel, maxZero], fun σ => by simp [baseModel, maxZero],
      fun σ₁ σ₂ ws h1 h12 hw => ?_⟩
    simp only [baseModel, maxZero, ite_eq_left h1, ite_eq_left (le_trans h1 (le_of_lt h12)),
      ite_eq_left (le_of_lt hw)]; nlinarith
  · exact ⟨by decide, by simp only [baseModel, baseConfig]; norm_num,
      fun q => by simp [baseModel, Bool.and_eq_true, decide_eq_true_eq, and_assoc]⟩
  · exact ⟨by simp only [baseModel, baseConfig]; norm_num,
      fun _ _ _ => clampRat_spec (by simp only [baseModel, baseConfig]; norm_num) _⟩
  · exact ⟨fun b hb => by simp [baseModel, hb], fun b hb => by simp [baseModel, hb],
      by simp only [baseModel, baseConfig]; norm_num,
      fun q qMax => by simp [baseModel, withinWindow, decide_eq_true_eq]⟩
theorem r2a2Cap_updateBeta_bounds {w : Model} (hw : r2a2Cap.Meets w) (b : Block) (β dβ : Rat) :
    w.cfg.betaMin ≤ w.updateBeta (b, β, dβ) ∧ w.updateBeta (b, β, dβ) ≤ w.cfg.betaMaxOf b := by
  have hb := (r2a2Cap_meets.mp hw).2.1.2; have hord := hb.1 b; have hc := hb.2.2.2.2 b β dβ
  by_cases h1 : β + dβ < w.cfg.betaMin
  · rw [hc.1 h1]; exact ⟨le_rfl, le_of_lt hord⟩
  · by_cases h2 : w.cfg.betaMaxOf b < β + dβ
    · rw [hc.2.1 h2]; exact ⟨le_of_lt hord, le_rfl⟩
    · rw [hc.2.2 (by linarith) (by linarith)]; exact ⟨by linarith, by linarith⟩
theorem r2a2Cap_stepSize_le_eta {w : Model} (hw : r2a2Cap.Meets w) (b : Block) (β dβ : Rat) :
    w.stepSize (w.updateBeta (b, β, dβ)) ≤ w.cfg.etaOf b := by
  have hb := (r2a2Cap_meets.mp hw).2.1.2; have hbd := r2a2Cap_updateBeta_bounds hw b β dβ
  rcases lt_or_eq_of_le hbd.2 with hlt | heq
  · exact le_trans (le_of_lt (hb.2.2.1 _ _ hbd.1 hlt)) (hb.2.2.2.1 b)
  · rw [heq]; exact hb.2.2.2.1 b
theorem r2a2Cap_o1 : ∀ g ∈ o1 r2a2Cap, Nonempty g.1 := o1_wellTyped r2a2Cap
theorem r2a2Cap_o2Run : O2Run r2a2Cap :=
  (o2Run_correct _).mpr ⟨baseModel, baseModel_meets.1, baseModel_meets.2⟩
theorem r2a2Cap_o2 : O2 r2a2Cap := by
  refine (o2_correct _).mpr ⟨⟨baseModel, fun _ h => nomatch h⟩, fun p hp => ?_⟩
  simp only [r2a2Cap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0x3f800000, by decide⟩
  · exact ⟨(baseModel, .linear, -2, 0), r2a2Cap_stepSize_le_eta baseModel_meets .linear (-2) 0⟩
  · exact ⟨(baseModel, ⟨400, 1, 1, 0, 0, true⟩), by simp [baseModel, baseConfig]; norm_num⟩
def uncappedBetaModel : Model := { baseModel with cfg := { baseConfig with betaMaxLin := 0 } }
def meanUtilModel : Model := { baseModel with perturbationUtil := fun (_, ws) => maxZero ws }
def thresholdGtModel : Model := { baseModel with gtEligible := fun _ => true }
def nanPassModel : Model := { baseModel with admitWord32 := id }
theorem r2a2Cap_o3 : O3 r2a2Cap := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [r2a2Cap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨{ baseModel with cfg := { baseConfig with fanInIndices := [[0, 0], [2, 3]] } },
      fun h => absurd (h.1.2.2.2.2.2.2.2.2 [0, 0] (by simp)).2.1 (by decide)⟩
  · exact ⟨uncappedBetaModel, fun h => by
      have := h.2.2.2.2.1 .linear
      simp only [uncappedBetaModel, baseModel, baseConfig, Config.betaMaxOf, Config.etaOf] at this
      norm_num at this⟩
  · exact ⟨meanUtilModel, fun h => by
      have := h.2.1 1; simp only [meanUtilModel, maxZero] at this; norm_num at this⟩
  · exact ⟨thresholdGtModel, fun h =>
      absurd ((h.1.2.2 ⟨0, 1, 1, 0, 0, false⟩).mp rfl).1 (by decide)⟩
  · exact ⟨nanPassModel, fun h => absurd (h.2.1 0x7fc00000 (by decide)) (by decide)⟩
theorem r2a2Cap_o4 : O4 r2a2Cap := by
  refine (o4_correct _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨c, f1, f2, f3, f4, f5, f6, f7, f8⟩ ⟨c', g1, g2, g3, g4, g5, g6, g7, g8⟩ hc hm
    cases hc; cases hm mStepSize (by simp); cases hm mUpdateBeta (by simp)
    cases hm mSparseUnit (by simp); cases hm mPerturbationUtil (by simp)
    cases hm mGtEligible (by simp); cases hm mBiasTransfer (by simp)
    cases hm mAdmitWord32 (by simp); cases hm mSelectTie (by simp); rfl
  · intro m hm f; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{ baseModel with stepSize := f }, rfl⟩
    · exact ⟨{ baseModel with updateBeta := f }, rfl⟩
    · exact ⟨{ baseModel with sparseUnit := f }, rfl⟩
    · exact ⟨{ baseModel with perturbationUtil := f }, rfl⟩
    · exact ⟨{ baseModel with gtEligible := f }, rfl⟩
    · exact ⟨{ baseModel with biasTransfer := f }, rfl⟩
    · exact ⟨{ baseModel with admitWord32 := f }, rfl⟩
    · exact ⟨{ baseModel with selectTie := f }, rfl⟩
  · rintro w ⟨m, hm, hig⟩ hw
    obtain ⟨⟨_, hAct⟩, ⟨_, hBeta⟩, hUtil, ⟨hGt, hBias⟩, hBin⟩ := r2a2Cap_meets.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hlt := hBeta.2.2.1 _ _ le_rfl (hBeta.1 .linear)
      have : w.stepSize w.cfg.betaMin = w.stepSize (w.cfg.betaMaxOf .linear) := hig _ _; linarith
    · have hb := hBeta.1 .linear
      have h1 := (hBeta.2.2.2.2 .linear w.cfg.betaMin 0).2.2 (by linarith) (by linarith)
      have h2 := (hBeta.2.2.2.2 .linear (w.cfg.betaMaxOf .linear) 0).2.2 (by linarith) (by linarith)
      have : w.updateBeta (.linear, w.cfg.betaMin, 0) =
          w.updateBeta (.linear, w.cfg.betaMaxOf .linear, 0) := hig _ _; linarith
    · exact hAct.2.2.2.1 1 (by norm_num)
        ((hig (.tanhGlu, 1, 0) (.bilinear, 1, 0)).trans (hAct.2.2.1 1))
    · have h0 := hUtil.2.1 1; have hlt := hUtil.2.2.2 0 1 1 le_rfl (by norm_num) (by norm_num)
      have : w.perturbationUtil (0, 1) = w.perturbationUtil (1, 1) := hig _ _; linarith
    · have ht : w.gtEligible ⟨w.cfg.maturity, 1, 1, 0, 0, true⟩ = true :=
        (hGt.2.2 _).mpr ⟨rfl, Nat.le_refl _, by linarith [hGt.2.1], le_rfl⟩
      have heq : w.gtEligible ⟨0, 1, 1, 0, 0, false⟩ =
          w.gtEligible ⟨w.cfg.maturity, 1, 1, 0, 0, true⟩ := hig _ _
      exact Bool.noConfusion ((hGt.2.2 _).mp (heq.trans ht)).1
    · have h0 := (hBias.2 0 0 0).2.2 (by linarith [hBias.1]) (by linarith [hBias.1])
      have h1 := (hBias.2 w.cfg.weightBound 0 0).2.2 (by linarith [hBias.1]) (by linarith [hBias.1])
      have : w.biasTransfer (0, 0, 0) = w.biasTransfer (w.cfg.weightBound, 0, 0) := hig _ _
      linarith [hBias.1]
    · have h1 := hBin.1 0x3f800000 (by decide); have h0 := hBin.2.1 0x7fc00000 (by decide)
      have heq : w.admitWord32 0x3f800000 = w.admitWord32 0x7fc00000 := hig _ _
      rw [h1, h0] at heq; exact absurd heq (by decide)
    · have ht : w.selectTie (0, 0) = true :=
        (hBin.2.2.2 0 0).mpr ⟨by linarith [hBin.2.2.1], by linarith [hBin.2.2.1]⟩
      have hle := ((hBin.2.2.2 0 (w.cfg.tieWindow + 1)).mp ((hig _ _).trans ht)).2; linarith
def R2A2CapFreedom (u v : Model) : Prop :=
  (u.cfg.etaLin + u.cfg.etaNl + u.cfg.etaBias < 1 ∧
    v.cfg.etaLin + v.cfg.etaNl + v.cfg.etaBias < 1) ∧
  (∀ b β dβ, u.stepSize (u.updateBeta (b, β, dβ)) ≤ u.cfg.etaOf b ∧
    v.stepSize (v.updateBeta (b, β, dβ)) ≤ v.cfg.etaOf b) ∧
  (∀ ws, u.perturbationUtil (0, ws) = 0 ∧ v.perturbationUtil (0, ws) = 0) ∧
  (u.cfg.maturity = v.cfg.maturity → u.cfg.confFactor = v.cfg.confFactor →
    u.gtEligible = v.gtEligible) ∧ u.admitWord32 = v.admitWord32
theorem r2a2Cap_o5_rel : O5 r2a2Cap (.rel R2A2CapFreedom) := by
  refine (o5_correct _ _).mpr fun u v hu hv => ?_
  have hu' := r2a2Cap_meets.mp hu; have hv' := r2a2Cap_meets.mp hv
  refine ⟨⟨hu'.2.1.1.2.2.2.1, hv'.2.1.1.2.2.2.1⟩,
    fun b β dβ => ⟨r2a2Cap_stepSize_le_eta hu b β dβ, r2a2Cap_stepSize_le_eta hv b β dβ⟩,
    fun ws => ⟨hu'.2.2.1.2.1 ws, hv'.2.2.1.2.1 ws⟩,
    fun hm hc => funext fun q => Bool.eq_iff_iff.mpr (by
      rw [hu'.2.2.2.1.1.2.2 q, hv'.2.2.2.1.1.2.2 q, hm, hc]),
    funext fun b => by cases hb : isFiniteBits32 b with
      | false => rw [hu'.2.2.2.2.2.1 b hb, hv'.2.2.2.2.2.1 b hb]
      | true => rw [hu'.2.2.2.2.1 b hb, hv'.2.2.2.2.1 b hb]⟩
theorem r2a2Cap_o5_widest : O5 r2a2Cap .widest := o5_widest _
def altModel : Model := { baseModel with cfg := { baseConfig with workPerStep := 32 } }
theorem altModel_meets : r2a2Cap.Meets altModel := by
  obtain ⟨⟨h1, ha⟩, h2, h3, h4, h5⟩ := r2a2Cap_meets.mp baseModel_meets
  exact r2a2Cap_meets.mpr ⟨⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    by decide, h1.2.2.2.2.2.2.2⟩, ha⟩, h2, h3, h4, h5⟩
theorem r2a2Cap_not_o5_eq : ¬ O5 r2a2Cap .eq :=
  not_o5_eq baseModel_meets altModel_meets fun h =>
    absurd (congrArg (fun w => w.cfg.workPerStep) h) (by decide)
theorem r2a2Cap_pairs :
    ∀ c ∈ r2a2Cap.props, OPair (Pair.whole r2a2Cap c) (fun _ => True) :=
  fun c hc => (oPair_whole_iff _ _ _).mpr ⟨baseModel, trivial, fun _ => baseModel_meets.2 c hc⟩
def blockBetaPair : Pair Model :=
  ⟨Block × Rat × Rat, fun _ => True, fun x w => w.stepSize (w.updateBeta x) ≤ w.cfg.etaOf x.1⟩
theorem blockBetaPair_oPair : OPair blockBetaPair r2a2Cap.Meets :=
  oPair_of ⟨(.linear, -2, 0), trivial⟩ fun x _ =>
    ⟨baseModel, baseModel_meets, r2a2Cap_stepSize_le_eta baseModel_meets x.1 x.2.1 x.2.2⟩
end AcornVerif.Intent.R2A2Cap
