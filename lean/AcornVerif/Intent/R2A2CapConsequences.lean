module
public import AcornVerif.Intent.R2A2Cap
public import AcornVerif.Intent.Delegation
import Mathlib.Tactic.Linarith
@[expose] public section
namespace AcornVerif.Intent.R2A2Cap
open LeanIntent
def frozenBetaModel : Model := { baseModel with updateBeta := fun (_, β, _) => β }
def frozenGtModel : Model := { baseModel with gtEligible := fun _ => false }
def altTieModel : Model :=
  { baseModel with
    cfg := { baseConfig with tieWindow := 1 / 1000 }
    selectTie := fun (q, qMax) => decide (-(1 / 1000 : Rat) ≤ qMax - q ∧ qMax - q ≤ 1 / 1000) }
theorem altTieModel_meets : r2a2Cap.Meets altTieModel := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := r2a2Cap_meets.mp baseModel_meets
  exact r2a2Cap_meets.mpr ⟨h1, h2, h3, h4, ⟨h5.1, h5.2.1, by simp only [altTieModel]; norm_num,
    fun q qMax => by simp [altTieModel, withinWindow, decide_eq_true_eq]⟩⟩
def stepSizeWithinBudget : Consequence Model :=
  ⟨"every log-step-size update keeps stepSize within its block overshoot budget eta", .entailment,
    fun w => ∀ b β dβ, w.stepSize (w.updateBeta (b, β, dβ)) ≤ w.cfg.etaOf b⟩
theorem stepSizeWithinBudget_holds : stepSizeWithinBudget.HoldsOf r2a2Cap :=
  fun _ hw => r2a2Cap_stepSize_le_eta hw
def saturatedZeroUtility : Consequence Model :=
  ⟨"any zero-variance saturated unit ranks strictly below every active positive-weight unit",
    .entailment, fun w => ∀ σ ws, 0 < σ → 0 < ws →
      w.perturbationUtil (0, ws) < w.perturbationUtil (σ, ws)⟩
theorem saturatedZeroUtility_holds : saturatedZeroUtility.HoldsOf r2a2Cap := fun _ hw _ _ hσ hw' =>
  (r2a2Cap_meets.mp hw).2.2.1.2.2.2 0 _ _ le_rfl hσ hw'
def tieBoundarySensitive : Consequence Model :=
  ⟨"any positive perturbation straddling tieWindow flips greedy tie membership", .entailment,
    fun w => ∀ ε, 0 < ε →
      w.selectTie (-w.cfg.tieWindow, 0) = true ∧ w.selectTie (-(w.cfg.tieWindow + ε), 0) = false⟩
theorem tieBoundarySensitive_holds : tieBoundarySensitive.HoldsOf r2a2Cap := by
  intro w hw ε hε; have h5 := (r2a2Cap_meets.mp hw).2.2.2.2
  have h1 : w.selectTie (-w.cfg.tieWindow, 0) = true :=
    (h5.2.2.2 _ _).mpr ⟨by linarith [h5.2.2.1], by linarith [h5.2.2.1]⟩
  have h2 : w.selectTie (-(w.cfg.tieWindow + ε), 0) ≠ true := fun ht => by
    have := ((h5.2.2.2 _ _).mp ht).2; linarith
  exact ⟨h1, Bool.eq_false_iff.mpr h2⟩
def rulesOutFailureModes : Consequence Model :=
  ⟨"rules out uncapped beta, mean utility, unguarded G&T, NaN passthrough, and frozen beta or \
    frozen G&T degeneracies", .entailment, fun w =>
    w ≠ uncappedBetaModel ∧ w ≠ meanUtilModel ∧ w ≠ thresholdGtModel ∧ w ≠ nanPassModel ∧
      w ≠ frozenBetaModel ∧ w ≠ frozenGtModel⟩
theorem rulesOutFailureModes_holds : rulesOutFailureModes.HoldsOf r2a2Cap := by
  intro w hw; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; have := (r2a2Cap_meets.mp hw).2.1.2.2.2.2.1 .linear
    simp only [uncappedBetaModel, baseModel, baseConfig, Config.betaMaxOf, Config.etaOf] at this
    norm_num at this
  · rintro rfl; have := (r2a2Cap_meets.mp hw).2.2.1.2.1 1
    simp only [meanUtilModel, maxZero] at this; norm_num at this
  · rintro rfl
    exact Bool.noConfusion (((r2a2Cap_meets.mp hw).2.2.2.1.1.2.2 ⟨0, 1, 1, 0, 0, false⟩).mp rfl).1
  · rintro rfl; exact absurd ((r2a2Cap_meets.mp hw).2.2.2.2.2.1 0x7fc00000 (by decide)) (by decide)
  · rintro rfl; have := (r2a2Cap_updateBeta_bounds hw .linear 0 0).2
    simp only [frozenBetaModel, baseModel, baseConfig, Config.betaMaxOf] at this; norm_num at this
  · rintro rfl
    have ht := ((r2a2Cap_meets.mp hw).2.2.2.1.1.2.2 ⟨400, 1, 1, 0, 0, true⟩).mpr
      ⟨rfl, Nat.le_refl _, by simp only [frozenGtModel, baseModel, baseConfig]; norm_num, le_rfl⟩
    exact Bool.noConfusion ht
def requiresSparseGdAndSkip : Consequence Model :=
  ⟨"requires both local sparse GD (0 < etaSparse < 1) and a positive residual linear skip",
    .entailment, fun w =>
      0 < w.cfg.etaSparse ∧ w.cfg.etaSparse < 1 ∧ 0 < w.cfg.etaLin ∧ 0 < w.cfg.alphaInitLin⟩
theorem requiresSparseGdAndSkip_holds : requiresSparseGdAndSkip.HoldsOf r2a2Cap := fun _ hw =>
  let h := (r2a2Cap_meets.mp hw).2.1.1; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.1, h.2.2.2.2.2.2.1⟩
def tieWindowFreedom : Consequence Model :=
  ⟨"wider greedy tieWindow values meet the record alongside 1e-6", .possibility,
    fun w => w.cfg.tieWindow ≠ baseConfig.tieWindow⟩
theorem tieWindowFreedom_holds : tieWindowFreedom.HoldsOf r2a2Cap :=
  ⟨altTieModel, altTieModel_meets, by
    simp only [tieWindowFreedom, altTieModel, baseConfig]; norm_num⟩
def paramScaleFreedom : Consequence Model :=
  ⟨"different work-budget and scale configurations meet the parametric contract", .possibility,
    fun w => w.cfg.workPerStep ≠ baseConfig.workPerStep⟩
theorem paramScaleFreedom_holds : paramScaleFreedom.HoldsOf r2a2Cap :=
  ⟨altModel, altModel_meets, by simp only [paramScaleFreedom, altModel, baseConfig]; decide⟩
def r2a2CapExplained : Explanation r2a2Cap where
  shape := ⟨"A Config plus eight pure R2-A2-Cap operator functions.",
    "Any idle operator ignoring its inputs (O4).", "Any concrete implementation of the bundle.",
    "Internal layouts, scheduling, and exact Phase-0 defaults."⟩
  dom := []
  props := [
    ⟨"Positive dims, even bounded fan-in, distinct wiring, positive work, bounded activations.",
      "Duplicate wiring, unbounded outputs, or dead TanhGLU at zero gate.",
      "Phase-0 K=64, k_fan=16 or small models with bilinear and TanhGLU units.",
      "Bank size K, fan-in k_fan, squashing curves in [-1, 1], and unit mix."⟩,
    ⟨"Sub-unity budgets, sparse GD in (0, 1), scale-symmetric init, clamped updateBeta <= eta.",
      "Uncapped beta, budgets >= 1, wraparound updateBeta, zero sparse GD, or frozen updateBeta.",
      "exp(beta) with betaMax = log(eta) or any monotone bounded stepSize map.",
      "Budget split, stepSize functional form, and update delta rule inside bounds."⟩,
    ⟨"Nonnegative Bellman-perturbation utility, zero at zero variance/weight, rising in std.",
      "Mean-magnitude utility masking I-7 zero-variance saturated units.",
      "Exact sigma * sum|w| or any strictly increasing variance-weighted utility.",
      "Outgoing weight norm and EMA variance smoothing constants."⟩,
    ⟨"G&T iff accrued, mature, confident, below-median util; clamped output-preserving bias.",
      "Unguarded pruning, frozen G&T, or wraparound/dropped bias transfer.",
      "Any maturity > 0, confFactor >= 1, weightBound > 0 with exact clamped transfer.",
      "Maturity horizon, confidence factor, tie-breaking, and weightBound."⟩,
    ⟨"Binary32 admission preserves finite words unchanged and zeros non-finite; exact tieWindow.",
      "NaN/Inf passthrough, finite-word corruption, or off-window tie selection.",
      "Any nonnegative tieWindow with exact finite-preserving Binary32 sanitizer.",
      "Choice of tieWindow and deterministic vs stochastic tie-break."⟩]
  vocab := [
    ⟨"Binary32 exponent bits not all ones.", "NaN and ±Inf.", "All finite words.", "Payload."⟩,
    ⟨"Updated stepSize <= etaOf b.", "stepSize > eta.", "Bounded step sizes.", "Exact value."⟩,
    ⟨"gtEligible returns true.", "Unqualified units.", "All-4-guard units.", "Tie order."⟩]
  restatement := .confirmed (.of "owner")
  consequences := [
    ⟨stepSizeWithinBudget, stepSizeWithinBudget_holds,
      ⟨"Every block update keeps stepSize <= eta.", "Weight-blowup step sizes > eta.",
        "Any monotone adaptation below eta.", "Adaptation rate inside bounds."⟩, .derived⟩,
    ⟨saturatedZeroUtility, saturatedZeroUtility_holds,
      ⟨"Zero-variance saturated units rank strictly below active units.",
        "I-7 stuck features hiding behind high mean magnitude.",
        "Any variance-weighted utility.", "Exact utility scaling."⟩, .derived⟩,
    ⟨tieBoundarySensitive, tieBoundarySensitive_holds,
      ⟨"Any epsilon > 0 rounding difference across tieWindow flips tie membership.",
        "Exact tie-set invariance across f32 and f64 trajectories.",
        "Explains S1_4096 2.35% argmax-fork divergence.",
        "Decided on owner's behalf (1A): accept tie-fork sensitivity under Binary32 finiteness."⟩,
      .answered r2a2CapAgentsAnswer .confirmed⟩,
    ⟨rulesOutFailureModes, rulesOutFailureModes_holds,
      ⟨"Refutes uncapped beta, mean util, unguarded G&T, NaN pass, frozen beta/G&T.",
        "All six single-defect neighbours of baseModel.", "Non-degenerate models.", "None."⟩,
      .derived⟩,
    ⟨requiresSparseGdAndSkip, requiresSparseGdAndSkip_holds,
      ⟨"Mandates local sparse GD in (0, 1) and positive residual linear skip.",
        "Pure G&T without sparse GD or dropping linear skip.",
        "Any positive sparse GD and linear skip.",
        "Decided on owner's behalf (3A/4A): keep sparse GD and linear skip mandatory."⟩,
      .answered r2a2CapAgentsAnswer .confirmed⟩,
    ⟨tieWindowFreedom, tieWindowFreedom_holds,
      ⟨"Record admits tieWindow values other than 1e-6 (e.g. 1e-3).", "Nothing.",
        "Tightening or widening tieWindow for S1_4096 parity.",
        "Decided on owner's behalf (1A): keep tieWindow parametric (default 1e-6)."⟩,
      .answered r2a2CapAgentsAnswer .confirmed⟩,
    ⟨paramScaleFreedom, paramScaleFreedom_holds,
      ⟨"Record admits parametric scale/work budgets rather than fixed Phase-0 literals.",
        "Nothing.", "Small formal models alongside Phase-0 defaults (K=64, k_fan=16).",
        "Decided on owner's behalf (2A): keep parametric stability inequalities."⟩,
      .answered r2a2CapAgentsAnswer .confirmed⟩]
end AcornVerif.Intent.R2A2Cap
