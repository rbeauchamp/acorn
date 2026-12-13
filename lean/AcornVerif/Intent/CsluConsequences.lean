module
public import AcornVerif.Intent.Cslu
import Mathlib.Tactic.Linarith
@[expose] public section
namespace AcornVerif.Intent.Cslu
open LeanIntent

def noNullFloorModel : Model := { baseModel with nullVarFloor := fun (s2e, _) => s2e }
def noRtrlModel : Model := { baseModel with rtrlTrace := fun (_, _, dLoc) => dLoc }
def noGateModel : Model :=
  { baseModel with unitAct := fun (k, z) => match k with | .gate => 1 / 2 | .value => squashUnit z }
def unboundedBiasModel : Model := { baseModel with clampParam := fun (_, x) => x }
def growingWorkModel : Model :=
  { baseModel with
    stepWorkBound := fun q => q.maxTokens + q.maxScalars + q.actCount + q.lifetimeStep + 1 }
def trailingCodecModel : Model :=
  { baseModel with decodeState := fun bs => decodeU32 (bs.take 4) }
def nonPrefixFreeCodecModel : Model :=
  { baseModel with
    decodeState := fun bs =>
      if bs = [0x01] then some 0 else if bs = [0x01, 0x02] then some 0 else decodeU32 bs }
def altTieModel : Model :=
  { baseModel with
    cfg := { baseConfig with tieWindow := 1 / 1000 }
    selectTie := fun (q, qMax) => decide (-(1 / 1000 : Rat) ≤ qMax - q ∧ qMax - q ≤ 1 / 1000) }
def altScaleModel : Model := { baseModel with cfg := { baseConfig with workConst := 2048 } }

theorem altTieModel_meets : cslu.Meets altTieModel := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cslu_meets.mp baseModel_meets
  exact cslu_meets.mpr ⟨h1, h2, h3, ⟨h4.1, h4.2.1, h4.2.2.1, by simp only [altTieModel]; norm_num,
    fun q qMax => by simp [altTieModel, withinWindow, decide_eq_true_eq]⟩, h5⟩
theorem altScaleModel_meets : cslu.Meets altScaleModel := by
  obtain ⟨h1, h2, h3, h4, ⟨hOnce, hW, hCod⟩⟩ := cslu_meets.mp baseModel_meets
  exact cslu_meets.mpr ⟨h1, h2, h3, h4, ⟨hOnce, ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1,
    hW.2.2.2.2.1, by decide, hW.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.1, fun q => by
      have := hW.2.2.2.2.2.2.2.2 q
      simp only [altScaleModel, baseModel, baseConfig, Config.paramCount] at this ⊢; omega⟩, hCod⟩⟩

def csluLatchAndOverride : Consequence Model :=
  ⟨"convex latching keeps hidden state in [-1, 1], holds hPrev losslessly at g = 0, and \
    overwrites to v in one step at g = 1", .entailment, fun w =>
    (∀ hPrev g v, -1 ≤ hPrev → hPrev ≤ 1 → 0 ≤ g → g ≤ 1 → -1 ≤ v → v ≤ 1 →
      -1 ≤ w.csluStep (hPrev, g, v) ∧ w.csluStep (hPrev, g, v) ≤ 1) ∧
    (∀ hPrev v, -1 ≤ hPrev → hPrev ≤ 1 → -1 ≤ v → v ≤ 1 →
      w.csluStep (hPrev, 0, v) = hPrev ∧ w.csluStep (hPrev, 1, v) = v)⟩
theorem csluLatchAndOverride_holds : csluLatchAndOverride.HoldsOf cslu := by
  intro w hw
  refine ⟨fun h g v hh1 hh2 hg1 hg2 hv1 hv2 =>
      cslu_state_bounded hw ⟨hh1, hh2⟩ ⟨hg1, hg2⟩ ⟨hv1, hv2⟩,
    fun h v hh1 hh2 hv1 hv2 => ?_⟩
  have hs := (cslu_meets.mp hw).1.2.2.1
  exact ⟨by rw [hs h 0 v hh1 hh2 le_rfl (by norm_num) hv1 hv2]; linarith,
    by rw [hs h 1 v hh1 hh2 (by norm_num) le_rfl hv1 hv2]; linarith⟩

def zeroCFloorIdleFreeze : Consequence Model :=
  ⟨"zero-c_floor Max-EMA freezes every nonnegative idle slot identically when ag = 0",
    .entailment, fun w => ∀ vOld, 0 ≤ vOld → w.slotScaleUpdate (vOld, 0) = vOld⟩
theorem zeroCFloorIdleFreeze_holds : zeroCFloorIdleFreeze.HoldsOf cslu :=
  fun _ hw => (cslu_meets.mp hw).2.1.2.1.2.1

def overshootAndL2Bounded : Consequence Model :=
  ⟨"capScale enforces both recurrent overshoot (<= etaRec) and L2 row norm (<= gateL2Max)",
    .entailment, fun w =>
    (∀ eff, 0 ≤ eff → w.capScale (eff, w.cfg.etaRec) * eff ≤ w.cfg.etaRec) ∧
    (∀ nrm, 0 ≤ nrm → w.capScale (nrm, w.cfg.gateL2Max) * nrm ≤ w.cfg.gateL2Max)⟩
theorem overshootAndL2Bounded_holds : overshootAndL2Bounded.HoldsOf cslu := by
  intro w hw
  have h2 := (cslu_meets.mp hw).2.1
  have hcap : ∀ {lim val : Rat}, 0 < lim → 0 ≤ val → w.capScale (val, lim) * val ≤ lim := by
    intro lim val hlim _
    by_cases hle : val ≤ lim
    · rw [(h2.2.2.2.2 val lim hlim).1 hle, one_mul]; exact hle
    · have hlt : lim < val := lt_of_not_ge hle
      rw [(h2.2.2.2.2 val lim hlim).2 hlt, div_mul_cancel₀ _ (ne_of_gt (lt_trans hlim hlt))]
  exact ⟨fun eff he => hcap h2.1.2.1 he, fun nrm hn => hcap h2.1.2.2.2.2.2.2.1 hn⟩

def tieBoundarySensitive : Consequence Model :=
  ⟨"any positive perturbation straddling tieWindow flips greedy tie membership", .entailment,
    fun w => ∀ ε, 0 < ε →
      w.selectTie (-w.cfg.tieWindow, 0) = true ∧ w.selectTie (-(w.cfg.tieWindow + ε), 0) = false⟩
theorem tieBoundarySensitive_holds : tieBoundarySensitive.HoldsOf cslu := by
  intro w hw ε hε; have h4 := (cslu_meets.mp hw).2.2.2.1
  have h1 : w.selectTie (-w.cfg.tieWindow, 0) = true :=
    (h4.2.2.2.2 _ _).mpr ⟨by linarith [h4.2.2.2.1], by linarith [h4.2.2.2.1]⟩
  have h2 : w.selectTie (-(w.cfg.tieWindow + ε), 0) ≠ true := fun ht => by
    have := ((h4.2.2.2.2 _ _).mp ht).2; linarith
  exact ⟨h1, Bool.eq_false_iff.mpr h2⟩

def rulesOutFailureModes : Consequence Model :=
  ⟨"rules out c_floor leak, disabled EMA debiasing, dropped null-variance floor, truncated RTRL, \
    frozen gate, unclamped bias, NaN passthrough, replay, lifetime-growing work, trailing codec, \
    and non-prefix-free codec",
    .entailment, fun w =>
    w ≠ cFloorLeakModel ∧ w ≠ noDebiasModel ∧ w ≠ noNullFloorModel ∧ w ≠ noRtrlModel ∧
      w ≠ noGateModel ∧ w ≠ unboundedBiasModel ∧ w ≠ nanPassModel ∧ w ≠ replayModel ∧
      w ≠ growingWorkModel ∧ w ≠ trailingCodecModel ∧ w ≠ nonPrefixFreeCodecModel⟩
theorem rulesOutFailureModes_holds : rulesOutFailureModes.HoldsOf cslu := by
  intro w hw; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; have := (cslu_meets.mp hw).2.1.2.1.2.1 1 (by norm_num)
    simp only [cFloorLeakModel, maxZero] at this; norm_num at this
  · rintro rfl; have := ((cslu_meets.mp hw).2.2.1.2.1 1 (1 / 2) 0).1 (by norm_num)
    simp only [noDebiasModel] at this; norm_num at this
  · rintro rfl; have := (cslu_meets.mp hw).2.2.1.2.2.1 0 1 le_rfl (by norm_num)
    simp only [noNullFloorModel, maxRat] at this; norm_num at this
  · rintro rfl; have := (cslu_meets.mp hw).1.2.2.2 1 0 0 le_rfl (by norm_num)
    simp only [noRtrlModel] at this; norm_num at this
  · rintro rfl
    have := (cslu_meets.mp hw).1.2.1.2.2.2.2.2.1 (-1) 1
      (by simp [noGateModel, baseModel, baseConfig]) (by norm_num)
      (by simp [noGateModel, baseModel, baseConfig])
    simp only [noGateModel] at this; norm_num at this
  · rintro rfl
    have := ((cslu_meets.mp hw).2.1.2.2.2.1 .gateBias 10).2.1
      (by simp [unboundedBiasModel, baseModel, baseConfig, Config.paramHi]; norm_num)
    simp only [unboundedBiasModel, baseModel, baseConfig, Config.paramHi] at this; norm_num at this
  · rintro rfl; exact absurd ((cslu_meets.mp hw).2.2.2.1.2.2.1 0x7fc00000 (by decide)) (by decide)
  · rintro rfl
    have h1 := ((cslu_meets.mp hw).2.2.2.2.1.2 [⟨1, false⟩]).mp rfl ⟨1, false⟩ (by simp)
    exact absurd h1.1 (by decide)
  · rintro rfl
    have := (cslu_meets.mp hw).2.2.2.2.2.1.2.2.2.2.2.2.2.1 ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ rfl rfl rfl
    simp only [growingWorkModel] at this; omega
  · rintro rfl
    have := (cslu_meets.mp hw).2.2.2.2.2.2.2.2.2.1 (encodeU32 0) [0] 0 (by decide) (by decide)
    simp only [trailingCodecModel, baseModel, encodeU32] at this
    exact absurd this (by decide)
  · rintro rfl
    have := (cslu_meets.mp hw).2.2.2.2.2.2.2.2.2.1 [0x01] [0x02] 0 (by decide) (by decide)
    exact absurd this (by decide)

def proposerDecaySeamFreedom : Consequence Model :=
  ⟨"faster rapid-migration proposer decay (e.g. trDecay = 1/50) meets the contract alongside 1/200",
    .possibility, fun w => w.cfg.proposer.trDecay ≠ baseProposer.trDecay⟩
theorem proposerDecaySeamFreedom_holds : proposerDecaySeamFreedom.HoldsOf cslu :=
  ⟨fastDecayModel, fastDecayModel_meets, by
    simp only [proposerDecaySeamFreedom, fastDecayModel, baseConfig, baseProposer]; norm_num⟩

def tieWindowFreedom : Consequence Model :=
  ⟨"wider greedy tieWindow values meet the record alongside 1e-6", .possibility,
    fun w => w.cfg.tieWindow ≠ baseConfig.tieWindow⟩
theorem tieWindowFreedom_holds : tieWindowFreedom.HoldsOf cslu :=
  ⟨altTieModel, altTieModel_meets,
    by simp only [tieWindowFreedom, altTieModel, baseConfig]; norm_num⟩

def scaleWorkFreedom : Consequence Model :=
  ⟨"different affine step-work constants meet the parametric contract", .possibility,
    fun w => w.cfg.workConst ≠ baseConfig.workConst⟩
theorem scaleWorkFreedom_holds : scaleWorkFreedom.HoldsOf cslu :=
  ⟨altScaleModel, altScaleModel_meets,
    by simp only [scaleWorkFreedom, altScaleModel, baseConfig]; decide⟩

def csluExplained : Explanation cslu where
  shape := ⟨"A Config (with pluggable ProposerPolicy) plus 17 pure CSLU operators.",
    "Any idle operator ignoring its inputs (O4).", "Any conforming implementation of the bundle.",
    "Internal array layouts, exact transcendental approximations, and pluggable proposer decay."⟩
  dom := []
  props := [
    ⟨"Positive dims, even units, duplicate-free sparse wiring, monotone activations, convex \
      latching, and exact online RTRL.",
      "Duplicate wiring, frozen gate (A5), truncated RTRL (A6), or unbounded hidden state.",
      "16-unit K_in=16 sparse CSLU or small rational witnesses.",
      "Unit count, fan-in, exact sigmoid/tanh curves, and wiring permutations."⟩,
    ⟨"Zero-c_floor Max-EMA idle freeze, peak tracking, active decay, Lipschitz norm step, 3-branch \
      param clamping, and capScale L2/overshoot caps.",
      "c_floor > 0 idle decay (P3), unbounded biases/L2 norms (A2), or uncapped recurrent updates.",
      "Smooth C^inf activity-weighted Max-EMA with c_floor = 0 and exact L2/etaRec capping.",
      "Alpha/eta/lv/L2/bias constants inside parametric stability intervals."⟩,
    ⟨"Pluggable proposer/decay policy in (0, 1) with Class-A EMA debiasing, null-variance floor, \
      monotone energy event clock, and calm slot eviction.",
      "Disabled EMA debiasing (P1), dropped null-variance floor (P2), or unguarded slot churn.",
      "C2 slow trDecay=0.005 or faster V3-targeted rapid-migration proposer decay schedules.",
      "Proposer decay rates (V3 seam), score weighting, and slot eviction thresholds."⟩,
    ⟨"Binary64 wide inner reductions, finite-preserving Binary32 admission zeroing NaN/Inf, and \
      exact tieWindow readout.",
      "Narrow Binary32 accumulation, NaN/Inf passthrough, finite-word corruption, or bad ties.",
      "Binary32 state with Binary64 reductions (Decision 3) and parametric tieWindow.",
      "Tie-window width and deterministic vs PRNG tie breaking."⟩,
    ⟨"Strict OnceOnlyNoReplay, lifetime-independent linear CostedWith step work, and \
      Format.BoundedExact finite-admitting checkpoint round-trip.",
      "Replay buffers, resets, lifetime-growing work, oversized/trailing-byte or NaN checkpoints.",
      "Single-pass online step with affine work envelope and exact bounded tagged codec.",
      "Exact linear work coefficients, schema tag value, and binary wire layout."⟩]
  vocab := [
    ⟨"Binary32 exponent bits not all ones.", "NaN and +/-Inf.", "All finite words.", "Payload."⟩,
    ⟨"Convex latching stays in [-1, 1].", "Divergent state |h| > 1.",
      "All valid (h, g, v).", "Gate value."⟩,
    ⟨"slotScaleUpdate (vOld, 0) = vOld.", "Idle slot decay (c_floor > 0).",
      "All vOld >= 0.", "Active rate."⟩,
    ⟨"Bounded encode + exact decode.", "Oversized or lossy codec.",
      "All finite words.", "Tag/layout."⟩]
  restatement := .unconfirmed
  consequences := [
    ⟨csluLatchAndOverride, csluLatchAndOverride_holds,
      ⟨"Hidden state stays in [-1, 1], latches losslessly at g=0, overwrites in 1 step at g=1.",
        "Exponential pole decay or diverging recurrent state.",
        "Any 1-gate convex CSLU.", "None."⟩,
      .unsettled⟩,
    ⟨zeroCFloorIdleFreeze, zeroCFloorIdleFreeze_holds,
      ⟨"Idle slots experience zero scale decay when ag = 0.",
        "c_floor > 0 scale leakage crushing V1 sparse stability.",
        "All c_floor = 0 models.", "None."⟩,
      .unsettled⟩,
    ⟨overshootAndL2Bounded, overshootAndL2Bounded_holds,
      ⟨"Recurrent updates stay <= etaRec and gate weight rows stay <= gateL2Max.",
        "Unbounded gate norms or recurrent overshoot.", "Exact capScale scaling.", "None."⟩,
      .unsettled⟩,
    ⟨tieBoundarySensitive, tieBoundarySensitive_holds,
      ⟨"Any positive perturbation across tieWindow flips greedy tie membership.",
        "Claims of bit-exact f32/f64 trajectory equality across ties.",
        "Explains lockstep forks.",
        "Pending Step-4 confirmation alongside Decision 3."⟩, .unsettled⟩,
    ⟨rulesOutFailureModes, rulesOutFailureModes_holds,
      ⟨"Refutes all 11 single-defect neighbours of baseModel.",
        "c_floor leak, P1/P2/A2/A5/A6, NaN pass, replay, growing work, bad/non-prefix codec.",
        "Conforming CSLU models.", "None."⟩, .unsettled⟩,
    ⟨proposerDecaySeamFreedom, proposerDecaySeamFreedom_holds,
      ⟨"Alternative rapid-migration proposer decay rates meet the core contract.", "Nothing.",
        "Plugging V3-adapted decay policies without changing core CSLU proofs.",
        "Owner fork: isolate V3 50k-step rapid-migration decay behind pluggable proposer seam."⟩,
      .fork⟩,
    ⟨tieWindowFreedom, tieWindowFreedom_holds,
      ⟨"Parametric tieWindow admits values other than 1e-6.", "Nothing.",
        "Wider or tighter windows.", "Pending Step-4 confirmation."⟩, .unsettled⟩,
    ⟨scaleWorkFreedom, scaleWorkFreedom_holds,
      ⟨"Parametric step-work constants admit arbitrary scales.", "Nothing.",
        "M=64..4096 scaling.", "Pending Step-4 confirmation."⟩, .unsettled⟩]

end AcornVerif.Intent.Cslu
