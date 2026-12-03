module

public import AcornContractsVerif.CurrentOrder
public import AcornPrimitives.AmortizedPlanner
public import AcornPrimitives.LatentActionModel
public import AcornVerif.Intent.OneStream
public import AcornWorlds.MicroduckAdapter

public section

namespace AcornVerif.V2.ModelPlanWorlds

open Acorn Acorn.Checkpoint Acorn.Host Acorn.Host.Microduck
open Acorn.V2 Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.Intent

private theorem rat_abs_mul (a b : ℚ) : |a * b| = |a| * |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb),
      mul_neg]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb),
      neg_mul]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb),
      neg_mul_neg]

theorem optionTrack_exclusive (track : OptionTrack) :
    ¬ (track.isExecuting = true ∧ track.isFollowing = true) := by
  cases track <;> simp [OptionTrack.isExecuting, OptionTrack.isFollowing]

theorem optionTrack_trichotomy (track : OptionTrack) :
    (track.isIdle = true ∧ track.isExecuting = false ∧ track.isFollowing = false) ∨
      (track.isIdle = false ∧ track.isExecuting = true ∧ track.isFollowing = false) ∨
      (track.isIdle = false ∧ track.isExecuting = false ∧ track.isFollowing = true) := by
  cases track <;>
    simp [OptionTrack.isIdle, OptionTrack.isExecuting, OptionTrack.isFollowing]

theorem optionTrack_consumer_bound (track : OptionTrack) :
    track.activeConsumerCount ≤ 1 ∧
      (track.activeConsumerCount = 0 ↔ track.isIdle = true) ∧
      (track.activeConsumerCount = 1 ↔
        track.isExecuting = true ∨ track.isFollowing = true) := by
  cases track <;>
    simp [OptionTrack.activeConsumerCount, OptionTrack.isIdle,
      OptionTrack.isExecuting, OptionTrack.isFollowing]

theorem optionTrack_no_dual_mode (track : OptionTrack) (o1 o2 : Nat) :
    ¬ (track = .executing o1 ∧ track = .following o2) := by
  rintro ⟨h1, h2⟩
  rw [h1] at h2
  exact OptionTrack.noConfusion h2

theorem latentModel_step_track_exclusive {cfg : ModelConfig}
    (state : LatentModelState cfg) (input : ModelTransitionInput cfg) :
    let next := LatentActionModel.step state input
    ¬ (next.track.isExecuting = true ∧ next.track.isFollowing = true) ∧
      next.track.Valid cfg.optionCount ∧
      next.stepsApplied = state.stepsApplied + 1 ∧
      (∀ opt : Fin cfg.optionCount,
        (next.options.get opt).lastTraceCoeff =
          offPolicyTraceWeight cfg.traceMode cfg.lambda
            (input.optionTargetProbs.get opt) input.behaviorProb) ∧
      (∀ idx : Fin cfg.gvfCount,
        (next.gvfs.get idx).prediction = (state.gvfs.get idx).predict input.nextLatent) :=
  ⟨optionTrack_exclusive _, (LatentActionModel.step state input).trackValid,
    step_stepsApplied_eq state input, step_option_lastTraceCoeff state input,
    step_gvf_prediction_eq state input⟩

theorem retraceWeight_in_unitInterval (lam piProb muProb : UnitProb) :
    Acorn.Poly.unitInterval.Contains (retraceWeight lam piProb muProb).value ∧
      (retraceWeight lam piProb muProb).value.Finite :=
  ⟨(retraceWeight lam piProb muProb).legal, (retraceWeight lam piProb muProb).legal.1⟩

theorem retraceWeight_zero_behavior (lam piProb : UnitProb) :
    (retraceWeight lam piProb zeroUnit).value = .zero := by
  have hNotLess : Binary32.zero.less zeroUnit.value = false := by decide
  unfold retraceWeight
  rw [hNotLess]
  rfl

theorem treeBackupWeight_in_unitInterval (lam piProb : UnitProb) :
    Acorn.Poly.unitInterval.Contains (treeBackupWeight lam piProb).value ∧
      (treeBackupWeight lam piProb).value.Finite :=
  ⟨(treeBackupWeight lam piProb).legal, (treeBackupWeight lam piProb).legal.1⟩

theorem offPolicyTraceWeight_in_unitInterval (mode : OffPolicyTraceMode)
    (lam piProb muProb : UnitProb) :
    Acorn.Poly.unitInterval.Contains (offPolicyTraceWeight mode lam piProb muProb).value ∧
      (offPolicyTraceWeight mode lam piProb muProb).value.Finite :=
  ⟨(offPolicyTraceWeight mode lam piProb muProb).legal,
    (offPolicyTraceWeight mode lam piProb muProb).legal.1⟩

theorem updateTraceEntry_in_traceRange (gamma : StrictDiscount) (traceCoeff : UnitProb)
    (prevTrace : ModelTrace) (feature : LatentScalar) :
    traceRange.Contains (updateTraceEntry gamma traceCoeff prevTrace feature).value ∧
      (updateTraceEntry gamma traceCoeff prevTrace feature).value.Finite :=
  ⟨(updateTraceEntry gamma traceCoeff prevTrace feature).legal,
    (updateTraceEntry gamma traceCoeff prevTrace feature).legal.1⟩

@[expose] def retraceCoeffRat (lam pi mu : ℚ) : ℚ :=
  if 0 < mu then lam * min 1 (pi / mu) else 0

@[expose] def treeBackupCoeffRat (lam pi : ℚ) : ℚ :=
  lam * pi

theorem retraceCoeffRat_bounds {lam pi mu : ℚ}
    (hLam0 : 0 ≤ lam) (hLam1 : lam ≤ 1) (hPi0 : 0 ≤ pi) :
    0 ≤ retraceCoeffRat lam pi mu ∧
      retraceCoeffRat lam pi mu ≤ lam ∧
      retraceCoeffRat lam pi mu ≤ 1 := by
  unfold retraceCoeffRat
  split_ifs with hMu
  · have hDiv0 : 0 ≤ pi / mu := div_nonneg hPi0 (le_of_lt hMu)
    have hMin0 : 0 ≤ min (1 : ℚ) (pi / mu) := le_min zero_le_one hDiv0
    have hMin1 : min (1 : ℚ) (pi / mu) ≤ 1 := min_le_left 1 (pi / mu)
    have hMulLe : lam * min 1 (pi / mu) ≤ lam := by
      calc
        lam * min 1 (pi / mu) ≤ lam * 1 := mul_le_mul_of_nonneg_left hMin1 hLam0
        _ = lam := mul_one lam
    exact ⟨mul_nonneg hLam0 hMin0, hMulLe, le_trans hMulLe hLam1⟩
  · exact ⟨le_refl 0, hLam0, zero_le_one⟩

theorem retraceCoeffRat_safe_le_ratio {lam pi mu : ℚ}
    (hLam1 : lam ≤ 1) (hPi0 : 0 ≤ pi) (hMu : 0 < mu) :
    retraceCoeffRat lam pi mu ≤ pi / mu := by
  unfold retraceCoeffRat
  rw [ite_eq_left hMu]
  have hDiv0 : 0 ≤ pi / mu := div_nonneg hPi0 (le_of_lt hMu)
  have hMinLe : min (1 : ℚ) (pi / mu) ≤ pi / mu := min_le_right 1 (pi / mu)
  calc
    lam * min 1 (pi / mu) ≤ 1 * min 1 (pi / mu) :=
      mul_le_mul_of_nonneg_right hLam1 (le_min zero_le_one hDiv0)
    _ = min 1 (pi / mu) := one_mul _
    _ ≤ pi / mu := hMinLe

theorem retraceCoeffRat_onPolicy_full {lam mu : ℚ} (hMu : 0 < mu) :
    retraceCoeffRat lam mu mu = lam := by
  unfold retraceCoeffRat
  rw [ite_eq_left hMu, div_self (ne_of_gt hMu), min_self, mul_one]

theorem retraceCoeffRat_dominates_treeBackup {lam pi mu : ℚ}
    (hLam0 : 0 ≤ lam) (hPi0 : 0 ≤ pi) (hPi1 : pi ≤ 1) (hMu0 : 0 < mu) (hMu1 : mu ≤ 1) :
    treeBackupCoeffRat lam pi ≤ retraceCoeffRat lam pi mu := by
  unfold treeBackupCoeffRat retraceCoeffRat
  rw [ite_eq_left hMu0]
  apply mul_le_mul_of_nonneg_left _ hLam0
  apply le_min hPi1
  exact (le_div_iff₀ hMu0).mpr (by nlinarith)

@[expose] def streamingTraceRat (gamma : ℚ) (c phi : Nat → ℚ) : Nat → ℚ
  | 0 => phi 0
  | t + 1 => gamma * c (t + 1) * streamingTraceRat gamma c phi t + phi (t + 1)

@[expose] def traceTailProduct (c : Nat → ℚ) (j : Nat) : Nat → ℚ
  | 0 => 1
  | k + 1 => traceTailProduct c j k * c (j + k + 1)

@[expose] def munosEq25Partial (gamma : ℚ) (c phi : Nat → ℚ) (t : Nat) : Nat → ℚ
  | 0 => gamma ^ t * traceTailProduct c 0 t * phi 0
  | k + 1 =>
      munosEq25Partial gamma c phi t k +
        gamma ^ (t - (k + 1)) * traceTailProduct c (k + 1) (t - (k + 1)) * phi (k + 1)

@[expose] def munosEq25Sum (gamma : ℚ) (c phi : Nat → ℚ) (t : Nat) : ℚ :=
  munosEq25Partial gamma c phi t t

private theorem munosEq25Partial_step (gamma : ℚ) (c phi : Nat → ℚ) (t : Nat) :
    ∀ k, k ≤ t →
      munosEq25Partial gamma c phi (t + 1) k =
        gamma * c (t + 1) * munosEq25Partial gamma c phi t k
  | 0, _ => by
    simp only [munosEq25Partial, traceTailProduct, Nat.zero_add, pow_succ]
    ring
  | k + 1, hk => by
    have hPrev := munosEq25Partial_step gamma c phi t k (Nat.le_of_succ_le hk)
    have hSub : t + 1 - (k + 1) = (t - (k + 1)) + 1 := by omega
    have hIdx : k + 1 + (t - (k + 1)) + 1 = t + 1 := by omega
    simp only [munosEq25Partial]
    rw [hPrev, hSub, pow_succ, traceTailProduct, hIdx]
    ring

theorem streamingTraceRat_eq_munosEq25 (gamma : ℚ) (c phi : Nat → ℚ) (t : Nat) :
    streamingTraceRat gamma c phi t = munosEq25Sum gamma c phi t := by
  induction t with
  | zero =>
    simp only [streamingTraceRat, munosEq25Sum, munosEq25Partial, traceTailProduct, pow_zero]
    ring
  | succ t ih =>
    simp only [streamingTraceRat, munosEq25Sum, munosEq25Partial]
    rw [ih]
    unfold munosEq25Sum
    rw [munosEq25Partial_step gamma c phi t t (Nat.le_refl t)]
    have hZero : t + 1 - (t + 1) = 0 := Nat.sub_self (t + 1)
    rw [hZero]
    simp only [pow_zero, traceTailProduct]
    ring

theorem streamingTraceRat_zero_cut_retains_current (gamma : ℚ) (c phi : Nat → ℚ) (t : Nat)
    (hCut : c (t + 1) = 0) :
    streamingTraceRat gamma c phi (t + 1) = phi (t + 1) := by
  unfold streamingTraceRat
  rw [hCut]
  ring

@[expose] def DagEdge {n : Nat} (dag : GvfDag n) (src dst : Fin n) : Prop :=
  ∃ (dep : Fin src.val) (w : LatentScalar),
    (dag.get src).source = .composed dep w ∧ dep.val = dst.val

inductive DagReachable {n : Nat} (dag : GvfDag n) : Fin n → Fin n → Prop where
  | step {a b : Fin n} (h : DagEdge dag a b) : DagReachable dag a b
  | trans {a b c : Fin n} (h1 : DagEdge dag a b) (h2 : DagReachable dag b c) :
      DagReachable dag a c

theorem gvfDag_edge_lt {n : Nat} (dag : GvfDag n) {src dst : Fin n}
    (h : DagEdge dag src dst) : dst.val < src.val := by
  obtain ⟨dep, _, _, hEq⟩ := h
  rw [← hEq]
  exact dep.isLt

theorem gvfDag_reachable_lt {n : Nat} (dag : GvfDag n) {src dst : Fin n}
    (h : DagReachable dag src dst) : dst.val < src.val := by
  induction h with
  | step hEdge => exact gvfDag_edge_lt dag hEdge
  | trans hEdge _ ih => exact Nat.lt_trans ih (gvfDag_edge_lt dag hEdge)

theorem gvfDag_acyclic {n : Nat} (dag : GvfDag n) (i : Fin n) :
    ¬ DagReachable dag i i := fun h =>
  Nat.lt_irrefl i.val (gvfDag_reachable_lt dag h)

theorem gvfDag_asymmetric {n : Nat} (dag : GvfDag n) (i j : Fin n)
    (h : DagReachable dag i j) : ¬ DagReachable dag j i := fun hBack =>
  Nat.lt_irrefl i.val (Nat.lt_trans (gvfDag_reachable_lt dag hBack) (gvfDag_reachable_lt dag h))

private theorem defaultGeometric_get (count latentDim : Nat) (hDim : 0 < latentDim) :
    ∀ i : Fin count,
      (GvfDag.defaultGeometric count latentDim hDim).get i =
        ⟨geometricGamma i.val, .latentCoord (i.val % latentDim)⟩ := by
  induction count with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro ⟨v, hv⟩
    by_cases hLt : v < k
    · simp only [GvfDag.defaultGeometric, GvfDag.get, hLt, ↓reduceDIte]
      exact ih ⟨v, hLt⟩
    · simp only [GvfDag.defaultGeometric, GvfDag.get, hLt, ↓reduceDIte]
      have hEq : v = k := by omega
      subst hEq
      rfl

theorem gvfDag_defaultGeometric_no_edges (count latentDim : Nat) (hDim : 0 < latentDim)
    (src dst : Fin count) :
    ¬ DagEdge (GvfDag.defaultGeometric count latentDim hDim) src dst := by
  rintro ⟨dep, w, hSrc, _⟩
  rw [defaultGeometric_get count latentDim hDim src] at hSrc
  cases hSrc

private theorem zero32_val : numerical32 (.zero : Binary32) = 0 := by
  change (0 : ℚ) = 0
  rfl

private theorem half32_val :
    (⟨0x3f000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3f000000⟩ = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2
  norm_num

private theorem maxGamma32_val :
    (⟨0x3f7fc000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3f7fc000⟩ = 1023 / 1024 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 16760832 * (2 : ℚ) ^ (-24 : Int) = 1023 / 1024
  norm_num

private theorem negOne32_val :
    (⟨0xbf800000⟩ : Binary32).Finite ∧ numerical32 ⟨0xbf800000⟩ = -1 := by
  refine ⟨by decide, ?_⟩
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1
  norm_num

private theorem one32_val :
    (⟨0x3f800000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3f800000⟩ = 1 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1
  norm_num

private theorem geometricGamma_key_ge_half (idx : Nat) :
    (⟨0x3f000000⟩ : Binary32).key ≤ (geometricGamma idx).value.key := by
  match idx with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | n + 9 =>
    have hVal : (geometricGamma (n + 9)).value = ⟨0x3f7fc000⟩ := rfl
    rw [hVal]
    decide

theorem geometricGamma_strict_contraction (idx : Nat) :
    (geometricGamma idx).value.Finite ∧
      (1 / 2 : ℚ) ≤ numerical32 (geometricGamma idx).value ∧
      numerical32 (geometricGamma idx).value ≤ 1023 / 1024 ∧
      numerical32 (geometricGamma idx).value < 1 := by
  have hFin : (geometricGamma idx).value.Finite := (geometricGamma idx).legal.1
  have hLo : numerical32 ⟨0x3f000000⟩ ≤ numerical32 (geometricGamma idx).value :=
    (numerical32_order ⟨0x3f000000⟩ (geometricGamma idx).value half32_val.1 hFin).mpr
      (geometricGamma_key_ge_half idx)
  have hHi : numerical32 (geometricGamma idx).value ≤ numerical32 ⟨0x3f7fc000⟩ :=
    (numerical32_order (geometricGamma idx).value ⟨0x3f7fc000⟩ hFin maxGamma32_val.1).mpr
      (geometricGamma idx).legal.2.2
  rw [half32_val.2] at hLo
  rw [maxGamma32_val.2] at hHi
  exact ⟨hFin, hLo, hHi, lt_of_le_of_lt hHi (by norm_num)⟩

@[expose] def normalizedCumulantRat (gamma c : ℚ) : ℚ :=
  (1 - gamma) * c

@[expose] def normalizedBellmanStepRat (gamma c vNext : ℚ) : ℚ :=
  normalizedCumulantRat gamma c + gamma * vNext

theorem normalizedBellmanStepRat_preserves_scale {gamma c vNext M : ℚ}
    (hG0 : 0 ≤ gamma) (hG1 : gamma ≤ 1) (hC : |c| ≤ M) (hV : |vNext| ≤ M) :
    |normalizedBellmanStepRat gamma c vNext| ≤ M := by
  unfold normalizedBellmanStepRat normalizedCumulantRat
  have h1G : 0 ≤ 1 - gamma := sub_nonneg.mpr hG1
  calc
    |(1 - gamma) * c + gamma * vNext|
        ≤ |(1 - gamma) * c| + |gamma * vNext| := abs_add_le _ _
    _ = (1 - gamma) * |c| + gamma * |vNext| := by
      rw [rat_abs_mul, rat_abs_mul, abs_of_nonneg h1G, abs_of_nonneg hG0]
    _ ≤ (1 - gamma) * M + gamma * M :=
      add_le_add (mul_le_mul_of_nonneg_left hC h1G) (mul_le_mul_of_nonneg_left hV hG0)
    _ = M := by ring

theorem normalizedBellmanStepRat_contraction {gamma c v1 v2 : ℚ} (hG0 : 0 ≤ gamma) :
    |normalizedBellmanStepRat gamma c v1 - normalizedBellmanStepRat gamma c v2| =
      gamma * |v1 - v2| := by
  unfold normalizedBellmanStepRat normalizedCumulantRat
  have hEq : (1 - gamma) * c + gamma * v1 - ((1 - gamma) * c + gamma * v2) =
      gamma * (v1 - v2) := by ring
  rw [hEq, rat_abs_mul, abs_of_nonneg hG0]

@[expose] def normalizedRolloutRat (gamma : ℚ) (c : Nat → ℚ) (vTerm : ℚ) : Nat → ℚ
  | 0 => vTerm
  | T + 1 =>
      normalizedBellmanStepRat gamma (c 0)
        (normalizedRolloutRat gamma (fun k => c (k + 1)) vTerm T)

theorem normalizedRolloutRat_preserves_scale {gamma M : ℚ} (c : Nat → ℚ) (vTerm : ℚ)
    (T : Nat) (hG0 : 0 ≤ gamma) (hG1 : gamma ≤ 1)
    (hC : ∀ k < T, |c k| ≤ M) (hTerm : |vTerm| ≤ M) :
    |normalizedRolloutRat gamma c vTerm T| ≤ M := by
  induction T generalizing c with
  | zero => exact hTerm
  | succ T ih =>
    unfold normalizedRolloutRat
    exact normalizedBellmanStepRat_preserves_scale hG0 hG1
      (hC 0 (Nat.zero_lt_succ T))
      (ih (fun k => c (k + 1)) (fun k hk => hC (k + 1) (Nat.succ_lt_succ hk)))

@[expose] def resolveCumulantRat {n : Nat} (idx : Fin n) (source : GvfCumulantSource idx.val)
    (zLat : Nat → ℚ) (cExt vPrev : Fin n → ℚ) : ℚ :=
  match source with
  | .external channel => if h : channel < n then cExt ⟨channel, h⟩ else 0
  | .latentCoord coord => zLat coord
  | .composed dep weight =>
      numerical32 weight.value * vPrev ⟨dep.val, Nat.lt_trans dep.isLt idx.isLt⟩

@[expose] def evalDagStepRat {n : Nat} (dag : GvfDag n) (zLat : Nat → ℚ)
    (cExt vPrev : Fin n → ℚ) (idx : Fin n) : ℚ :=
  let spec := dag.get idx
  let gamma := numerical32 spec.gamma.value
  let raw := resolveCumulantRat idx spec.source zLat cExt vPrev
  normalizedBellmanStepRat gamma raw (vPrev idx)

private theorem unitSigned_abs_le_one (x : LatentScalar) :
    |numerical32 x.value| ≤ 1 := by
  have hFin := x.legal.1
  have hLeLo := (numerical32_order Acorn.Poly.unitSigned.lower x.value
    Acorn.Poly.unitSigned.lowerFinite hFin).mpr x.legal.2.1
  have hLeHi := (numerical32_order x.value Acorn.Poly.unitSigned.upper
    hFin Acorn.Poly.unitSigned.upperFinite).mpr x.legal.2.2
  change numerical32 ⟨0xbf800000⟩ ≤ numerical32 x.value at hLeLo
  change numerical32 x.value ≤ numerical32 ⟨0x3f800000⟩ at hLeHi
  rw [negOne32_val.2] at hLeLo
  rw [one32_val.2] at hLeHi
  exact abs_le.mpr ⟨hLeLo, hLeHi⟩

private theorem strictDiscount_bounds_rat (g : StrictDiscount) :
    0 ≤ numerical32 g.value ∧ numerical32 g.value ≤ 1023 / 1024 := by
  have hFin := g.legal.1
  have hLeLo := (numerical32_order strictDiscountRange.lower g.value
    strictDiscountRange.lowerFinite hFin).mpr g.legal.2.1
  have hLeHi := (numerical32_order g.value strictDiscountRange.upper
    hFin strictDiscountRange.upperFinite).mpr g.legal.2.2
  change numerical32 .zero ≤ numerical32 g.value at hLeLo
  change numerical32 g.value ≤ numerical32 ⟨0x3f7fc000⟩ at hLeHi
  rw [zero32_val] at hLeLo
  rw [maxGamma32_val.2] at hLeHi
  exact ⟨hLeLo, hLeHi⟩

private theorem unitProb_bounds_rat (p : UnitProb) :
    0 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 1 := by
  have hFin := p.legal.1
  have hLeLo := (numerical32_order Acorn.Poly.unitInterval.lower p.value
    Acorn.Poly.unitInterval.lowerFinite hFin).mpr p.legal.2.1
  have hLeHi := (numerical32_order p.value Acorn.Poly.unitInterval.upper
    hFin Acorn.Poly.unitInterval.upperFinite).mpr p.legal.2.2
  change numerical32 .zero ≤ numerical32 p.value at hLeLo
  change numerical32 p.value ≤ numerical32 ⟨0x3f800000⟩ at hLeHi
  rw [zero32_val] at hLeLo
  rw [one32_val.2] at hLeHi
  exact ⟨hLeLo, hLeHi⟩

theorem optionEffectiveDiscount_strict_contraction (gamma : StrictDiscount) (cont : UnitProb) :
    let eff := numerical32 gamma.value * numerical32 cont.value
    0 ≤ eff ∧ eff ≤ numerical32 gamma.value ∧ eff ≤ 1023 / 1024 ∧ eff < 1 := by
  have hG := strictDiscount_bounds_rat gamma
  have hC := unitProb_bounds_rat cont
  have hEffLeG : numerical32 gamma.value * numerical32 cont.value ≤ numerical32 gamma.value := by
    calc
      numerical32 gamma.value * numerical32 cont.value
          ≤ numerical32 gamma.value * 1 := mul_le_mul_of_nonneg_left hC.2 hG.1
      _ = numerical32 gamma.value := mul_one _
  have hEffLeMax : numerical32 gamma.value * numerical32 cont.value ≤ 1023 / 1024 :=
    le_trans hEffLeG hG.2
  exact ⟨mul_nonneg hG.1 hC.1, hEffLeG, hEffLeMax, lt_of_le_of_lt hEffLeMax (by norm_num)⟩

theorem optionOutcomeTarget_preserves_scale (gamma : StrictDiscount) (cont : UnitProb)
    {zNext zPred : ℚ} (hNext : |zNext| ≤ 1) (hPred : |zPred| ≤ 1) :
    |normalizedBellmanStepRat (numerical32 gamma.value * numerical32 cont.value)
      zNext zPred| ≤ 1 := by
  have hEff := optionEffectiveDiscount_strict_contraction gamma cont
  exact normalizedBellmanStepRat_preserves_scale hEff.1 (le_of_lt hEff.2.2.2) hNext hPred

theorem latentModel_step_terminal_cuts_option_trace {cfg : ModelConfig}
    (state : LatentModelState cfg) (input : ModelTransitionInput cfg)
    (opt : Fin cfg.optionCount) (hTerm : input.optionContinuations.get opt = zeroUnit)
    (coord : Fin cfg.latentDim) :
    ((((LatentActionModel.step state input).options.get opt).slices.get input.action).trace.get
      coord) = zeroTrace :=
  step_option_terminal_cuts_trace state input opt hTerm coord

theorem compositionalDag_scale_preserved {n : Nat} (dag : GvfDag n)
    (zLat : Nat → ℚ) (cExt vPrev : Fin n → ℚ)
    (hZ : ∀ k, |zLat k| ≤ 1) (hExt : ∀ i, |cExt i| ≤ 1) (hPrev : ∀ i, |vPrev i| ≤ 1)
    (idx : Fin n) :
    |evalDagStepRat dag zLat cExt vPrev idx| ≤ 1 := by
  unfold evalDagStepRat
  have hG := strictDiscount_bounds_rat (dag.get idx).gamma
  refine normalizedBellmanStepRat_preserves_scale hG.1 (le_trans hG.2 (by norm_num)) ?_ (hPrev idx)
  cases hSrc : (dag.get idx).source with
  | external channel =>
    dsimp only [resolveCumulantRat]
    split
    · rename_i hIn
      exact hExt ⟨channel, hIn⟩
    · simp
  | latentCoord coord =>
    exact hZ coord
  | composed dep weight =>
    dsimp only [resolveCumulantRat]
    rw [rat_abs_mul]
    have hW := unitSigned_abs_le_one weight
    have hD := hPrev ⟨dep.val, Nat.lt_trans dep.isLt idx.isLt⟩
    calc
      |numerical32 weight.value| * |vPrev ⟨dep.val, Nat.lt_trans dep.isLt idx.isLt⟩|
          ≤ 1 * 1 := mul_le_mul hW hD (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem executedGvf_scale_bounded (gamma : StrictDiscount)
    (rawCumulant nextPred : LatentScalar) :
    Acorn.Poly.unitSigned.Contains (scaleCumulant gamma rawCumulant).value ∧
      Acorn.Poly.unitSigned.Contains (normalizedGvfTarget gamma rawCumulant nextPred).value :=
  ⟨(scaleCumulant gamma rawCumulant).legal,
    (normalizedGvfTarget gamma rawCumulant nextPred).legal⟩

theorem amortizedPlanner_choose_legal {cfg : PlannerConfig} (state : PlannerState cfg)
    (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    allowed[AmortizedPlanner.choose state z allowed hNonempty] = true :=
  choose_legal state z allowed hNonempty

theorem amortizedPlanner_plansEveryStep_exact {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    (learnAndPlan state input).2.backupsExecuted = cfg.planBudget ∧
      (learnAndPlan state input).1.queries.readCursor.val =
        (state.queries.readCursor.val + cfg.planBudget) % cfg.queryCapacity ∧
      (learnAndPlan state input).1.totalBackups = state.totalBackups + cfg.planBudget.toUInt64 ∧
      (0 < cfg.planBudget →
        PlannerUpdateKind.planBackup ∈ (learnAndPlan state input).2.updates) :=
  ⟨learnAndPlan_backupsExecuted state input,
   learnAndPlan_readCursor_advances state input,
   learnAndPlan_totalBackups state input,
   fun hPos => AmortizedPlanner.plansEveryStep hPos state input⟩

@[expose] def toOneStreamUpdate : PlannerUpdateKind → OneStream.Update
  | .learnCurrent => .learn (.stream 0)
  | .planBackup => .plan

theorem plannerUpdates_no_reset {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    OneStream.Update.reset ∉ ((learnAndPlan state input).2.updates.map toOneStreamUpdate) := by
  rw [learnAndPlan_updates]
  intro hMem
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate] at hMem
  rcases hMem with hEq | ⟨_, hEq⟩
  · exact OneStream.Update.noConfusion hEq
  · exact OneStream.Update.noConfusion hEq

theorem plannerUpdates_learns_on_arrival {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) (d : OneStream.Datum)
    (hMem : OneStream.Update.learn d ∈
      ((learnAndPlan state input).2.updates.map toOneStreamUpdate)) :
    d = .stream 0 := by
  rw [learnAndPlan_updates] at hMem
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate] at hMem
  rcases hMem with hEq | ⟨_, hEq⟩
  · exact OneStream.Update.learn.inj hEq
  · exact OneStream.Update.noConfusion hEq

theorem plannerUpdates_learns_every_step {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    OneStream.Update.learn (.stream 0) ∈
      ((learnAndPlan state input).2.updates.map toOneStreamUpdate) := by
  rw [learnAndPlan_updates]
  exact List.mem_cons_self

theorem plannerUpdates_plans_every_step {cfg : PlannerConfig} (hPos : 0 < cfg.planBudget)
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    OneStream.Update.plan ∈ ((learnAndPlan state input).2.updates.map toOneStreamUpdate) := by
  rw [learnAndPlan_updates]
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate]
  exact Or.inr ⟨Nat.ne_of_gt hPos, trivial⟩

theorem plannerUpdates_length {cfg : PlannerConfig}
    (state : PlannerState cfg) (input : ModelTransitionInput cfg.model) :
    ((learnAndPlan state input).2.updates.map toOneStreamUpdate).length = cfg.planBudget + 1 := by
  rw [learnAndPlan_updates]
  simp

@[expose] def coupledPlannerAgent (W : WorldInterface.World) (cfg : PlannerConfig)
    (mkInput : PlannerState cfg → W.Obs × Rat → ModelTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := PlannerState cfg
  initial := PlannerState.initial cfg
  act state pair :=
    let inp := mkInput state pair
    let res := learnAndPlan state inp
    (decodeAct inp.action, res.1)

@[expose] noncomputable def learnAndPlanActualWork {cfg : PlannerConfig}
    (κ : CostsOf PlannerSite) (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) : Nat :=
  Classical.choose ((learnAndPlanCosted state input).single κ)

theorem learnAndPlanActualWork_spec {cfg : PlannerConfig}
    (κ : CostsOf PlannerSite) (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    (learnAndPlanCosted state input).work κ (learnAndPlanActualWork κ state input) :=
  (Classical.choose_spec ((learnAndPlanCosted state input).single κ)).1

theorem learnAndPlanActualWork_le_bound {cfg : PlannerConfig}
    (κ : CostsOf PlannerSite) (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) :
    learnAndPlanActualWork κ state input ≤ learnAndPlanWorkBound cfg κ :=
  learnAndPlanCosted_within state input κ _ (learnAndPlanActualWork_spec κ state input)

@[expose] noncomputable def coupledPlannerLearner (W : WorldInterface.World) (cfg : PlannerConfig)
    (mkInput : PlannerState cfg → W.Obs × Rat → ModelTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    OneStream.Learner :=
  OneStream.learner W (coupledPlannerAgent W cfg mkInput decodeAct)
    (fun state pair => ((learnAndPlan state (mkInput state pair)).2.updates.map toOneStreamUpdate))
    (fun state pair => learnAndPlanActualWork (fun _ => 1) state (mkInput state pair))
    id

theorem coupledPlanner_oneStream_clauses (W : WorldInterface.World) (cfg : PlannerConfig)
    (mkInput : PlannerState cfg → W.Obs × Rat → ModelTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    let L := coupledPlannerLearner W cfg mkInput decodeAct
    OneStream.learnsOnArrival.holds L ∧
      OneStream.boundedWork.holds L ∧
      OneStream.learnsEveryStep.holds L ∧
      OneStream.plansEveryStep.holds L ∧
      OneStream.neverResetsItself.holds L ∧
      OneStream.keepsItsMemory.holds L ∧
      OneStream.resumesWhereStopped.holds L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ m _ d hMem
    exact plannerUpdates_learns_on_arrival m _ d hMem
  · refine ⟨max (learnAndPlanWorkBound cfg (fun _ => 1)) (cfg.planBudget + 1), ?_⟩
    intro ins t s m _
    have hWork : learnAndPlanActualWork (fun _ => 1) (cfg := cfg) m
        (mkInput m ((coupledPlannerLearner W cfg mkInput decodeAct).given s m (ins t))) ≤
        learnAndPlanWorkBound cfg (fun _ => 1) :=
      learnAndPlanActualWork_le_bound (fun _ => 1) m _
    have hLen : ((learnAndPlan (cfg := cfg) m
        (mkInput m ((coupledPlannerLearner W cfg mkInput decodeAct).given s m
          (ins t)))).2.updates.map toOneStreamUpdate).length = cfg.planBudget + 1 :=
      plannerUpdates_length m _
    refine ⟨le_trans hWork (le_max_left _ _), ?_⟩
    exact le_trans (le_of_eq hLen) (le_max_right _ _)
  · intro _ _ _ _ m _
    exact ⟨.stream 0, plannerUpdates_learns_every_step m _⟩
  · intro hExists _ _ _ m _
    by_cases hPos : 0 < cfg.planBudget
    · exact plannerUpdates_plans_every_step hPos m _
    · exfalso
      have hZero : cfg.planBudget = 0 := by omega
      obtain ⟨ins0, t0, s0, m0, _, hMem⟩ := hExists
      have hUpd : (learnAndPlan (cfg := cfg) m0
          (mkInput m0 ((coupledPlannerLearner W cfg mkInput decodeAct).given s0 m0
            (ins0 t0)))).2.updates =
          .learnCurrent :: List.replicate cfg.planBudget .planBackup :=
        learnAndPlan_updates m0 _
      have hMem' : OneStream.Update.plan ∈
          ((learnAndPlan (cfg := cfg) m0
            (mkInput m0 ((coupledPlannerLearner W cfg mkInput decodeAct).given s0 m0
              (ins0 t0)))).2.updates.map toOneStreamUpdate) := hMem
      rw [hUpd, hZero] at hMem'
      simp [toOneStreamUpdate] at hMem'
  · intro _ _ _ m _
    exact plannerUpdates_no_reset m _
  · intro _ _ _ _ _
    rfl
  · intro _ _ _ _ _
    rfl

theorem planBackupsWorkBound_linear (budget d : Nat) :
    planBackupsWorkBound budget d (fun _ => 1) =
      budget * (21 * d + 27) + 2 := by
  simp only [planBackupsWorkBound, singleBackupWork, transitionPredictWork, linearEvalWork,
    linearUpdateWork, affineWideWork, dotProductWideWork, Library.work, Library.control,
    Library.passes]
  ring

theorem planBackupsWork_within_linear {cfg : PlannerConfig} (state : PlannerState cfg) :
    (runBackupsCosted cfg.planBudget state).Within (fun _ => 1)
      (cfg.planBudget * (21 * cfg.model.latentDim + 27) + 2) := by
  rw [← planBackupsWorkBound_linear cfg.planBudget cfg.model.latentDim]
  exact runBackupsCosted_within cfg.planBudget state (fun _ => 1)

theorem microduckAdapter_injective_certified (r1 r2 : Microduck.Reading)
    (hFit1 : r1.StampsFit) (hFit2 : r2.StampsFit)
    (h : microduckAdapter r1 = microduckAdapter r2) : r1 = r2 :=
  microduckAdapter_injective r1 r2 hFit1 hFit2 h

theorem microduckBoundedAdapter_injective_certified :
    Function.Injective microduckBoundedAdapter :=
  fun r1 r2 h => microduckBoundedAdapter_injective r1 r2 h

theorem microduckAdapterWithReward_injective_certified (r1 r2 : Microduck.Reading)
    (rew1 rew2 : Binary32) (hFit1 : r1.StampsFit) (hFit2 : r2.StampsFit)
    (h : microduckAdapterWithReward r1 rew1 = microduckAdapterWithReward r2 rew2) :
    r1 = r2 ∧ rew1 = rew2 :=
  microduckAdapterWithReward_injective r1 r2 rew1 rew2 hFit1 hFit2 h

theorem microduckAction_bijection_certified :
    (∀ action : Microduck.Action,
      microduckActionFromPoly (microduckActionToPoly action) = action) ∧
      (∀ action : Acorn.Poly.PolyAction microduckPolyInterface,
        microduckActionToPoly (microduckActionFromPoly action) = action) :=
  ⟨microduckAction_roundtrip, microduckAction_poly_roundtrip⟩

theorem microduckAdapter_nonBlind_all_fields (r1 r2 : Microduck.Reading) :
    ((∃ i : Fin 15, r1.state.joints[i] ≠ r2.state.joints[i]) →
      microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.speeds ≠ r2.state.speeds → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    ((∃ i : Fin 3, r1.state.gravity[i] ≠ r2.state.gravity[i]) →
      microduckAdapter r1 ≠ microduckAdapter r2) ∧
    ((∃ i : Fin 3, r1.state.gyro[i] ≠ r2.state.gyro[i]) →
      microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.height ≠ r2.state.height → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.policy ≠ r2.state.policy → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.fallen ≠ r2.state.fallen → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.limp ≠ r2.state.limp → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.gain ≠ r2.state.gain → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.limits ≠ r2.state.limits → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.depth.isSome ≠ r2.depth.isSome → microduckAdapter r1 ≠ microduckAdapter r2) ∧
    ((∃ (d1 d2 : Microduck.Depth) (i : Fin 64), r1.depth = some d1 ∧ r2.depth = some d2 ∧
      d1.cells[i].distance ≠ d2.cells[i].distance) →
      microduckAdapter r1 ≠ microduckAdapter r2) ∧
    ((∃ (d1 d2 : Microduck.Depth) (i : Fin 64), r1.depth = some d1 ∧ r2.depth = some d2 ∧
      d1.cells[i].status ≠ d2.cells[i].status) →
      microduckAdapter r1 ≠ microduckAdapter r2) ∧
    (r1.state.taken.FitsU64 → r2.state.taken.FitsU64 → r1.state.taken ≠ r2.state.taken →
      microduckAdapter r1 ≠ microduckAdapter r2) ∧
    ((∃ d1 d2 : Microduck.Depth, r1.depth = some d1 ∧ r2.depth = some d2 ∧
      d1.taken.FitsU64 ∧ d2.taken.FitsU64 ∧ d1.taken ≠ d2.taken) →
      microduckAdapter r1 ≠ microduckAdapter r2) :=
  ⟨fun ⟨i, h⟩ => microduckAdapter_distinguishes_joint r1 r2 i h,
   microduckAdapter_distinguishes_speeds r1 r2,
   fun ⟨i, h⟩ => microduckAdapter_distinguishes_gravity r1 r2 i h,
   fun ⟨i, h⟩ => microduckAdapter_distinguishes_gyro r1 r2 i h,
   microduckAdapter_distinguishes_height r1 r2,
   microduckAdapter_distinguishes_policy r1 r2,
   microduckAdapter_distinguishes_fallen r1 r2,
   microduckAdapter_distinguishes_limp r1 r2,
   microduckAdapter_distinguishes_gain r1 r2,
   microduckAdapter_distinguishes_limits r1 r2,
   microduckAdapter_distinguishes_depth_presence r1 r2,
   fun ⟨d1, d2, i, hd1, hd2, h⟩ =>
     microduckAdapter_distinguishes_depth_distance r1 r2 d1 d2 hd1 hd2 i h,
   fun ⟨d1, d2, i, hd1, hd2, h⟩ =>
     microduckAdapter_distinguishes_depth_status r1 r2 d1 d2 hd1 hd2 i h,
   microduckAdapter_distinguishes_state_stamp r1 r2,
   fun ⟨d1, d2, hd1, hd2, hf1, hf2, h⟩ =>
     microduckAdapter_distinguishes_depth_stamp r1 r2 d1 d2 hd1 hd2 hf1 hf2 h⟩

theorem latentModelStateFormat_certified (cfg : ModelConfig) :
    (latentModelStateFormat cfg).Exact ∧
      (∀ (state : LatentModelState cfg) (suffix : List UInt8),
        (latentModelStateFormat cfg).decode
          ((latentModelStateFormat cfg).encode state ++ suffix) = some (state, suffix)) ∧
      (∀ (bytes : List UInt8) (state : LatentModelState cfg) (rest : List UInt8),
        (latentModelStateFormat cfg).decode bytes = some (state, rest) →
          bytes = (latentModelStateFormat cfg).encode state ++ rest) ∧
      (∀ state : LatentModelState cfg,
        ((latentModelStateFormat cfg).encode state).length ≤
          (latentModelStateFormat_boundedExact cfg).bounds.maxBytes) :=
  let be := latentModelStateFormat_boundedExact cfg
  ⟨be.exact, be.exact.lawful, be.exact.canonical, be.encodedBounded⟩

theorem plannerStateFormat_certified (cfg : PlannerConfig) :
    (plannerStateFormat cfg).Exact ∧
      (∀ (state : PlannerState cfg) (suffix : List UInt8),
        (plannerStateFormat cfg).decode
          ((plannerStateFormat cfg).encode state ++ suffix) = some (state, suffix)) ∧
      (∀ (bytes : List UInt8) (state : PlannerState cfg) (rest : List UInt8),
        (plannerStateFormat cfg).decode bytes = some (state, rest) →
          bytes = (plannerStateFormat cfg).encode state ++ rest) ∧
      (∀ state : PlannerState cfg,
        ((plannerStateFormat cfg).encode state).length ≤
          (plannerStateFormat_boundedExact cfg).bounds.maxBytes) :=
  let be := plannerStateFormat_boundedExact cfg
  ⟨be.exact, be.exact.lawful, be.exact.canonical, be.encodedBounded⟩

theorem amortizedPlanner_plans_while_option_active {cfg : PlannerConfig}
    (hPos : 0 < cfg.planBudget) (state : PlannerState cfg)
    (input : ModelTransitionInput cfg.model) (opt : Nat)
    (_hActive : state.model.track = .executing opt ∨ state.model.track = .following opt) :
    (learnAndPlan state input).2.backupsExecuted = cfg.planBudget ∧
      OneStream.Update.plan ∈ ((learnAndPlan state input).2.updates.map toOneStreamUpdate) :=
  ⟨learnAndPlan_backupsExecuted state input, plannerUpdates_plans_every_step hPos state input⟩

theorem latentModelState_encode_injective (cfg : ModelConfig) :
    Function.Injective (latentModelStateFormat cfg).encode := by
  intro s1 s2 hEq
  have h1 := (latentModelStateFormat_boundedExact cfg).exact.lawful s1 []
  have h2 := (latentModelStateFormat_boundedExact cfg).exact.lawful s2 []
  rw [hEq] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).1

theorem plannerState_encode_injective (cfg : PlannerConfig) :
    Function.Injective (plannerStateFormat cfg).encode := by
  intro s1 s2 hEq
  have h1 := (plannerStateFormat_boundedExact cfg).exact.lawful s1 []
  have h2 := (plannerStateFormat_boundedExact cfg).exact.lawful s2 []
  rw [hEq] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).1

theorem plannerStateEnvelope_certified (cfg : PlannerConfig) (spec : EnvelopeSpec)
    (hFits : (plannerStateFormat_boundedExact cfg).bounds.maxBytes ≤ spec.maxPayloadBytes) :
    (taggedFormat spec (plannerStateFormat cfg)).Exact ∧
      (∀ state : PlannerState cfg,
        decodeEnvelopeExact spec (plannerStateFormat cfg)
          (encodeEnvelope spec (plannerStateFormat cfg) state) = .ok state) ∧
      (∀ (bytes : List UInt8) (state : PlannerState cfg),
        decodeEnvelopeExact spec (plannerStateFormat cfg) bytes = .ok state →
          bytes = encodeEnvelope spec (plannerStateFormat cfg) state) :=
  let be := plannerStateFormat_boundedExact cfg
  ⟨taggedFormat_exact spec be hFits,
   fun state => decodeEnvelopeExact_roundtrip spec be hFits state,
   fun bytes state hDec => decodeEnvelopeExact_canonical spec be hFits bytes state hDec⟩

end AcornVerif.V2.ModelPlanWorlds
