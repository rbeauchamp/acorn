module

public import AcornVerif.CurrentLearnerStep
public import AcornVerif.CurrentPortable
public import AcornVerif.CurrentFirstChoice
public import AcornVerif.CurrentFrameSize
public import AcornVerif.CurrentOnePlace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AcornVerif.CurrentMultiStep

open Acorn Acorn.Features Acorn.Handcrafted
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentIntervals
open AcornVerif.CurrentExponential AcornVerif.CurrentReduction AcornVerif.CurrentSeries
open AcornVerif.CurrentPortable AcornVerif.CurrentBackupBounds AcornVerif.CurrentPrediction
open AcornVerif.CurrentLearner AcornVerif.CurrentPreReward AcornVerif.CurrentControl
open AcornVerif.CurrentCreditHorizon AcornVerif.CurrentExplorer AcornVerif.CurrentFirstCredit
open AcornVerif.CurrentFirstChoice AcornVerif.CurrentFrameSize AcornVerif.CurrentLearnerStep
open AcornVerif.CurrentGridWorld AcornVerif.CurrentOnePlace

section WeightEvolution

def ulpHalf (limit : Int) : ℚ :=
  (2 : ℚ) ^ (max (limit - 24) (-149)) / 2

theorem ulpHalf_nonneg (limit : Int) : 0 ≤ ulpHalf limit := by
  unfold ulpHalf
  positivity

def exactWeightDelta (delta z zDelta vDelta : ℚ) : ℚ :=
  delta * z - zDelta * vDelta

theorem weight_project_unclipped (rule : ValueRule) (raw : Binary32) (hFin : raw.Finite)
    (hLo : numerical32 rule.domain.range.lower ≤ numerical32 raw)
    (hHi : numerical32 raw ≤ numerical32 rule.domain.range.upper) :
    (Weight.project rule raw).value = raw ∧
      (!(Weight.project rule raw).value.numericallyEqual raw) = false := by
  have hCont : rule.domain.range.Contains raw :=
    ⟨hFin, key_le rule.domain.range.lowerFinite hFin hLo,
      key_le hFin rule.domain.range.upperFinite hHi⟩
  have hEq : (Weight.project rule raw).value = raw := by
    rw [Weight.project_eq]
    exact rule.domain.symmetric_project_identity raw hCont
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hNotNan : raw.isNaN = false := Binary32.finite_not_nan raw hFin
  have hNumEq : raw.numericallyEqual raw = true := by
    simp only [Binary32.numericallyEqual, hNotNan, Bool.not_false,
      Bool.and_self, beq_self_eq_true, Bool.true_or]
  rw [hNumEq]
  rfl

theorem firstLoopElement_weight_approx {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (idx : FeatIdx dim) (delta vDelta decay : Binary32)
    (limit : Int) (hLim : limit ≤ 33)
    (hDelta : delta.Finite) (hVDelta : vDelta.Finite)
    (hZ : (st.transient.z.get idx).value.Finite)
    (hZD : (st.transient.zDelta.get idx).value.Finite)
    (hProd1 : |numerical32 delta * numerical32 (st.transient.z.get idx).value| <
      (2 : ℚ) ^ limit)
    (hProd2 : |numerical32 (st.transient.zDelta.get idx).value * numerical32 vDelta| <
      (2 : ℚ) ^ limit)
    (hSub : |exactWeightDelta (numerical32 delta) (numerical32 (st.transient.z.get idx).value)
        (numerical32 (st.transient.zDelta.get idx).value) (numerical32 vDelta)| +
      2 * ulpHalf limit < (2 : ℚ) ^ limit)
    (hRaw : |numerical32 (st.weights.get idx).value +
        exactWeightDelta (numerical32 delta) (numerical32 (st.transient.z.get idx).value)
          (numerical32 (st.transient.zDelta.get idx).value) (numerical32 vDelta)| +
      3 * ulpHalf limit < (2 : ℚ) ^ limit)
    (hDomLo : numerical32 cfg.rule.domain.range.lower ≤
      numerical32 (st.weights.get idx).value +
        exactWeightDelta (numerical32 delta) (numerical32 (st.transient.z.get idx).value)
          (numerical32 (st.transient.zDelta.get idx).value) (numerical32 vDelta) -
      4 * ulpHalf limit)
    (hDomHi : numerical32 (st.weights.get idx).value +
        exactWeightDelta (numerical32 delta) (numerical32 (st.transient.z.get idx).value)
          (numerical32 (st.transient.zDelta.get idx).value) (numerical32 vDelta) +
      4 * ulpHalf limit ≤ numerical32 cfg.rule.domain.range.upper) :
    let elem := (st.firstLoopElement idx delta vDelta decay).1
    let exactD := exactWeightDelta (numerical32 delta)
      (numerical32 (st.transient.z.get idx).value)
      (numerical32 (st.transient.zDelta.get idx).value) (numerical32 vDelta)
    let dw := (delta.mul (st.transient.z.get idx).value).sub
      ((st.transient.zDelta.get idx).value.mul vDelta)
    let raw := (st.weights.get idx).value.add dw
    dw.Finite ∧ raw.Finite ∧
      |numerical32 dw - exactD| ≤ 3 * ulpHalf limit ∧
      (elem.weights.get idx).value = raw ∧
      (!(Weight.project cfg.rule raw).value.numericallyEqual raw) = false ∧
      |numerical32 (elem.weights.get idx).value -
        (numerical32 (st.weights.get idx).value + exactD)| ≤ 4 * ulpHalf limit := by
  dsimp only
  set z := (st.transient.z.get idx).value
  set zd := (st.transient.zDelta.get idx).value
  set w := (st.weights.get idx).value
  set exactD := exactWeightDelta (numerical32 delta) (numerical32 z)
    (numerical32 zd) (numerical32 vDelta)
  have hW : w.Finite := (weight_numerical_bound cfg.rule (st.weights.get idx)).1
  have hP1 := binary32_mul_strict_error delta z hDelta hZ limit hLim hProd1
  have hP2 := binary32_mul_strict_error zd vDelta hZD hVDelta limit hLim hProd2
  have hDiffBound : |numerical32 (delta.mul z) - numerical32 (zd.mul vDelta)| <
      (2 : ℚ) ^ limit := by
    have hEq : numerical32 (delta.mul z) - numerical32 (zd.mul vDelta) =
        exactD + ((numerical32 (delta.mul z) - numerical32 delta * numerical32 z) -
          (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta)) := by
      unfold exactD exactWeightDelta; ring
    have hTri1 := abs_add_le exactD
      ((numerical32 (delta.mul z) - numerical32 delta * numerical32 z) -
        (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta))
    have hTri2 := abs_sub (numerical32 (delta.mul z) - numerical32 delta * numerical32 z)
      (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta)
    rw [← hEq] at hTri1
    unfold ulpHalf at hSub
    linarith [hP1.2, hP2.2]
  have hDw := binary32_sub_strict_error (delta.mul z) (zd.mul vDelta) hP1.1 hP2.1
    limit hLim hDiffBound
  set dw := (delta.mul z).sub (zd.mul vDelta)
  have hDwErr : |numerical32 dw - exactD| ≤ 3 * ulpHalf limit := by
    have hEq : numerical32 dw - exactD =
        (numerical32 dw - (numerical32 (delta.mul z) - numerical32 (zd.mul vDelta))) +
        ((numerical32 (delta.mul z) - numerical32 delta * numerical32 z) -
          (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta)) := by
      unfold exactD exactWeightDelta; ring
    have hTri1 := abs_add_le
      (numerical32 dw - (numerical32 (delta.mul z) - numerical32 (zd.mul vDelta)))
      ((numerical32 (delta.mul z) - numerical32 delta * numerical32 z) -
        (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta))
    have hTri2 := abs_sub (numerical32 (delta.mul z) - numerical32 delta * numerical32 z)
      (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta)
    rw [← hEq] at hTri1
    unfold ulpHalf
    linarith [hDw.2, hP1.2, hP2.2]
  have hSumBound : |numerical32 w + numerical32 dw| < (2 : ℚ) ^ limit := by
    have hEq : numerical32 w + numerical32 dw =
        (numerical32 w + exactD) + (numerical32 dw - exactD) := by ring
    have hTri := abs_add_le (numerical32 w + exactD) (numerical32 dw - exactD)
    rw [← hEq] at hTri
    linarith [hDwErr, hRaw]
  have hRawOp := binary32_add_finite_strict_error w dw hW hDw.1 limit hLim hSumBound
  set raw := w.add dw
  have hRawErr : |numerical32 raw - (numerical32 w + exactD)| ≤ 4 * ulpHalf limit := by
    have hEq : numerical32 raw - (numerical32 w + exactD) =
        (numerical32 raw - (numerical32 w + numerical32 dw)) + (numerical32 dw - exactD) := by
      ring
    have hTri := abs_add_le (numerical32 raw - (numerical32 w + numerical32 dw))
      (numerical32 dw - exactD)
    rw [← hEq] at hTri
    unfold ulpHalf at hDwErr ⊢
    linarith [hRawOp.2]
  have hSides := abs_le.mp hRawErr
  have hUnclip := weight_project_unclipped cfg.rule raw hRawOp.1
    (by linarith [hSides.1, hDomLo]) (by linarith [hSides.2, hDomHi])
  have hElemW : ((st.firstLoopElement idx delta vDelta decay).1.weights.get idx).value = raw := by
    simpa only [NumericState.firstLoopElement, vector_get, Vector.getElem_set_self, z, zd, w,
      dw, raw] using hUnclip.1
  refine ⟨hDw.1, hRawOp.1, hDwErr, hElemW, hUnclip.2, ?_⟩
  rw [hElemW]
  exact hRawErr

theorem numericStep_ineligible_persists {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hCore : CoreInv st)
    (hUnique : st.transient.eligible.toList.Nodup)
    (features : SwiftTd.ActiveSet dim) (reward : Binary32)
    (idx : FeatIdx dim) (hOut : idx ∉ st.transient.eligible) :
    (st.step cfg features reward).1.weights.get idx = st.weights.get idx :=
  (numericStep_pointwise st hCore hUnique features reward).2.2.2.2.2.1 idx hOut

theorem controllerStep_ineligible_persists {cfg : Acorn.Config} {dim : Dimension}
    {actions : Nat} (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32)
    (row : Features.Action actions) (idx : FeatIdx dim)
    (hOut : idx ∉ (controller.learners.get row).state.transient.eligible) :
    (((controller.step features action reward).1.learners.get row).state.weights.get idx) =
      (controller.learners.get row).state.weights.get idx :=
  ((controllerStep_pointwise controller hRestart features action reward).2.2.2 row).2.2.1 idx hOut

theorem controller_fold_ineligible_persists {cfg : Acorn.Config} {dim : Dimension}
    {actions : Nat} (row : Features.Action actions) (idx : FeatIdx dim) :
    ∀ (steps : List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32))
      (controller : Features.Controller cfg dim actions),
      controller.restartPending = false →
      idx ∉ (controller.learners.get row).state.transient.eligible →
      (∀ s ∈ steps, ¬(s.2.1 = row ∧ idx ∈ s.1.indices)) →
      let final := steps.foldl (fun c s => (c.step s.1 s.2.1 s.2.2).1) controller
      final.restartPending = false ∧
        idx ∉ (final.learners.get row).state.transient.eligible ∧
        (final.learners.get row).state.weights.get idx =
          (controller.learners.get row).state.weights.get idx := by
  intro steps
  induction steps with
  | nil =>
    intro c hR hOut _
    exact ⟨hR, hOut, rfl⟩
  | cons s rest ih =>
    intro c hR hOut hNoLay
    have hPw := controllerStep_pointwise c hR s.1 s.2.1 s.2.2
    have hRow := hPw.2.2.2 row
    have hNotHere := hNoLay s List.mem_cons_self
    have hOut' : idx ∉ ((c.step s.1 s.2.1 s.2.2).1.learners.get row).state.transient.eligible := by
      intro hIn
      rcases (hRow.2.1 idx).mp hIn with ⟨hWas, _⟩ | hLaid
      · exact hOut hWas
      · exact hNotHere hLaid
    have hW' := hRow.2.2.1 idx hOut
    have hRest := ih (c.step s.1 s.2.1 s.2.2).1 hPw.2.1 hOut'
      (fun t ht => hNoLay t (List.mem_cons_of_mem _ ht))
    refine ⟨hRest.1, hRest.2.1, hRest.2.2.trans hW'⟩

def controllerFold {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (steps : List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32)) :
    Features.Controller cfg dim actions :=
  steps.foldl (fun c s => (c.step s.1 s.2.1 s.2.2).1) controller

def stepDeltaExact {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32)
    (row : Features.Action actions) (idx : FeatIdx dim) : ℚ :=
  let v := (controller.predictAll features).get action
  let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
  let st := (controller.learners.get row).state
  if idx ∈ st.transient.eligible then
    exactWeightDelta (numerical32 delta) (numerical32 (st.transient.z.get idx).value)
      (numerical32 (st.transient.zDelta.get idx).value) (numerical32 controller.vDelta)
  else 0

def stepActiveCount {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (row : Features.Action actions) (idx : FeatIdx dim) : Nat :=
  if idx ∈ (controller.learners.get row).state.transient.eligible then 1 else 0

def MultiStepWeightTrace {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (limit : Int) (row : Features.Action actions) (idx : FeatIdx dim) :
    Features.Controller cfg dim actions →
    List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32) → ℚ × Nat → Prop
  | _, [], (accDelta, accActive) => accDelta = 0 ∧ accActive = 0
  | c, s :: rest, (accDelta, accActive) =>
    let next := (c.step s.1 s.2.1 s.2.2).1
    let dHere := stepDeltaExact c s.1 s.2.1 s.2.2 row idx
    let aHere := stepActiveCount c row idx
    c.restartPending = false ∧
    (idx ∈ (c.learners.get row).state.transient.eligible →
      |numerical32 ((next.learners.get row).state.weights.get idx).value -
        (numerical32 ((c.learners.get row).state.weights.get idx).value + dHere)| ≤
        4 * ulpHalf limit) ∧
    ∃ dRest aRest,
      accDelta = dHere + dRest ∧ accActive = aHere + aRest ∧
      MultiStepWeightTrace limit row idx next rest (dRest, aRest)

theorem controller_multiStep_weight {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (limit : Int) (row : Features.Action actions) (idx : FeatIdx dim) :
    ∀ (steps : List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32))
      (controller : Features.Controller cfg dim actions) (totalDelta : ℚ) (activeSteps : Nat),
      MultiStepWeightTrace limit row idx controller steps (totalDelta, activeSteps) →
      |numerical32 (((controllerFold controller steps).learners.get row).state.weights.get
          idx).value -
        (numerical32 ((controller.learners.get row).state.weights.get idx).value +
          totalDelta)| ≤
        4 * (activeSteps : ℚ) * ulpHalf limit := by
  intro steps
  induction steps with
  | nil =>
    intro c d a ⟨hd, ha⟩
    subst hd; subst ha
    simp [controllerFold]
  | cons s rest ih =>
    intro c d a ⟨hR, hStep, dRest, aRest, hdEq, haEq, hRest⟩
    have hNext := ih (c.step s.1 s.2.1 s.2.2).1 dRest aRest hRest
    have hHere : |numerical32 (((c.step s.1 s.2.1 s.2.2).1.learners.get row).state.weights.get
          idx).value -
        (numerical32 ((c.learners.get row).state.weights.get idx).value +
          stepDeltaExact c s.1 s.2.1 s.2.2 row idx)| ≤
        4 * (stepActiveCount c row idx : ℚ) * ulpHalf limit := by
      by_cases hMem : idx ∈ (c.learners.get row).state.transient.eligible
      · have hA : stepActiveCount c row idx = 1 := ite_eq_left hMem
        rw [hA]
        simpa only [Nat.cast_one, mul_one] using hStep hMem
      · have hA : stepActiveCount c row idx = 0 := ite_eq_right hMem
        have hD : stepDeltaExact c s.1 s.2.1 s.2.2 row idx = 0 := ite_eq_right hMem
        have hW := controllerStep_ineligible_persists c hR s.1 s.2.1 s.2.2 row idx hMem
        rw [hA, hD, hW]
        simp
    have hFold : controllerFold c (s :: rest) =
        controllerFold (c.step s.1 s.2.1 s.2.2).1 rest := rfl
    rw [hFold, hdEq, haEq]
    have hSplit :
        numerical32 (((controllerFold (c.step s.1 s.2.1 s.2.2).1 rest).learners.get
            row).state.weights.get idx).value -
          (numerical32 ((c.learners.get row).state.weights.get idx).value +
            (stepDeltaExact c s.1 s.2.1 s.2.2 row idx + dRest)) =
        (numerical32 (((controllerFold (c.step s.1 s.2.1 s.2.2).1 rest).learners.get
            row).state.weights.get idx).value -
          (numerical32 (((c.step s.1 s.2.1 s.2.2).1.learners.get row).state.weights.get
            idx).value + dRest)) +
        (numerical32 (((c.step s.1 s.2.1 s.2.2).1.learners.get row).state.weights.get
            idx).value -
          (numerical32 ((c.learners.get row).state.weights.get idx).value +
            stepDeltaExact c s.1 s.2.1 s.2.2 row idx)) := by ring
    have hTri := abs_add_le
      (numerical32 (((controllerFold (c.step s.1 s.2.1 s.2.2).1 rest).learners.get
          row).state.weights.get idx).value -
        (numerical32 (((c.step s.1 s.2.1 s.2.2).1.learners.get row).state.weights.get
          idx).value + dRest))
      (numerical32 (((c.step s.1 s.2.1 s.2.2).1.learners.get row).state.weights.get
          idx).value -
        (numerical32 ((c.learners.get row).state.weights.get idx).value +
          stepDeltaExact c s.1 s.2.1 s.2.2 row idx))
    rw [← hSplit] at hTri
    have hCast : ((stepActiveCount c row idx + aRest : Nat) : ℚ) =
        (stepActiveCount c row idx : ℚ) + (aRest : ℚ) := by push_cast; ring
    rw [hCast]
    linarith

end WeightEvolution

section PredictionAndChoice

theorem linearPrediction_approx {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim)
    (wMax : ℚ) (hWMax : 0 ≤ wMax)
    (hWeights : ∀ idx ∈ features.indices, |numerical32 (st.weights.get idx).value| ≤ wMax)
    (limit : Int) (hLim : limit ≤ 33)
    (hCap : (features.indices.length : ℚ) * (wMax + ulpHalf limit) < (2 : ℚ) ^ limit) :
    (st.linearPrediction features).Finite ∧
      |numerical32 (st.linearPrediction features) -
        (features.indices.map fun idx => numerical32 (st.weights.get idx).value).sum| ≤
        (features.indices.length : ℚ) * ulpHalf limit ∧
      |numerical32 (st.linearPrediction features)| ≤
        (features.indices.length : ℚ) * (wMax + ulpHalf limit) := by
  rw [NumericState.linearPrediction_eq_sumFrom]
  let xs := features.indices.map fun idx => (st.weights.get idx).value
  have hXsFin : ∀ x ∈ xs, x.Finite := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    exact (weight_numerical_bound cfg.rule (st.weights.get idx)).1
  have hPref : ∀ p q, xs = p ++ q → p ≠ [] →
      |(p.map numerical32).sum| ≤ (features.indices.length : ℚ) * wMax := by
    intro p q hpq hPNe
    have hMem : ∀ y ∈ p, |numerical32 y| ≤ wMax := by
      intro y hy
      have hyXs : y ∈ xs := hpq ▸ List.mem_append_left _ hy
      obtain ⟨idx, hIdx, rfl⟩ := List.mem_map.mp hyXs
      exact hWeights idx hIdx
    have hPLen : p.length ≤ features.indices.length := by
      have hL := congrArg List.length hpq
      simp only [xs, List.length_map, List.length_append] at hL
      omega
    have hSumAbs : |(p.map numerical32).sum| ≤ (p.length : ℚ) * wMax := by
      clear hpq hPLen q hPNe
      induction p with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hA := hMem a List.mem_cons_self
        have hTl := ih (fun y hy => hMem y (List.mem_cons_of_mem _ hy))
        have hTri := abs_add_le (numerical32 a) (tl.map numerical32).sum
        linarith
    have hLe : (p.length : ℚ) * wMax ≤ (features.indices.length : ℚ) * wMax :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hPLen) hWMax
    exact le_trans hSumAbs hLe
  have hCap' : (features.indices.length : ℚ) * wMax +
      (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) < (2 : ℚ) ^ limit := by
    have hLen : xs.length = features.indices.length := List.length_map ..
    rw [hLen]
    unfold ulpHalf at hCap
    linarith
  have hBound := sumFrom_error_bound xs hXsFin ((features.indices.length : ℚ) * wMax)
    limit hLim hPref hCap'
  have hMapEq : xs.map numerical32 =
      features.indices.map (fun idx => numerical32 (st.weights.get idx).value) := by
    simp [xs, List.map_map]
  have hLenEq : xs.length = features.indices.length := List.length_map ..
  rw [hMapEq, hLenEq] at hBound
  refine ⟨hBound.1, hBound.2, ?_⟩
  have hExactAbs : |(features.indices.map fun idx =>
      numerical32 (st.weights.get idx).value).sum| ≤ (features.indices.length : ℚ) * wMax := by
    by_cases hEmpty : xs = []
    · have hNil : features.indices = [] := by
        simpa only [xs, List.map_eq_nil_iff] using hEmpty
      rw [hNil]
      simp
    · simpa only [hMapEq] using hPref xs [] (by simp) hEmpty
  have hTri := abs_add_le
    (numerical32 (Binary32.sumFrom .zero xs) -
      (features.indices.map fun idx => numerical32 (st.weights.get idx).value).sum)
    (features.indices.map fun idx => numerical32 (st.weights.get idx).value).sum
  rw [sub_add_cancel] at hTri
  unfold ulpHalf
  linarith [hBound.2, hExactAbs]

theorem snapshot_candidates_of_margin {count : Word.Count} (snapshot : PolicySnapshot count)
    (winner : Features.Action count.word.toNat) (limit : Int) (hLim : limit ≤ 33)
    (hFin : ∀ row, (snapshot.values.get row).Finite)
    (hCap : |numerical32 (snapshot.values.get winner) - numerical32 tieWindow| < (2 : ℚ) ^ limit)
    (hGap : ∀ other, other ≠ winner →
      numerical32 (snapshot.values.get other) + numerical32 tieWindow + ulpHalf limit <
        numerical32 (snapshot.values.get winner)) :
    snapshot.candidates = [winner] ∧ ∀ rng, (snapshot.greedy rng).1 = winner := by
  have hTieFin : tieWindow.Finite := small_tie.1
  have hSub := binary32_sub_strict_error (snapshot.values.get winner) tieWindow
    (hFin winner) hTieFin limit hLim hCap
  apply candidates_of_gap snapshot winner (hFin winner)
  intro other hNe
  have hLt : numerical32 (snapshot.values.get other) <
      numerical32 ((snapshot.values.get winner).sub tieWindow) := by
    have hLo := (abs_le.mp hSub.2).1
    have hG := hGap other hNe
    unfold ulpHalf at hG
    linarith
  have hKeyLt := (numerical32_strict_order _ _ (hFin other) hSub.1).mp hLt
  exact ⟨finite_not_isNaN (hFin other), finite_not_isNaN hSub.1, hKeyLt⟩

theorem agent_action_of_margin {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (agent : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (winner : Features.Action interface.actions.word.toNat) (limit : Int) (hLim : limit ≤ 33)
    (hUnserved : (explorerOf (Kernel.memoryAt world (executedAgent agent) start
      time).control).run.bind ExploratoryRun.serve = none)
    (hCalm : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt world (executedAgent agent) start time).control).rng).1 =
      none)
    (hCap : |numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        time)).predictAll (laidAt agent world start time).features).get winner) -
      numerical32 tieWindow| < (2 : ℚ) ^ limit)
    (hGap : ∀ other, other ≠ winner →
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
          time)).predictAll (laidAt agent world start time).features).get other) +
        numerical32 tieWindow + ulpHalf limit <
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
          time)).predictAll (laidAt agent world start time).features).get winner)) :
    Kernel.actionAt world (executedAgent agent) start time = winner := by
  let mem : Agent interface profile config criterion dimension planning :=
    Kernel.memoryAt world (executedAgent agent) start time
  let percept := Kernel.perceptAt world (executedAgent agent) start time
  let feat := (laidAt agent world start time).features
  let snap := (controlOf mem).snapshot feat declaredRate
  have hDrawn := (act_draws mem primitive declared percept).1
  have hSnapVal : ∀ row, snap.values.get row = ((controlOf mem).predictAll feat).get row := by
    intro row
    dsimp only [snap]
    rw [Controller.snapshot_def]
  have hCand := snapshot_candidates_of_margin snap winner limit hLim
    (fun row => by
      rw [hSnapVal row]
      exact prediction_finite (controlOf mem) feat row)
    (by rw [hSnapVal winner]; exact hCap)
    (fun other hNe => by rw [hSnapVal other, hSnapVal winner]; exact hGap other hNe)
  have hEps : snap.epsilon = declaredRate := by
    dsimp only [snap]
    rw [Controller.snapshot_def]
  have hGreedy := Explorer.stepOver_greedy (explorerOf mem.control) snap hUnserved
    (by rw [hEps]; exact hCalm)
  change (mem.act percept).2.action = winner
  rw [hDrawn]
  change ((explorerOf mem.control).stepOver snap).1 = winner
  rw [hGreedy]
  exact hCand.2 _

end PredictionAndChoice

section ExpBand

private theorem expUnderflow_value :
    numerical32 (Binary32.mk Acorn.Constants.expUnderflowBits) = -104 := by
  change (-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = -104
  norm_num

private theorem expOverflow_value :
    numerical32 (Binary32.mk Acorn.Constants.expOverflowBits) = 89 := by
  change (1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = 89
  norm_num

private theorem expSaturation_none_of_bounds (b : Binary32) (hFin : b.Finite)
    (hLo : -104 < numerical32 b) (hHi : numerical32 b < 89) :
    Portable.expSaturation b = none := by
  have hNotNan : b.isNaN = false := Binary32.finite_not_nan b hFin
  have hLtHi : b.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
    rw [numerical32_less _ _ hFin (by decide), decide_eq_true_eq, expOverflow_value]
    exact hHi
  have hGtLo : (Binary32.mk Acorn.Constants.expUnderflowBits).less b = true := by
    rw [numerical32_less _ _ (by decide) hFin, decide_eq_true_eq, expUnderflow_value]
    exact hLo
  simp only [Portable.expSaturation, hNotNan, Bool.false_eq_true, ↓reduceIte,
    hLtHi, Bool.not_true, hGtLo]

private theorem expReduce_exponent_band (wide : Binary64) (hFin : wide.Finite)
    (hLo : -104 ≤ numerical64 wide) (hHi : numerical64 wide ≤ 0) :
    |numerical64 wide * numerical64 Portable.log2e -
      ((Portable.expReduce wide).1 : ℚ)| ≤ 1 / 2 + 2 / 137438953472 := by
  simp only [Portable.expReduce, Portable.expReduceWord, Portable.expExponent]
  let x := numerical64 wide
  let log := numerical64 Portable.log2e
  let half : Binary64 := if wide.less ⟨0⟩ then ⟨0xbfe0000000000000⟩ else ⟨0x3fe0000000000000⟩
  let product := wide.mul Portable.log2e
  let selected := product.add half
  let exponent := Conversion.toI32 selected
  obtain ⟨logFin, _, _, logLo, logHi, _⟩ := reduction_constants
  change 1 < log at logLo
  change log < 29 / 20 at logHi
  have hProdRange : -151 ≤ x * log ∧ x * log ≤ 0 := by
    have hLow := mul_nonneg (by linarith only [hLo] : 0 ≤ x + 104)
      (by linarith only [logLo] : 0 ≤ log)
    have hNonpos := mul_nonpos_of_nonpos_of_nonneg hHi (by linarith only [logLo])
    exact ⟨by nlinarith only [hLow, logHi], hNonpos⟩
  have hProd := binary64_mul_finite_error wide Portable.log2e hFin logFin (by
    change |x * log| ≤ 65536
    rw [abs_le]
    constructor <;> linarith only [hProdRange.1, hProdRange.2])
  have hHalfVal : numerical64 half = if x < 0 then -(1 / 2 : ℚ) else 1 / 2 := by
    have hCmp := numerical64_less wide (Binary64.mk 0) hFin (by decide)
    have hZero : numerical64 (Binary64.mk 0) = 0 := by decide
    rw [hZero] at hCmp
    dsimp only [half]
    rw [hCmp]
    by_cases hSign : x < 0
    · simp only [show numerical64 wide < 0 from hSign, decide_true, ↓reduceIte, hSign]
      change (-1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = -(1 / 2 : ℚ)
      norm_num
    · simp only [show ¬numerical64 wide < 0 from hSign, decide_false,
        Bool.false_eq_true, ↓reduceIte, hSign]
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2
      norm_num
  have hHalfFin : half.Finite := by dsimp only [half]; split <;> decide
  have hHalfBd : -(1 / 2 : ℚ) ≤ numerical64 half ∧ numerical64 half ≤ 1 / 2 := by
    rw [hHalfVal]; split <;> norm_num
  have hProdLo := (abs_le.mp hProd.2).1
  have hProdHi := (abs_le.mp hProd.2).2
  have hSel := binary64_add_finite_error product half hProd.1 hHalfFin (by
    rw [abs_le]
    constructor <;> linarith only [hProdRange.1, hProdRange.2, hHalfBd.1, hHalfBd.2,
      hProdLo, hProdHi])
  have hSelLo := (abs_le.mp hSel.2).1
  have hSelHi := (abs_le.mp hSel.2).2
  have hSelBd : |numerical64 selected| ≤ 65536 := by
    rw [abs_le]
    constructor <;> linarith only [hProdRange.1, hProdRange.2, hHalfBd.1, hHalfBd.2,
      hProdLo, hProdHi, hSelLo, hSelHi]
  have hCast := numerical64_toI32_trunc selected hSel.1 hSelBd
  have hTrunc := numerical64_trunc_toward_zero selected hSel.1
  rw [← hCast] at hTrunc
  have hSignLink : x * log < 0 ↔ x < 0 := by
    simpa only [zero_mul] using
      (mul_lt_mul_iff_left₀ (b := x) (c := 0) (by linarith only [logLo] : 0 < log))
  have hComb : |numerical64 selected - (x * log + (if x * log < 0 then -(1 / 2 : ℚ) else 1 / 2))| ≤
      2 / 137438953472 := by
    simp only [hSignLink]
    rw [← hHalfVal, abs_le]
    constructor <;> linarith only [hProdLo, hProdHi, hSelLo, hSelHi]
  exact trunc_selection_band (x * log) (numerical64 selected) exponent
    (2 / 137438953472) (by norm_num) hComb hTrunc

private theorem expReduce_remainder_approx (wide : Binary64) (hFin : wide.Finite)
    (hLo : -104 ≤ numerical64 wide) (hHi : numerical64 wide ≤ 0) :
    let reduced := Portable.expReduce wide
    |numerical64 reduced.2 -
      (numerical64 wide - (reduced.1 : ℚ) *
        (numerical64 Portable.ln2Hi + numerical64 Portable.ln2Lo))| ≤
      4 / 137438953472 := by
  dsimp only
  have hRed := expReduce_contract wide hFin hLo (by linarith)
  simp only [Portable.expReduce, Portable.expReduceWord, Portable.expRemainder,
    Conversion.ofI32Word_eq] at hRed ⊢
  let exponent := (Portable.expExponent wide).toInt
  let scaled := Conversion.ofInt exponent
  let highProduct := scaled.mul Portable.ln2Hi
  let intermediate := wide.sub highProduct
  let lowProduct := scaled.mul Portable.ln2Lo
  let remainder := intermediate.sub lowProduct
  obtain ⟨_, hiFin, loFin, _, _, hiLo, hiHi, loLo, loHi, _, _, _⟩ := reduction_constants
  have hExpSize : exponent.natAbs < 2 ^ 53 := by omega
  have hScFin : scaled.Finite := ofInt_finite exponent hExpSize
  have hScVal : numerical64 scaled = exponent := numerical64_ofInt exponent hExpSize
  have hKBd : |(exponent : ℚ)| ≤ 151 := by
    rw [abs_le]
    constructor
    · exact_mod_cast hRed.1
    · have h1 : (exponent : ℚ) ≤ 129 := by exact_mod_cast hRed.2.1
      linarith
  have hXBd : |numerical64 wide| ≤ 104 := by rw [abs_le]; exact ⟨hLo, by linarith⟩
  have hHiMag : |numerical64 scaled * numerical64 Portable.ln2Hi| ≤ 151 := by
    rw [hScVal, abs_mul, abs_of_nonneg hiLo]
    calc _ ≤ 151 * 1 := mul_le_mul hKBd hiHi hiLo (by norm_num)
      _ = 151 := by norm_num
  have hHiPr := binary64_mul_finite_error scaled Portable.ln2Hi hScFin hiFin
    (le_trans hHiMag (by norm_num))
  rw [hScVal] at hHiPr
  have hHiBd : |numerical64 highProduct| ≤ 152 := by
    have ht := abs_add_le
      (numerical64 highProduct - (exponent : ℚ) * numerical64 Portable.ln2Hi)
      ((exponent : ℚ) * numerical64 Portable.ln2Hi)
    rw [sub_add_cancel] at ht
    rw [hScVal] at hHiMag
    linarith only [ht, hHiPr.2, hHiMag]
  have hPart := binary64_sub_finite_error wide highProduct hFin hHiPr.1 (by
    have ht := abs_sub (numerical64 wide) (numerical64 highProduct)
    linarith only [ht, hXBd, hHiBd])
  have hPartBd : |numerical64 intermediate| ≤ 257 := by
    have hp := abs_le.mp hXBd
    have hq := abs_le.mp hHiBd
    have hr := abs_le.mp hPart.2
    rw [abs_le]
    constructor <;> linarith only [hp.1, hp.2, hq.1, hq.2, hr.1, hr.2]
  have hLoMag : |numerical64 scaled * numerical64 Portable.ln2Lo| ≤ 1 := by
    rw [hScVal, abs_mul, abs_of_nonneg loLo]
    calc _ ≤ 151 * (1 / 1000000000) := mul_le_mul hKBd loHi loLo (by norm_num)
      _ ≤ 1 := by norm_num
  have hLoPr := binary64_mul_finite_error scaled Portable.ln2Lo hScFin loFin
    (le_trans hLoMag (by norm_num))
  rw [hScVal] at hLoPr
  have hLoBd : |numerical64 lowProduct| ≤ 2 := by
    have ht := abs_add_le
      (numerical64 lowProduct - (exponent : ℚ) * numerical64 Portable.ln2Lo)
      ((exponent : ℚ) * numerical64 Portable.ln2Lo)
    rw [sub_add_cancel] at ht
    rw [hScVal] at hLoMag
    linarith only [ht, hLoPr.2, hLoMag]
  have hRem := binary64_sub_finite_error intermediate lowProduct hPart.1 hLoPr.1 (by
    have ht := abs_sub (numerical64 intermediate) (numerical64 lowProduct)
    linarith only [ht, hPartBd, hLoBd])
  have h1 := abs_le.mp hHiPr.2
  have h2 := abs_le.mp hPart.2
  have h3 := abs_le.mp hLoPr.2
  have h4 := abs_le.mp hRem.2
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

private theorem expSeries_neg_upper (remainder : Binary64) (hFin : remainder.Finite)
    (hLo : -(7 / 20 : ℚ) ≤ numerical64 remainder) (hHi : numerical64 remainder ≤ -(19 / 200 : ℚ)) :
    numerical64 (Portable.expSeries remainder) ≤ 925 / 1000 := by
  have hBd : |numerical64 remainder| ≤ 7 / 20 := by
    rw [abs_le]; exact ⟨hLo, by linarith⟩
  let r := numerical64 remainder
  let denominators : List UInt64 := [3628800, 362880, 40320, 5040, 720, 120, 24]
  let smallCoefficients := denominators.map
    (fun d => (Binary64.ofUInt64 1).div (Binary64.ofUInt64 d))
  let prefixValue := Binary64.hornerFrom remainder ⟨0⟩ smallCoefficients
  let sixth := (Binary64.ofUInt64 1).div (Binary64.ofUInt64 6)
  let half : Binary64 := ⟨0x3fe0000000000000⟩
  let one : Binary64 := ⟨0x3ff0000000000000⟩
  let first := Binary64.hornerStep remainder prefixValue sixth
  let middle := Binary64.hornerStep remainder first half
  let linear := Binary64.hornerStep remainder middle one
  let final := Binary64.hornerStep remainder linear one
  have rSmall : |r| ≤ 1 := le_trans hBd (by norm_num)
  have hDenBds : ∀ d ∈ denominators, 24 ≤ d.toNat ∧ d.toNat < 2 ^ 53 := by
    intro d hd
    simp only [denominators, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hCoeffBds : ∀ c ∈ smallCoefficients,
      c.Finite ∧ |numerical64 c| ≤ 1 / 24 + 1 / 34359738368 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    have hb := hDenBds d hd
    exact reciprocal_coefficient_bound d 24 (by decide) hb.1 hb.2
  have hPref := hornerFrom_envelope remainder ⟨0⟩ smallCoefficients (7 / 20) (13 / 200)
    (1 / 24 + 1 / 34359738368) hFin (by decide) hBd
    (by change |(0 : ℚ)| ≤ 13 / 200; norm_num) hCoeffBds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSixth := reciprocal_coefficient_bound 6 6 (by decide) (by decide) (by decide)
  have hFirst := hornerStep_finite_error remainder prefixValue sixth hFin hPref.1 hSixth.1
    rSmall (le_trans hPref.2 (by norm_num)) (le_trans hSixth.2 (by norm_num))
  have hFirstBd : |numerical64 first| ≤ 19 / 100 := by
    have hp : |numerical64 prefixValue * r| ≤ (13 / 200) * (7 / 20) := by
      rw [abs_mul]; exact mul_le_mul hPref.2 hBd (abs_nonneg _) (by norm_num)
    have hs := abs_add_le (numerical64 prefixValue * r) (numerical64 sixth)
    have ht := abs_add_le
      (numerical64 first - (numerical64 prefixValue * r + numerical64 sixth))
      (numerical64 prefixValue * r + numerical64 sixth)
    rw [sub_add_cancel] at ht
    linarith only [ht, hFirst.2, hs, hp, hSixth.2]
  have hHalfVal : numerical64 half = 1 / 2 := by
    dsimp only [half]; change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2; norm_num
  have hOneVal : numerical64 one = 1 := by
    dsimp only [one]; change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
  have hMid := hornerStep_finite_error remainder first half hFin hFirst.1 (by decide)
    rSmall (le_trans hFirstBd (by norm_num)) (by rw [hHalfVal]; norm_num)
  rw [hHalfVal] at hMid
  have hMidBd : |numerical64 middle| ≤ 567 / 1000 := by
    have hp : |numerical64 first * r| ≤ (19 / 100) * (7 / 20) := by
      rw [abs_mul]; exact mul_le_mul hFirstBd hBd (abs_nonneg _) (by norm_num)
    have hps := abs_le.mp hp
    have hrs := abs_le.mp hMid.2
    rw [abs_le]; constructor <;> linarith only [hps.1, hps.2, hrs.1, hrs.2]
  have hLin := hornerStep_finite_error remainder middle one hFin hMid.1 (by decide)
    rSmall (le_trans hMidBd (by norm_num)) (by rw [hOneVal]; norm_num)
  rw [hOneVal] at hLin
  have hLinBds : 4 / 5 ≤ numerical64 linear ∧ numerical64 linear ≤ 6 / 5 := by
    have hp : |numerical64 middle * r| ≤ (567 / 1000) * (7 / 20) := by
      rw [abs_mul]; exact mul_le_mul hMidBd hBd (abs_nonneg _) (by norm_num)
    have hps := abs_le.mp hp
    have hrs := abs_le.mp hLin.2
    constructor <;> linarith only [hps.1, hps.2, hrs.1, hrs.2]
  have hLinBd : |numerical64 linear| ≤ 6 / 5 := by
    rw [abs_le]; constructor <;> linarith only [hLinBds.1, hLinBds.2]
  have hFinStep := hornerStep_finite_error remainder linear one hFin hLin.1 (by decide)
    rSmall (le_trans hLinBd (by norm_num)) (by rw [hOneVal]; norm_num)
  rw [hOneVal] at hFinStep
  have hExpr : Portable.expSeries remainder = final := by
    have hCoeffs : Portable.expCoefficients = smallCoefficients ++ [sixth, half, one, one] := rfl
    rw [Portable.expSeries_eq, hCoeffs, Binary64.hornerFrom_append]
    rfl
  rw [hExpr]
  have hFinHi := (abs_le.mp hFinStep.2).2
  have hProd : numerical64 linear * r ≤ (4 / 5) * (-(19 / 200 : ℚ)) := by
    nlinarith only [hLinBds.1, hHi]
  linarith only [hFinHi, hProd]

set_option exponentiation.threshold 1200 in
private theorem expScale_band_error (polynomial : Binary64) (k : Int)
    (hFin : polynomial.Finite)
    (hPolyLo : 7 / 10 ≤ numerical64 polynomial)
    (hPolyHi : numerical64 polynomial ≤ 14199 / 10000)
    (hKLo : -20 ≤ k) (hKHi : k ≤ -10) :
    (Portable.expScale polynomial k).Finite ∧
      |numerical32 (Portable.expScale polynomial k) -
        numerical64 polynomial * (2 : ℚ) ^ k| ≤ (2 : ℚ) ^ (k - 16) := by
  have hWords := exp_polynomial_words polynomial hFin hPolyLo hPolyHi
  have hComp := expScale_wide_components polynomial k hWords.1 hWords.2.1 (by omega) (by omega)
  have hResFin : (Portable.expScale polynomial k).Finite :=
    expScale_finite polynomial k hWords.1 hWords.2.1 (by omega) (by omega)
  refine ⟨hResFin, ?_⟩
  let wide := polynomial.mul (Portable.powerOfTwo k)
  have hWideFin : wide.Finite := by
    change wide.bits.toNat &&& (2 ^ 63 - 1) < _
    exact Nat.lt_of_le_of_lt Nat.and_le_left hComp.1
  have hPowMod := powerOfTwo_model k (by omega) (by omega)
  have hPowFin : (Portable.powerOfTwo k).Finite := by
    rw [hPowMod]
    apply (model_decoded64_finite _).mp
    change unpack Format.binary64 (pack Format.binary64 _) |>.isFinite
    rw [model_unpack_pack_normal .positive (2 ^ 52) (k - 52) (by omega) (by decide)
      (by omega) (by omega)]
    rfl
  have hPowVal : numerical64 (Portable.powerOfTwo k) = (2 : ℚ) ^ k := by
    rw [hPowMod]
    change unpackedValue (unpack Format.binary64 (pack Format.binary64 _)) = _
    rw [model_unpack_pack_normal .positive (2 ^ 52) (k - 52) (by omega) (by decide)
      (by omega) (by omega)]
    simp only [unpackedValue, signCoefficient, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast (2 : ℚ) 52, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 1
    omega
  have hPolyAbs : |numerical64 polynomial| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hPowLe1 : (2 : ℚ) ^ k ≤ 1 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show k ≤ 0 by omega)
    simpa using h
  have hPowPos : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos (by norm_num) k
  have hMulErr := binary64_mul_finite_error polynomial (Portable.powerOfTwo k) hFin hPowFin (by
    rw [hPowVal, abs_mul, abs_of_pos hPowPos]
    nlinarith [hPolyAbs, hPowLe1])
  rw [hPowVal] at hMulErr
  have hSrcExp : (((polynomial.bits >>> 52) &&& 0x7ff : UInt64).toNat) ≤ 1023 := by
    have hd := Conversion.fields64_decomposition polynomial
    have hm : polynomial.magnitude = polynomial.bits.toNat := by
      change polynomial.bits.toNat &&& (2 ^ 63 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hm] at hd
    omega
  have hWideExp : (((wide.bits >>> 52) &&& 0x7ff : UInt64).toNat) ≤ (1023 + k).toNat := by
    dsimp only at hComp
    have hShift : (((wide.bits >>> 52) &&& 0x7ff : UInt64).toNat : Int) =
        (((polynomial.bits >>> 52) &&& 0x7ff : UInt64).toNat : Int) + k := hComp.2.1
    omega
  have hNarrowFin : (Conversion.narrow wide).Finite := hResFin
  have hDist := Conversion.narrow_finite_distance wide hWideFin hNarrowFin
  have hUnit : Conversion.narrowUnit wide ≤ 2 ^ ((1051 + k).toNat) := by
    unfold Conversion.narrowUnit
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hSigns : unpackSign (spec := Format.binary32) (Conversion.narrow wide).bits.toBitVec =
      unpackSign (spec := Format.binary64) wide.bits.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change ((Conversion.narrow wide).bits.toNat >>> 31) % 2 = (wide.bits.toNat >>> 63) % 2
    simp only [Nat.shiftRight_eq_div_pow]
    rw [Conversion.narrow_sign wide hWideFin]
  have hNarrowErr : |numerical32 (Conversion.narrow wide) - numerical64 wide| ≤
      (2 : ℚ) ^ (k - 24) := by
    rw [numerical64_units wide hWideFin, numerical32_units _ hNarrowFin, hSigns]
    have hLoU : (2 * (Conversion.magnitudeUnits64 wide : ℚ)) ≤
        2 * (Conversion.magnitudeUnits32 (Conversion.narrow wide) : ℚ) +
          (2 : ℚ) ^ ((1051 + k).toNat) := by
      have hCast : ((2 * Conversion.magnitudeUnits64 wide : Nat) : ℚ) ≤
          ((2 * Conversion.magnitudeUnits32 (Conversion.narrow wide) +
            2 ^ ((1051 + k).toNat) : Nat) : ℚ) :=
        Nat.cast_le.mpr (le_trans hDist.1 (Nat.add_le_add_left hUnit _))
      push_cast at hCast
      exact hCast
    have hHiU : (2 * (Conversion.magnitudeUnits32 (Conversion.narrow wide) : ℚ)) ≤
        2 * (Conversion.magnitudeUnits64 wide : ℚ) + (2 : ℚ) ^ ((1051 + k).toNat) := by
      have hCast : ((2 * Conversion.magnitudeUnits32 (Conversion.narrow wide) : Nat) : ℚ) ≤
          ((2 * Conversion.magnitudeUnits64 wide + 2 ^ ((1051 + k).toNat) : Nat) : ℚ) :=
        Nat.cast_le.mpr (le_trans hDist.2 (Nat.add_le_add_left hUnit _))
      push_cast at hCast
      exact hCast
    have hPos : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num) _
    have hScale : (2 : ℚ) ^ ((1051 + k).toNat) / 2 * (2 : ℚ) ^ (-1074 : Int) =
        (2 : ℚ) ^ (k - 24) := by
      rw [← zpow_natCast (2 : ℚ), Int.toNat_of_nonneg (by omega : 0 ≤ 1051 + k)]
      have hDiv : (2 : ℚ) ^ (1051 + k) / 2 = (2 : ℚ) ^ (1050 + k) := by
        rw [show (1051 + k : Int) = (1050 + k) + 1 by omega,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
        ring
      rw [hDiv, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      congr 1; omega
    have hClose : |(Conversion.magnitudeUnits32 (Conversion.narrow wide) : ℚ) -
        (Conversion.magnitudeUnits64 wide : ℚ)| ≤ (2 : ℚ) ^ ((1051 + k).toNat) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hGap : |(Conversion.magnitudeUnits32 (Conversion.narrow wide) : ℚ) -
        (Conversion.magnitudeUnits64 wide : ℚ)| * (2 : ℚ) ^ (-1074 : Int) ≤
        (2 : ℚ) ^ (k - 24) := by
      calc _ ≤ (2 : ℚ) ^ ((1051 + k).toNat) / 2 * (2 : ℚ) ^ (-1074 : Int) :=
            mul_le_mul_of_nonneg_right hClose hPos.le
        _ = (2 : ℚ) ^ (k - 24) := hScale
    have hFactor :
        signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
          wide.bits.toBitVec)) *
          (Conversion.magnitudeUnits32 (Conversion.narrow wide) : ℚ) * (2 : ℚ) ^ (-1074 : Int) -
        signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
          wide.bits.toBitVec)) *
          (Conversion.magnitudeUnits64 wide : ℚ) * (2 : ℚ) ^ (-1074 : Int) =
        signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
          wide.bits.toBitVec)) *
          (((Conversion.magnitudeUnits32 (Conversion.narrow wide) : ℚ) -
            (Conversion.magnitudeUnits64 wide : ℚ)) * (2 : ℚ) ^ (-1074 : Int)) := by ring
    rw [hFactor, abs_mul, abs_mul, abs_of_pos hPos]
    have hUnitSign : |signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
        wide.bits.toBitVec))| = 1 := by
      cases Sign.ofBitVec (unpackSign (spec := Format.binary64) wide.bits.toBitVec) <;>
        simp [signCoefficient]
    rw [hUnitSign, one_mul]
    exact hGap
  have hTri := abs_add_le
    (numerical32 (Conversion.narrow wide) - numerical64 wide)
    (numerical64 wide - numerical64 polynomial * (2 : ℚ) ^ k)
  have hEq : (numerical32 (Conversion.narrow wide) - numerical64 wide) +
      (numerical64 wide - numerical64 polynomial * (2 : ℚ) ^ k) =
      numerical32 (Portable.expScale polynomial k) - numerical64 polynomial * (2 : ℚ) ^ k := by
    change _ = numerical32 (Conversion.narrow wide) - _
    ring
  rw [hEq] at hTri
  have hSmall : (2 : ℚ) ^ (k - 24) + (1 : ℚ) / 137438953472 ≤ (2 : ℚ) ^ (k - 16) := by
    have hBase : (2 : ℚ) ^ (k - 16) = (2 : ℚ) ^ (k - 17) + (2 : ℚ) ^ (k - 17) := by
      rw [show (k - 16 : Int) = (k - 17) + 1 by omega,
        zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
      ring
    have hA : (2 : ℚ) ^ (k - 24) ≤ (2 : ℚ) ^ (k - 17) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    have hB : (1 : ℚ) / 137438953472 ≤ (2 : ℚ) ^ (k - 17) := by
      have h1 : (1 : ℚ) / 137438953472 = (2 : ℚ) ^ (-37 : Int) := by norm_num
      rw [h1]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    linarith
  linarith [hTri, hNarrowErr, hMulErr.2, hSmall]

theorem exp_band_control (b : Binary32) (hFin : b.Finite)
    (hLo : -10 ≤ numerical32 b) (hHi : numerical32 b ≤ -(49 / 5 : ℚ)) :
    (Portable.exp b).Finite ∧
      42 / 1000000 ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 565 / 10000000 := by
  have hSat := expSaturation_none_of_bounds b hFin (by linarith) (by linarith)
  have hWideFin := Conversion.widen_finite b hFin
  have hWideVal := numerical_widen_exact b hFin
  let reduced := Portable.expReduce (Conversion.widen b)
  have hExpBd := expReduce_exponent_band (Conversion.widen b) hWideFin
    (by rw [hWideVal]; linarith) (by rw [hWideVal]; linarith)
  rw [hWideVal] at hExpBd
  have hLogVal : numerical64 Portable.log2e = 3248660424278399 / 2251799813685248 := by
    change (1 : ℚ) * 6497320848556798 * (2 : ℚ) ^ (-52 : Int) = _
    norm_num
  have hK : reduced.1 = -14 := by
    have hSides := abs_le.mp hExpBd
    rw [hLogVal] at hSides
    have hLowQ : (-15 : ℚ) < (reduced.1 : ℚ) := by linarith
    have hHiQ : (reduced.1 : ℚ) < (-13 : ℚ) := by linarith
    have hLowI : (-15 : Int) < reduced.1 := by exact_mod_cast hLowQ
    have hHiI : reduced.1 < (-13 : Int) := by exact_mod_cast hHiQ
    omega
  have hRed := expReduce_contract (Conversion.widen b) hWideFin
    (by rw [hWideVal]; linarith) (by rw [hWideVal]; linarith)
  have hRemApprox := expReduce_remainder_approx (Conversion.widen b) hWideFin
    (by rw [hWideVal]; linarith) (by rw [hWideVal]; linarith)
  rw [hWideVal] at hRemApprox
  have hLn2Hi : numerical64 Portable.ln2Hi = 2977044471 / 4294967296 := by
    change (1 : ℚ) * 6243314766446592 * (2 : ℚ) ^ (-53 : Int) = _
    norm_num
  have hLn2Lo : numerical64 Portable.ln2Lo = 7382048951581815 / 38685626227668133590597632 := by
    change (1 : ℚ) * 7382048951581815 * (2 : ℚ) ^ (-85 : Int) = _
    norm_num
  have hRemUpper : numerical64 reduced.2 ≤ -(19 / 200 : ℚ) := by
    have hSides := abs_le.mp hRemApprox
    rw [hK, hLn2Hi, hLn2Lo] at hSides
    norm_num at hSides
    linarith
  have hRemLo : -(7 / 20 : ℚ) ≤ numerical64 reduced.2 := by
    have hSides := abs_le.mp hRed.2.2.2.1
    linarith
  have hSeries := expSeries_contract reduced.2 hRed.2.2.1
    (le_trans hRed.2.2.2.1 (by norm_num))
  have hSeriesUp := expSeries_neg_upper reduced.2 hRed.2.2.1 hRemLo hRemUpper
  have hExpr : Portable.exp b = Portable.expScale (Portable.expSeries reduced.2) (-14) := by
    simp only [Portable.exp_eq_spec, hSat]
    exact congrArg (Portable.expScale (Portable.expSeries reduced.2)) hK
  rw [hExpr]
  have hSc := expScale_band_error (Portable.expSeries reduced.2) (-14) hSeries.1
    hSeries.2.1 hSeries.2.2.1 (by omega) (by omega)
  refine ⟨hSc.1, ?_, ?_⟩
  · have hSides := abs_le.mp hSc.2
    have hPow : (2 : ℚ) ^ (-14 : Int) = 1 / 16384 := by norm_num
    have hErr : (2 : ℚ) ^ ((-14 : Int) - 16) = 1 / 1073741824 := by norm_num
    rw [hPow, hErr] at hSides
    linarith [hSeries.2.1]
  · have hSides := abs_le.mp hSc.2
    have hPow : (2 : ℚ) ^ (-14 : Int) = 1 / 16384 := by norm_num
    have hErr : (2 : ℚ) ^ ((-14 : Int) - 16) = 1 / 1073741824 := by norm_num
    rw [hPow, hErr] at hSides
    linarith [hSeriesUp]

theorem exp_band_wide (b : Binary32) (hFin : b.Finite)
    (hLo : -(21 / 2 : ℚ) ≤ numerical32 b) (hHi : numerical32 b ≤ -(17 / 2 : ℚ)) :
    (Portable.exp b).Finite ∧
      2 / 100000 ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 35 / 100000 := by
  have hSat := expSaturation_none_of_bounds b hFin (by linarith) (by linarith)
  have hWideFin := Conversion.widen_finite b hFin
  have hWideVal := numerical_widen_exact b hFin
  let reduced := Portable.expReduce (Conversion.widen b)
  have hExpBd := expReduce_exponent_band (Conversion.widen b) hWideFin
    (by rw [hWideVal]; linarith) (by rw [hWideVal]; linarith)
  rw [hWideVal] at hExpBd
  have hLogVal : numerical64 Portable.log2e = 3248660424278399 / 2251799813685248 := by
    change (1 : ℚ) * 6497320848556798 * (2 : ℚ) ^ (-52 : Int) = _
    norm_num
  have hKBd : -15 ≤ reduced.1 ∧ reduced.1 ≤ -12 := by
    have hSides := abs_le.mp hExpBd
    rw [hLogVal] at hSides
    have hLowQ : (-16 : ℚ) < (reduced.1 : ℚ) := by linarith
    have hHiQ : (reduced.1 : ℚ) < (-11 : ℚ) := by linarith
    have hLowI : (-16 : Int) < reduced.1 := by exact_mod_cast hLowQ
    have hHiI : reduced.1 < (-11 : Int) := by exact_mod_cast hHiQ
    omega
  have hRed := expReduce_contract (Conversion.widen b) hWideFin
    (by rw [hWideVal]; linarith) (by rw [hWideVal]; linarith)
  have hSeries := expSeries_contract reduced.2 hRed.2.2.1
    (le_trans hRed.2.2.2.1 (by norm_num))
  have hExpr : Portable.exp b = Portable.expScale (Portable.expSeries reduced.2) reduced.1 := by
    simp only [Portable.exp_eq_spec, hSat]; rfl
  rw [hExpr]
  have hSc := expScale_band_error (Portable.expSeries reduced.2) reduced.1 hSeries.1
    hSeries.2.1 hSeries.2.2.1 (by omega) (by omega)
  have hPowLo : (2 : ℚ) ^ (-15 : Int) ≤ (2 : ℚ) ^ reduced.1 :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hKBd.1
  have hPowHi : (2 : ℚ) ^ reduced.1 ≤ (2 : ℚ) ^ (-12 : Int) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hKBd.2
  have hErrHi : (2 : ℚ) ^ (reduced.1 - 16) ≤ (2 : ℚ) ^ (-28 : Int) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
  have hSides := abs_le.mp hSc.2
  refine ⟨hSc.1, ?_, ?_⟩
  · have hMulLo : (7 / 10 : ℚ) * (2 : ℚ) ^ (-15 : Int) ≤
        numerical64 (Portable.expSeries reduced.2) * (2 : ℚ) ^ reduced.1 :=
      mul_le_mul hSeries.2.1 hPowLo (by positivity) (by linarith [hSeries.2.1])
    calc (2 : ℚ) / 100000
        ≤ (7 / 10 : ℚ) * (2 : ℚ) ^ (-15 : Int) - (2 : ℚ) ^ (-28 : Int) := by norm_num
      _ ≤ numerical64 (Portable.expSeries reduced.2) * (2 : ℚ) ^ reduced.1 -
            (2 : ℚ) ^ (reduced.1 - 16) := sub_le_sub hMulLo hErrHi
      _ ≤ numerical32 (Portable.expScale (Portable.expSeries reduced.2) reduced.1) := by
            linarith [hSides.1]
  · have hMulHi : numerical64 (Portable.expSeries reduced.2) * (2 : ℚ) ^ reduced.1 ≤
        (14199 / 10000 : ℚ) * (2 : ℚ) ^ (-12 : Int) :=
      mul_le_mul hSeries.2.2.1 hPowHi (by positivity) (by norm_num)
    calc numerical32 (Portable.expScale (Portable.expSeries reduced.2) reduced.1)
        ≤ numerical64 (Portable.expSeries reduced.2) * (2 : ℚ) ^ reduced.1 +
            (2 : ℚ) ^ (reduced.1 - 16) := by linarith [hSides.2]
      _ ≤ (14199 / 10000 : ℚ) * (2 : ℚ) ^ (-12 : Int) + (2 : ℚ) ^ (-28 : Int) :=
            add_le_add hMulHi hErrHi
      _ ≤ 35 / 100000 := by norm_num

end ExpBand

section PostRewardEnvelope

abbrev ctrlCfg : Acorn.Config := Criterion.discounted.config .control

private theorem ctrlCfg_gamma_bounds :
    ctrlCfg.rule.gamma.Finite ∧
      9899 / 10000 ≤ numerical32 ctrlCfg.rule.gamma ∧
      numerical32 ctrlCfg.rule.gamma ≤ 1 := by
  have hVal : numerical32 ctrlCfg.rule.gamma = 16609444 * (2 : ℚ) ^ (-24 : Int) := by
    change (1 : ℚ) * 16609444 * (2 : ℚ) ^ (-24 : Int) = _
    ring
  refine ⟨by decide, ?_, ?_⟩ <;> (rw [hVal]; norm_num)

private theorem ctrlCfg_decay_bounds :
    (decayOf .discounted).Finite ∧
      89 / 100 ≤ numerical32 (decayOf .discounted) ∧
      numerical32 (decayOf .discounted) ≤ 8911 / 10000 := by
  have hG : numerical32 ctrlCfg.rule.gamma = 16609444 * (2 : ℚ) ^ (-24 : Int) := by
    change (1 : ℚ) * 16609444 * (2 : ℚ) ^ (-24 : Int) = _; ring
  have hL : numerical32 ctrlCfg.lambda = 15099494 * (2 : ℚ) ^ (-24 : Int) := by
    change (1 : ℚ) * 15099494 * (2 : ℚ) ^ (-24 : Int) = _; ring
  have hMul := binary32_mul_strict_error ctrlCfg.rule.gamma ctrlCfg.lambda
    (by decide) (by decide) 0 (by omega) (by rw [hG, hL]; norm_num)
  have hSides := abs_le.mp hMul.2
  rw [hG, hL] at hSides
  refine ⟨hMul.1, ?_, ?_⟩
  · change 89 / 100 ≤ numerical32 (ctrlCfg.rule.gamma.mul ctrlCfg.lambda)
    norm_num at hSides
    linarith
  · change numerical32 (ctrlCfg.rule.gamma.mul ctrlCfg.lambda) ≤ 8911 / 10000
    norm_num at hSides
    linarith

private theorem ctrlCfg_eta_gt :
    ctrlCfg.eta.Finite ∧ (1 / 10 : ℚ) < numerical32 ctrlCfg.eta := by
  have hVal : numerical32 ctrlCfg.eta = 13421773 * (2 : ℚ) ^ (-27 : Int) := by
    change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-27 : Int) = _; ring
  exact ⟨by decide, by rw [hVal]; norm_num⟩

private theorem ctrlCfg_metaStep_bounds :
    ctrlCfg.metaStep.Finite ∧
      0 ≤ numerical32 ctrlCfg.metaStep ∧
      numerical32 ctrlCfg.metaStep ≤ 1001 / 1000000 := by
  have hVal : numerical32 ctrlCfg.metaStep = 8589935 * (2 : ℚ) ^ (-33 : Int) := by
    change (1 : ℚ) * 8589935 * (2 : ℚ) ^ (-33 : Int) = _; ring
  refine ⟨by decide, ?_, ?_⟩ <;> (rw [hVal]; norm_num)

private theorem ctrlCfg_scale_one : ctrlCfg.eta.div ctrlCfg.eta = Binary32.one := by
  decide

private theorem logStepWord_value :
    numerical32 logStepWord = -(10384559 * (2 : ℚ) ^ (-20 : Int)) := by
  change (-1 : ℚ) * 10384559 * (2 : ℚ) ^ (-20 : Int) = _
  ring

private theorem ctrlCfg_domain_contains (raw : Binary32)
    (hBd : |numerical32 raw| ≤ 64) :
    numerical32 ctrlCfg.rule.domain.range.lower ≤ numerical32 raw ∧
      numerical32 raw ≤ numerical32 ctrlCfg.rule.domain.range.upper := by
  let lo64 : Binary32 := ⟨0xc2800000⟩
  let hi64 : Binary32 := ⟨0x42800000⟩
  have hLoVal : numerical32 lo64 = -64 := by
    dsimp only [lo64]; change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
  have hHiVal : numerical32 hi64 = 64 := by
    dsimp only [hi64]; change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
  have hDomLo : numerical32 ctrlCfg.rule.domain.range.lower ≤ numerical32 lo64 :=
    num_le ctrlCfg.rule.domain.range.lowerFinite (by decide) (by decide)
  have hDomHi : numerical32 hi64 ≤ numerical32 ctrlCfg.rule.domain.range.upper :=
    num_le (by decide) ctrlCfg.rule.domain.range.upperFinite (by decide)
  have hSides := abs_le.mp hBd
  rw [hLoVal] at hDomLo
  rw [hHiVal] at hDomHi
  exact ⟨by linarith, by linarith⟩

set_option maxRecDepth 8192 in
private theorem ctrlCfg_rails_contains (b : Binary32) (hFin : b.Finite)
    (hLo : -12 ≤ numerical32 b) (hHi : numerical32 b ≤ -4) :
    (StepSizeRails.ofConfig ctrlCfg).range.Contains b := by
  let lo12 : Binary32 := ⟨0xc1400000⟩
  let hi4 : Binary32 := ⟨0xc0800000⟩
  have hLoVal : numerical32 lo12 = -12 := by
    dsimp only [lo12]; change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-20 : Int) = -12; norm_num
  have hHiVal : numerical32 hi4 = -4 := by
    dsimp only [hi4]; change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
  have hRLo : numerical32 (StepSizeRails.ofConfig ctrlCfg).range.lower ≤ numerical32 lo12 :=
    num_le (StepSizeRails.ofConfig ctrlCfg).range.lowerFinite (by decide) (by decide)
  have hRHi : numerical32 hi4 ≤ numerical32 (StepSizeRails.ofConfig ctrlCfg).range.upper :=
    num_le (by decide) (StepSizeRails.ofConfig ctrlCfg).range.upperFinite (by decide)
  rw [hLoVal] at hRLo
  rw [hHiVal] at hRHi
  exact ⟨hFin,
    key_le (StepSizeRails.ofConfig ctrlCfg).range.lowerFinite hFin (by linarith),
    key_le hFin (StepSizeRails.ofConfig ctrlCfg).range.upperFinite (by linarith)⟩

private theorem one_mul_numerical_eq (x : Binary32) (hSmall : Small x) :
    (Binary32.one.mul x).Finite ∧ numerical32 (Binary32.one.mul x) = numerical32 x := by
  have hOp := mul_small small_one hSmall
  refine ⟨hOp.1, rounded_unique (by simpa only [one_value, one_mul] using hOp.2)
    (exact_word hSmall.1)⟩

structure BetaBand where
  betaRadCap : ℚ
  alphaLo : ℚ
  alphaHi : ℚ
  metaRatioCap : ℚ
  zCap : ℚ
  zDecCap : ℚ
  oneSubTLo : ℚ
  freshZLo : ℚ
  frameCap : ℕ
  betaRadCap_nonneg : 0 ≤ betaRadCap
  alphaLo_pos : 0 < alphaLo
  alpha_ordered : alphaLo ≤ alphaHi
  alphaHi_le_one : alphaHi ≤ 1 / 100
  metaRatio_ok : (1001 / 1000000 : ℚ) / alphaLo + ulpHalf 6 ≤ metaRatioCap
  metaRatio_lt : (1001 / 1000000 : ℚ) / alphaLo < 64
  zCap_nonneg : 0 ≤ zCap
  zCap_le_one : zCap ≤ 1 / 10
  hScale_ok : zCap + ulpHalf 0 + alphaHi ≤ 1 / 100
  zDec_ok : zCap * (8911 / 10000 : ℚ) + ulpHalf 0 ≤ zDecCap
  zDec_le_zCap : zDecCap ≤ zCap
  zClose_ok : zDecCap + alphaHi + 2 * ulpHalf 0 ≤ zCap
  rate_ok : (frameCap : ℚ) * (alphaHi + ulpHalf (-3)) ≤ 1 / 10
  rate_cap : (frameCap : ℚ) * (alphaHi + ulpHalf (-3)) < (2 : ℚ) ^ (-3 : Int)
  t_ok : (frameCap : ℚ) * (zDecCap + ulpHalf 0) + ulpHalf 0 + oneSubTLo ≤ 1
  t_cap : (frameCap : ℚ) * (zDecCap + ulpHalf 0) < 1
  oneSubTLo_pos : 0 < oneSubTLo
  zDec_le_oneSubT : zDecCap ≤ oneSubTLo
  freshZ_ok : freshZLo ≤ alphaLo * oneSubTLo - 2 * ulpHalf 0
  step_in_band : numerical32 stepWord ≤ alphaHi
  trace_in_band : numerical32 (traceBound .discounted) ≤ zCap
  beta_in_rails : -12 ≤ numerical32 logStepWord - betaRadCap ∧
    numerical32 logStepWord + betaRadCap ≤ -4
  exp_in_band : ∀ b : Binary32, b.Finite →
    |numerical32 b - numerical32 logStepWord| ≤ betaRadCap →
    (Portable.exp b).Finite ∧
      alphaLo ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ alphaHi

def BetaBand.grid : BetaBand where
  betaRadCap := 9 / 100
  alphaLo := 42 / 1000000
  alphaHi := 565 / 10000000
  metaRatioCap := 25
  zCap := 53 / 100000
  zDecCap := 473 / 1000000
  oneSubTLo := 14 / 100
  freshZLo := 5 / 1000000
  frameCap := 1760
  betaRadCap_nonneg := by norm_num
  alphaLo_pos := by norm_num
  alpha_ordered := by norm_num
  alphaHi_le_one := by norm_num
  metaRatio_ok := by unfold ulpHalf; norm_num
  metaRatio_lt := by norm_num
  zCap_nonneg := by norm_num
  zCap_le_one := by norm_num
  hScale_ok := by unfold ulpHalf; norm_num
  zDec_ok := by unfold ulpHalf; norm_num
  zDec_le_zCap := by norm_num
  zClose_ok := by unfold ulpHalf; norm_num
  rate_ok := by unfold ulpHalf; norm_num
  rate_cap := by unfold ulpHalf; norm_num
  t_ok := by unfold ulpHalf; norm_num
  t_cap := by unfold ulpHalf; norm_num
  oneSubTLo_pos := by norm_num
  zDec_le_oneSubT := by norm_num
  freshZ_ok := by unfold ulpHalf; norm_num
  step_in_band := by rw [step_value]; norm_num
  trace_in_band := by
    change (1 : ℚ) * 15761342 * (2 : ℚ) ^ (-35 : Int) ≤ 53 / 100000
    norm_num
  beta_in_rails := by rw [logStepWord_value]; norm_num
  exp_in_band := fun b hFin hRad => by
    have hSides := abs_le.mp hRad
    rw [logStepWord_value] at hSides
    exact exp_band_control b hFin (by linarith) (by linarith)

def BetaBand.wide : BetaBand where
  betaRadCap := 59 / 100
  alphaLo := 2 / 100000
  alphaHi := 35 / 100000
  metaRatioCap := 51
  zCap := 34 / 10000
  zDecCap := 303 / 100000
  oneSubTLo := 14 / 100
  freshZLo := 25 / 10000000
  frameCap := 275
  betaRadCap_nonneg := by norm_num
  alphaLo_pos := by norm_num
  alpha_ordered := by norm_num
  alphaHi_le_one := by norm_num
  metaRatio_ok := by unfold ulpHalf; norm_num
  metaRatio_lt := by norm_num
  zCap_nonneg := by norm_num
  zCap_le_one := by norm_num
  hScale_ok := by unfold ulpHalf; norm_num
  zDec_ok := by unfold ulpHalf; norm_num
  zDec_le_zCap := by norm_num
  zClose_ok := by unfold ulpHalf; norm_num
  rate_ok := by unfold ulpHalf; norm_num
  rate_cap := by unfold ulpHalf; norm_num
  t_ok := by unfold ulpHalf; norm_num
  t_cap := by unfold ulpHalf; norm_num
  oneSubTLo_pos := by norm_num
  zDec_le_oneSubT := by norm_num
  freshZ_ok := by unfold ulpHalf; norm_num
  step_in_band := by rw [step_value]; norm_num
  trace_in_band := by
    change (1 : ℚ) * 15761342 * (2 : ℚ) ^ (-35 : Int) ≤ 34 / 10000
    norm_num
  beta_in_rails := by rw [logStepWord_value]; norm_num
  exp_in_band := fun b hFin hRad => by
    have hSides := abs_le.mp hRad
    rw [logStepWord_value] at hSides
    exact exp_band_wide b hFin (by linarith) (by linarith)

structure PostRewardEnv where
  wMax : ℚ
  dwMax : ℚ
  hMax : ℚ
  pMax : ℚ
  vOldMax : ℚ
  vDeltaMax : ℚ
  betaRad : ℚ

def PostRewardEnv.ofQuiet : PostRewardEnv :=
  ⟨0, 0, 0, 0, 0, 0, 0⟩

def PostRewardEnv.vBound (L : ℕ) (env : PostRewardEnv) : ℚ :=
  (L : ℚ) * (env.wMax + ulpHalf 6)

def PostRewardEnv.deltaBound (L : ℕ) (R : ℚ) (env : PostRewardEnv) : ℚ :=
  R + env.vBound L + env.vOldMax + 3 * ulpHalf 6

def PostRewardEnv.next (band : BetaBand) (L : ℕ) (R : ℚ) (env : PostRewardEnv) :
    PostRewardEnv :=
  let u := ulpHalf 6
  let vM := env.vBound L
  let dM := env.deltaBound L R
  let dwM := dM * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u
  let wM := env.wMax + dwM + u
  let hMid := env.hMax + dM * band.zCap + band.alphaHi * env.vDeltaMax + 4 * u
  let hM := (101 / 100 : ℚ) * hMid + 4 * u
  let pM := (8911 / 10000 : ℚ) * env.pMax + hMid + 2 * u
  let vDM := (L : ℚ) * (dwM + u)
  let mDelta := (band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) * env.pMax + u
  let bR := env.betaRad + mDelta + u
  ⟨wM, dwM, hM, pM, vM, vDM, bR⟩

def PostRewardEnv.fold (band : BetaBand) (L : ℕ) :
    PostRewardEnv → List ℚ → PostRewardEnv
  | env, [] => env
  | env, r :: rs => PostRewardEnv.fold band L (env.next band L r) rs

structure PostRewardEnv.Admissible (band : BetaBand) (L : ℕ) (R : ℚ)
    (env : PostRewardEnv) : Prop where
  nonnegW : 0 ≤ env.wMax
  nonnegDW : 0 ≤ env.dwMax
  nonnegH : 0 ≤ env.hMax
  nonnegP : 0 ≤ env.pMax
  nonnegVOld : 0 ≤ env.vOldMax
  nonnegVDelta : 0 ≤ env.vDeltaMax
  nonnegBeta : 0 ≤ env.betaRad
  nonnegR : 0 ≤ R
  frameFits : L ≤ band.frameCap
  betaFits : (env.next band L R).betaRad ≤ band.betaRadCap
  wFits : (env.next band L R).wMax ≤ 60
  vFits : env.vBound L < 60
  deltaFits : env.deltaBound L R < 60
  vDeltaFits : (env.next band L R).vDeltaMax < 60
  diffFits : env.deltaBound L R + env.vDeltaMax + ulpHalf 6 < 60
  metaProdFits : band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + ulpHalf 6) < 1024
  metaDeltaFits : (band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + ulpHalf 6) +
    ulpHalf 10) * env.pMax < 60
  hFits : (env.next band L R).hMax < 60
  pFits : (env.next band L R).pMax < 60

structure SlotInEnv (band : BetaBand) (env : PostRewardEnv) (slot : Slot) : Prop where
  wFin : slot.weight.Finite
  wBd : |numerical32 slot.weight| ≤ env.wMax
  betaFin : slot.beta.Finite
  betaBd : |numerical32 slot.beta - numerical32 logStepWord| ≤ env.betaRad
  zFin : slot.z.Finite
  zLo : 0 ≤ numerical32 slot.z
  zHi : numerical32 slot.z ≤ band.zCap
  zBarFin : slot.zBar.Finite
  zBarLo : 0 ≤ numerical32 slot.zBar
  zBarHi : numerical32 slot.zBar ≤ band.zCap
  zDeltaFin : slot.zDelta.Finite
  zDeltaLo : 0 ≤ numerical32 slot.zDelta
  zDeltaHi : numerical32 slot.zDelta ≤ band.alphaHi
  lastAlphaFin : slot.lastAlpha.Finite
  lastAlphaLo : 0 ≤ numerical32 slot.lastAlpha
  lastAlphaHi : numerical32 slot.lastAlpha ≤ band.alphaHi
  dwFin : slot.deltaWeight.Finite
  dwBd : |numerical32 slot.deltaWeight| ≤ env.dwMax
  hFin : slot.h.Finite
  hBd : |numerical32 slot.h| ≤ env.hMax
  hOldFin : slot.hOld.Finite
  hOldBd : |numerical32 slot.hOld| ≤ env.hMax
  hTempFin : slot.hTemp.Finite
  hTempBd : |numerical32 slot.hTemp| ≤ env.hMax
  pFin : slot.p.Finite
  pBd : |numerical32 slot.p| ≤ env.pMax

structure CtrlInEnv {dim : Dimension} {actions : Nat}
    (band : BetaBand) (env : PostRewardEnv)
    (controller : Features.Controller ctrlCfg dim actions) : Prop where
  restart : controller.restartPending = false
  vOldFin : controller.vOld.Finite
  vOldBd : |numerical32 controller.vOld| ≤ env.vOldMax
  vDeltaFin : controller.vDelta.Finite
  vDeltaBd : |numerical32 controller.vDelta| ≤ env.vDeltaMax
  rails : ∀ row, (controller.learners.get row).state.rails = StepSizeRails.ofConfig ctrlCfg
  slots : ∀ row idx, SlotInEnv band env (slotOf (controller.learners.get row).state idx)

structure CtrlQuietTight {dim : Dimension} {actions : Nat}
    (controller : Features.Controller ctrlCfg dim actions) : Prop where
  zDelta : ∀ row idx,
    (slotOf (controller.learners.get row).state idx).zDelta = .zero ∨
    (slotOf (controller.learners.get row).state idx).zDelta = stepWord
  zBarLeZ : ∀ row idx,
    numerical32 (slotOf (controller.learners.get row).state idx).zBar ≤
      numerical32 (slotOf (controller.learners.get row).state idx).z

theorem ctrlQuietTight_initial {dim : Dimension} {actions : Nat} :
    CtrlQuietTight (Features.Controller.initial ctrlCfg dim actions) where
  zDelta row idx := by
    left
    simp only [slotOf_zDelta, Features.Controller.initial, vector_get, Vector.getElem_ofFn,
      Managed.initial, NumericState.initial, TransientState.zero_def, Vector.getElem_replicate]
  zBarLeZ row idx := by
    simp only [slotOf_zBar, slotOf_z, Features.Controller.initial, vector_get, Vector.getElem_ofFn,
      Managed.initial, NumericState.initial, TransientState.zero_def, Vector.getElem_replicate]
    exact le_rfl

theorem ctrlQuietTight_step {dim : Dimension} {actions : Nat}
    {history : List (Laid dim actions)}
    {controller : Features.Controller ctrlCfg dim actions}
    (hQuiet : CtrlQuiet .discounted controller history)
    (hTight : CtrlQuietTight controller)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions)
    (hFits : features.indices.length ≤ 1999) :
    CtrlQuietTight (controller.step features action .zero).1 := by
  have hLag := ctrlQuiet_predict hQuiet features action
  have hDeltaZ : ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld).isZero = true :=
    zeroWord_sub (zeroWord_add (by decide)
      (finite_mul_zero ctrlCfg_gamma_bounds.1 hLag)) hQuiet.vOld
  have hDecEq : ctrlCfg.rule.gamma.mul ctrlCfg.lambda = decayOf .discounted := rfl
  have hMidProps : ∀ row idx,
      let mid := (controller.learners.get row).state.learnFirstLoop ctrlCfg
        ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
          ((controller.predictAll features).get action))).sub controller.vOld)
        controller.vDelta (decayOf .discounted)
      ((slotOf mid idx).zDelta = .zero ∨ (slotOf mid idx).zDelta = stepWord) ∧
      numerical32 (slotOf mid idx).zBar ≤ numerical32 (slotOf mid idx).z := by
    intro row idx
    set st := (controller.learners.get row).state
    set delta := (Binary32.zero.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld
    set mid := st.learnFirstLoop ctrlCfg delta controller.vDelta (decayOf .discounted)
    have hFP := firstLoop_pointwise st (row_unique controller row) delta
      controller.vDelta (decayOf .discounted)
    by_cases hMem : idx ∈ st.transient.eligible
    · have hAt := hFP.2.2.2.2.2.2 idx hMem
      have hQF := quiet_first st idx (hQuiet.rows row).rails hDeltaZ hQuiet.vDelta
        ((hQuiet.rows row).slots idx)
      cases hPr : (st.firstLoopElement idx delta controller.vDelta (decayOf .discounted)).2
      · have hRegs := hAt.2.2
        simp only [hPr, Bool.false_eq_true, ite_false] at hRegs
        have hZD : (slotOf mid idx).zDelta = .zero := by
          change (registers mid idx)[1] = .zero
          rw [hRegs]
          exact hQF.2.2.2.1
        have hZB : (slotOf mid idx).zBar = (slotOf st idx).zBar.mul (decayOf .discounted) := by
          change (registers mid idx)[2] = _
          rw [hRegs]
          exact hQF.2.2.2.2.1
        have hZ : (slotOf mid idx).z = (slotOf st idx).z.mul (decayOf .discounted) := by
          change (registers mid idx)[0] = _
          rw [hRegs]
          exact hQF.2.2.1
        refine ⟨Or.inl hZD, ?_⟩
        rw [hZB, hZ]
        have hS := (hQuiet.rows row).slots idx
        have hZSm : Small (slotOf st idx).z :=
          small_between hS.zFinite small_zero (small_bound .discounted)
            (by rw [zero_value]; exact hS.zLow) hS.zHigh
        have hZBSm : Small (slotOf st idx).zBar :=
          small_between hS.zBarFinite small_zero small_one
            (by rw [zero_value]; exact hS.zBarLow) (by rw [one_value]; exact hS.zBarHigh)
        exact mul_mono hZBSm (small_decay .discounted) hZSm (small_decay .discounted)
          hS.zBarLow (decay_nonneg .discounted) (hTight.zBarLeZ row idx) le_rfl
      · have hRegs := hAt.2.2
        simp only [hPr, ite_true] at hRegs
        have hZD : (slotOf mid idx).zDelta = .zero := by
          change (registers mid idx)[1] = .zero; rw [hRegs]; rfl
        have hZB : (slotOf mid idx).zBar = .zero := by
          change (registers mid idx)[2] = .zero; rw [hRegs]; rfl
        have hZ : (slotOf mid idx).z = .zero := by
          change (registers mid idx)[0] = .zero; rw [hRegs]; rfl
        refine ⟨Or.inl hZD, ?_⟩
        rw [hZB, hZ]
    · have hAt := hFP.2.2.2.2.2.1 idx hMem
      have hZD : (slotOf mid idx).zDelta = (slotOf st idx).zDelta :=
        congrArg (·[1]) hAt.2.2
      have hZB : (slotOf mid idx).zBar = (slotOf st idx).zBar :=
        congrArg (·[2]) hAt.2.2
      have hZ : (slotOf mid idx).z = (slotOf st idx).z :=
        congrArg (·[0]) hAt.2.2
      dsimp only
      rw [hZD, hZB, hZ]
      exact ⟨hTight.zDelta row idx, hTight.zBarLeZ row idx⟩
  refine ⟨fun row idx => ?_, fun row idx => ?_⟩
  · by_cases hAct : action = row
    · subst hAct
      rw [controllerStep_row_action controller hQuiet.restart features action .zero]
      rw [hDecEq]
      set mid := (controller.learners.get action).state.learnFirstLoop ctrlCfg
        ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
          ((controller.predictAll features).get action))).sub controller.vOld)
        controller.vDelta (decayOf .discounted)
      have hMidEntry := fun slot => quiet_first_entry (controller.learners.get action).state
        history action (hQuiet.rows action) (row_unique controller action)
        (row_supported controller action) hDeltaZ hQuiet.vDelta slot
      have hEntry := quiet_entry mid features hFits hMidEntry
      have hSec := secondLoop_pointwise mid features .zero
      by_cases hMem : idx ∈ features.indices
      · have hR := (hSec.2.2.2.2.2.2 idx hMem).2.2
        have hQS := quiet_second mid idx
          (Binary32.sumFrom .zero (features.indices.map fun i => (mid.transient.z.get i).value))
          .zero (hMidEntry idx).1.beta
        have hOv := hEntry.1
        change (registers (mid.learnSecondLoop ctrlCfg features .zero).1 idx)[1] = .zero ∨
          (registers (mid.learnSecondLoop ctrlCfg features .zero).1 idx)[1] = stepWord
        rw [hR]
        simp only [hOv, Bool.false_eq_true, ite_false]
        right
        exact congrArg Slot.zDelta hQS.1
      · have hR := (hSec.2.2.2.2.2.1 idx hMem).2.2
        have hZD : (slotOf (mid.learnSecondLoop ctrlCfg features .zero).1 idx).zDelta =
            (slotOf mid idx).zDelta := congrArg (·[1]) hR
        rw [hZD]
        exact (hMidProps action idx).1
    · rw [controllerStep_row_other controller hQuiet.restart features action row hAct .zero]
      rw [hDecEq]
      exact (hMidProps row idx).1
  · by_cases hAct : action = row
    · subst hAct
      rw [controllerStep_row_action controller hQuiet.restart features action .zero]
      rw [hDecEq]
      set mid := (controller.learners.get action).state.learnFirstLoop ctrlCfg
        ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
          ((controller.predictAll features).get action))).sub controller.vOld)
        controller.vDelta (decayOf .discounted)
      have hMidEntry := fun slot => quiet_first_entry (controller.learners.get action).state
        history action (hQuiet.rows action) (row_unique controller action)
        (row_supported controller action) hDeltaZ hQuiet.vDelta slot
      have hEntry := quiet_entry mid features hFits hMidEntry
      have hSec := secondLoop_pointwise mid features .zero
      by_cases hMem : idx ∈ features.indices
      · have hR := (hSec.2.2.2.2.2.2 idx hMem).2.2
        set total := Binary32.sumFrom .zero
          (features.indices.map fun i => (mid.transient.z.get i).value)
        have hQS := quiet_second mid idx total .zero (hMidEntry idx).1.beta
        have hOv := hEntry.1
        have hZB : (slotOf (mid.learnSecondLoop ctrlCfg features .zero).1 idx).zBar =
            (slotOf mid idx).zBar.add
              (stepWord.mul ((Binary32.one.sub total).sub (slotOf mid idx).zBar)) := by
          change (registers (mid.learnSecondLoop ctrlCfg features .zero).1 idx)[2] = _
          rw [hR]
          simp only [hOv, Bool.false_eq_true, ite_false]
          exact congrArg Slot.zBar hQS.1
        have hZ : (slotOf (mid.learnSecondLoop ctrlCfg features .zero).1 idx).z =
            (slotOf mid idx).z.add (stepWord.mul (Binary32.one.sub total)) := by
          change (registers (mid.learnSecondLoop ctrlCfg features .zero).1 idx)[0] = _
          rw [hR]
          simp only [hOv, Bool.false_eq_true, ite_false]
          exact congrArg Slot.z hQS.1
        rw [hZB, hZ]
        have hS := (hMidEntry idx).1
        have hCompSm : Small (Binary32.one.sub total) := hEntry.2.1
        have hCompLo : 0 ≤ numerical32 (Binary32.one.sub total) := hEntry.2.2.1
        have hCompHi : numerical32 (Binary32.one.sub total) ≤ 1 := hEntry.2.2.2.1
        have hZBSm : Small (slotOf mid idx).zBar :=
          small_between hS.zBarFinite small_zero small_one
            (by rw [zero_value]; exact hS.zBarLow) (by rw [one_value]; exact hS.zBarHigh)
        have hZSm : Small (slotOf mid idx).z :=
          small_between hS.zFinite small_zero (small_bound .discounted)
            (by rw [zero_value]; exact hS.zLow) hS.zHigh
        have hSub := sub_small hCompSm hZBSm
        have hSubLe : numerical32 ((Binary32.one.sub total).sub (slotOf mid idx).zBar) ≤
            numerical32 (Binary32.one.sub total) :=
          hSub.2.mono (exact_word hCompSm.1) (by linarith [hS.zBarLow])
        have hSubSm : Small ((Binary32.one.sub total).sub (slotOf mid idx).zBar) := by
          refine ⟨hSub.1, abs_le.mpr ⟨?_, ?_⟩⟩
          · have hM : numerical32 minusFour ≤
                numerical32 ((Binary32.one.sub total).sub (slotOf mid idx).zBar) :=
              (exact_word (by decide : minusFour.Finite)).mono hSub.2
                (by rw [minusFour_value]; linarith [hCompLo, hS.zBarHigh])
            rw [minusFour_value] at hM
            exact hM
          · linarith [hSubLe, hCompHi]
        have hMul1 := mul_small small_step hSubSm
        have hMul2 := mul_small small_step hCompSm
        have hMulLe : numerical32 (stepWord.mul ((Binary32.one.sub total).sub
              (slotOf mid idx).zBar)) ≤
            numerical32 (stepWord.mul (Binary32.one.sub total)) :=
          hMul1.2.mono hMul2.2 (mul_le_mul_of_nonneg_left hSubLe step_nonneg)
        have hMul1Sm : Small (stepWord.mul ((Binary32.one.sub total).sub
            (slotOf mid idx).zBar)) := by
          refine ⟨hMul1.1, abs_le.mpr ⟨?_, ?_⟩⟩
          · have hM := (exact_word (by decide : minusFour.Finite)).mono hMul1.2 (by
              rw [minusFour_value]
              have hS1 := (abs_le.mp hSubSm.2).1
              nlinarith [step_nonneg, step_le_one])
            rw [minusFour_value] at hM
            exact hM
          · have hM := hMul1.2.mono (exact_word (by decide : four.Finite)) (by
              rw [four_value]
              have hS2 := (abs_le.mp hSubSm.2).2
              nlinarith [step_nonneg, step_le_one])
            rw [four_value] at hM
            exact hM
        have hMul2Sm : Small (stepWord.mul (Binary32.one.sub total)) :=
          small_between hMul2.1 small_zero small_step
            (by rw [zero_value]; exact mul_nonneg' small_step hCompSm step_nonneg hCompLo)
            (mul_le_self small_step hCompSm step_nonneg hCompHi)
        exact add_mono hZBSm hMul1Sm hZSm hMul2Sm (hMidProps action idx).2 hMulLe
      · have hR := (hSec.2.2.2.2.2.1 idx hMem).2.2
        have hZB : (slotOf (mid.learnSecondLoop ctrlCfg features .zero).1 idx).zBar =
            (slotOf mid idx).zBar := congrArg (·[2]) hR
        have hZ : (slotOf (mid.learnSecondLoop ctrlCfg features .zero).1 idx).z =
            (slotOf mid idx).z := congrArg (·[0]) hR
        rw [hZB, hZ]
        exact (hMidProps action idx).2
    · rw [controllerStep_row_other controller hQuiet.restart features action row hAct .zero]
      rw [hDecEq]
      exact (hMidProps row idx).2

theorem ctrlInEnv_of_ctrlQuiet {dim : Dimension} {actions : Nat}
    {history : List (Laid dim actions)}
    {controller : Features.Controller ctrlCfg dim actions}
    (band : BetaBand)
    (hQuiet : CtrlQuiet .discounted controller history)
    (hTight : CtrlQuietTight controller) :
    CtrlInEnv band PostRewardEnv.ofQuiet controller := by
  refine ⟨hQuiet.restart, zero_finite hQuiet.vOld, ?_, zero_finite hQuiet.vDelta, ?_,
    fun row => (hQuiet.rows row).rails, fun row idx => ?_⟩
  · rw [zero_reads hQuiet.vOld]; simp [PostRewardEnv.ofQuiet]
  · rw [zero_reads hQuiet.vDelta]; simp [PostRewardEnv.ofQuiet]
  · have hS := (hQuiet.rows row).slots idx
    refine ⟨zero_finite hS.weight, by rw [zero_reads hS.weight]; simp [PostRewardEnv.ofQuiet],
      by rw [hS.beta]; decide, by rw [hS.beta]; simp [PostRewardEnv.ofQuiet],
      hS.zFinite, hS.zLow, le_trans hS.zHigh band.trace_in_band,
      hS.zBarFinite, hS.zBarLow,
      le_trans (hTight.zBarLeZ row idx) (le_trans hS.zHigh band.trace_in_band),
      hS.zDelta, ?_, ?_, ?_, ?_, ?_,
      zero_finite hS.deltaWeight, by rw [zero_reads hS.deltaWeight]; simp [PostRewardEnv.ofQuiet],
      zero_finite hS.h, by rw [zero_reads hS.h]; simp [PostRewardEnv.ofQuiet],
      zero_finite hS.hOld, by rw [zero_reads hS.hOld]; simp [PostRewardEnv.ofQuiet],
      zero_finite hS.hTemp, by rw [zero_reads hS.hTemp]; simp [PostRewardEnv.ofQuiet],
      zero_finite hS.p, by rw [zero_reads hS.p]; simp [PostRewardEnv.ofQuiet]⟩
    · rcases hTight.zDelta row idx with h0 | hSt
      · rw [h0, zero_value]
      · rw [hSt]; exact step_nonneg
    · rcases hTight.zDelta row idx with h0 | hSt
      · rw [h0, zero_value]; linarith [band.alphaLo_pos, band.alpha_ordered]
      · rw [hSt]; exact band.step_in_band
    · rcases hS.referenceLegal with h0 | hSt
      · rw [h0]; decide
      · rw [hSt]; exact small_step.1
    · rcases hS.referenceLegal with h0 | hSt
      · rw [h0, zero_value]
      · rw [hSt]; exact step_nonneg
    · rcases hS.referenceLegal with h0 | hSt
      · rw [h0, zero_value]; linarith [band.alphaLo_pos, band.alpha_ordered]
      · rw [hSt]; exact band.step_in_band

private theorem slotInEnv_cleared (band : BetaBand) (env : PostRewardEnv)
    (hDW : 0 ≤ env.dwMax) (hH : 0 ≤ env.hMax) (hP : 0 ≤ env.pMax)
    (slot : Slot) (hWFin : slot.weight.Finite) (hWBd : |numerical32 slot.weight| ≤ env.wMax)
    (hBFin : slot.beta.Finite)
    (hBBd : |numerical32 slot.beta - numerical32 logStepWord| ≤ env.betaRad)
    (hClr : slot.regs = Vector.replicate 9 .zero) :
    SlotInEnv band env slot := by
  obtain ⟨w, b, regs⟩ := slot
  simp only at hWFin hWBd hBFin hBBd hClr
  subst hClr
  have hZF : Binary32.zero.Finite := by decide
  have hAlphaPos : 0 ≤ band.alphaHi := by linarith [band.alphaLo_pos, band.alpha_ordered]
  refine ⟨hWFin, hWBd, hBFin, hBBd,
    hZF, by change 0 ≤ numerical32 .zero; rw [zero_value],
      by change numerical32 .zero ≤ _; rw [zero_value]; exact band.zCap_nonneg,
    hZF, by change 0 ≤ numerical32 .zero; rw [zero_value],
      by change numerical32 .zero ≤ _; rw [zero_value]; exact band.zCap_nonneg,
    hZF, by change 0 ≤ numerical32 .zero; rw [zero_value],
      by change numerical32 .zero ≤ _; rw [zero_value]; exact hAlphaPos,
    hZF, by change 0 ≤ numerical32 .zero; rw [zero_value],
      by change numerical32 .zero ≤ _; rw [zero_value]; exact hAlphaPos,
    hZF, by change |numerical32 .zero| ≤ _; rw [zero_value, abs_zero]; exact hDW,
    hZF, by change |numerical32 .zero| ≤ _; rw [zero_value, abs_zero]; exact hH,
    hZF, by change |numerical32 .zero| ≤ _; rw [zero_value, abs_zero]; exact hH,
    hZF, by change |numerical32 .zero| ≤ _; rw [zero_value, abs_zero]; exact hH,
    hZF, by change |numerical32 .zero| ≤ _; rw [zero_value, abs_zero]; exact hP⟩

private theorem ctrlInEnv_firstLoop_elem {dim : Dimension}
    (band : BetaBand) (L : ℕ) (R : ℚ) (env : PostRewardEnv)
    (hAdm : env.Admissible band L R)
    (st : NumericState ctrlCfg dim) (hRails : st.rails = StepSizeRails.ofConfig ctrlCfg)
    (idx : FeatIdx dim) (hSlot : SlotInEnv band env (slotOf st idx))
    (delta vDelta : Binary32)
    (hDeltaFin : delta.Finite) (hDeltaBd : |numerical32 delta| ≤ env.deltaBound L R)
    (hVDFin : vDelta.Finite) (hVDBd : |numerical32 vDelta| ≤ env.vDeltaMax) :
    let env' := env.next band L R
    let elem := (st.firstLoopElement idx delta vDelta (decayOf .discounted)).1
    let exactD := exactWeightDelta (numerical32 delta)
      (numerical32 (slotOf st idx).z) (numerical32 (slotOf st idx).zDelta)
      (numerical32 vDelta)
    |numerical32 (elem.weights.get idx).value -
      (numerical32 (st.weights.get idx).value + exactD)| ≤ 4 * ulpHalf 6 ∧
    (elem.weights.get idx).value.Finite ∧
    |numerical32 (elem.weights.get idx).value| ≤ env'.wMax ∧
    (elem.beta.get idx).value.Finite ∧
    |numerical32 (elem.beta.get idx).value - numerical32 logStepWord| ≤ env'.betaRad ∧
    (slotOf elem idx).z.Finite ∧ 0 ≤ numerical32 (slotOf elem idx).z ∧
      numerical32 (slotOf elem idx).z ≤ band.zDecCap ∧
    (slotOf elem idx).zBar.Finite ∧ 0 ≤ numerical32 (slotOf elem idx).zBar ∧
      numerical32 (slotOf elem idx).zBar ≤ band.zDecCap ∧
    (slotOf elem idx).zDelta = .zero ∧
    (slotOf elem idx).lastAlpha = (slotOf st idx).lastAlpha ∧
    (slotOf elem idx).deltaWeight.Finite ∧
      |numerical32 (slotOf elem idx).deltaWeight| ≤ env'.dwMax ∧
    (slotOf elem idx).h.Finite ∧
      |numerical32 (slotOf elem idx).h| ≤
        env.hMax + env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax +
          4 * ulpHalf 6 ∧
    (slotOf elem idx).hOld = (slotOf st idx).h ∧
    (slotOf elem idx).hTemp = (slotOf elem idx).h ∧
    (slotOf elem idx).p.Finite ∧
      |numerical32 (slotOf elem idx).p| ≤ (8911 / 10000 : ℚ) * env.pMax + ulpHalf 6 := by
  dsimp only
  set u := ulpHalf 6
  set dM := env.deltaBound L R
  set z := (slotOf st idx).z
  set zd := (slotOf st idx).zDelta
  set zBar := (slotOf st idx).zBar
  set w := (slotOf st idx).weight
  set h := (slotOf st idx).h
  set hTemp := (slotOf st idx).hTemp
  set p := (slotOf st idx).p
  have hU : 0 ≤ u := ulpHalf_nonneg 6
  have hU0 : 0 ≤ ulpHalf 0 := ulpHalf_nonneg 0
  have hU10 : 0 ≤ ulpHalf 10 := ulpHalf_nonneg 10
  have hAlphaPos : 0 ≤ band.alphaHi := by linarith [band.alphaLo_pos, band.alpha_ordered]
  have hBetaRadLe : env.betaRad ≤ band.betaRadCap := by
    have hNext := hAdm.betaFits
    have hNonnegM : 0 ≤ (band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) *
        env.pMax + u := by
      have hDM : 0 ≤ dM := by
        unfold dM PostRewardEnv.deltaBound PostRewardEnv.vBound
        have h1 : 0 ≤ (L : ℚ) * (env.wMax + u) := mul_nonneg (Nat.cast_nonneg L)
          (by linarith [hAdm.nonnegW])
        linarith [hAdm.nonnegR, hAdm.nonnegVOld]
      have hMR : 0 ≤ band.metaRatioCap := by
        have hDiv : 0 ≤ (1001 / 1000000 : ℚ) / band.alphaLo :=
          div_nonneg (by norm_num) (le_of_lt band.alphaLo_pos)
        linarith [band.metaRatio_ok]
      have hProd : 0 ≤ band.metaRatioCap * (dM + env.vDeltaMax + u) :=
        mul_nonneg hMR (by linarith [hAdm.nonnegVDelta])
      have hP : 0 ≤ (band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) * env.pMax :=
        mul_nonneg (by linarith) hAdm.nonnegP
      linarith
    change env.betaRad + ((band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) *
      env.pMax + u) + u ≤ band.betaRadCap at hNext
    linarith
  have hDMPos : 0 ≤ dM := by
    unfold dM PostRewardEnv.deltaBound PostRewardEnv.vBound
    have h1 : 0 ≤ (L : ℚ) * (env.wMax + u) := mul_nonneg (Nat.cast_nonneg L)
      (by linarith [hAdm.nonnegW])
    linarith [hAdm.nonnegR, hAdm.nonnegVOld]
  have hProd1 : |numerical32 delta * numerical32 z| < (2 : ℚ) ^ (6 : Int) := by
    rw [abs_mul, abs_of_nonneg hSlot.zLo]
    have hLe := mul_le_mul hDeltaBd hSlot.zHi hSlot.zLo hDMPos
    have hSub : dM * band.zCap ≤ dM * 1 := mul_le_mul_of_nonneg_left
      (by linarith [band.zCap_le_one]) hDMPos
    norm_num; linarith [hAdm.deltaFits]
  have hProd2 : |numerical32 zd * numerical32 vDelta| < (2 : ℚ) ^ (6 : Int) := by
    rw [abs_mul, abs_of_nonneg hSlot.zDeltaLo]
    have hLe := mul_le_mul hSlot.zDeltaHi hVDBd (abs_nonneg _) hAlphaPos
    have hSub : band.alphaHi * env.vDeltaMax ≤ 1 * env.vDeltaMax :=
      mul_le_mul_of_nonneg_right (by linarith [band.alphaHi_le_one]) hAdm.nonnegVDelta
    have hV : env.vDeltaMax < 60 := by linarith [hAdm.diffFits]
    norm_num; linarith
  have hExactBd : |exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd)
      (numerical32 vDelta)| ≤ dM * band.zCap + band.alphaHi * env.vDeltaMax := by
    unfold exactWeightDelta
    have hT := abs_sub (numerical32 delta * numerical32 z) (numerical32 zd * numerical32 vDelta)
    rw [abs_mul, abs_mul, abs_of_nonneg hSlot.zLo, abs_of_nonneg hSlot.zDeltaLo] at hT
    have h1 := mul_le_mul hDeltaBd hSlot.zHi hSlot.zLo hDMPos
    have h2 := mul_le_mul hSlot.zDeltaHi hVDBd (abs_nonneg _) hAlphaPos
    linarith
  have hSubCap : |exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd)
      (numerical32 vDelta)| + 2 * u < (2 : ℚ) ^ (6 : Int) := by
    have hNextW := hAdm.wFits
    change env.wMax + (dM * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u) + u ≤ 60 at hNextW
    norm_num; linarith [hAdm.nonnegW]
  have hRawCap : |numerical32 w + exactWeightDelta (numerical32 delta) (numerical32 z)
      (numerical32 zd) (numerical32 vDelta)| + 3 * u < (2 : ℚ) ^ (6 : Int) := by
    have hT := abs_add_le (numerical32 w)
      (exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd) (numerical32 vDelta))
    have hNextW := hAdm.wFits
    change env.wMax + (dM * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u) + u ≤ 60 at hNextW
    norm_num; linarith [hSlot.wBd]
  have hDomBds : numerical32 ctrlCfg.rule.domain.range.lower ≤ -64 ∧
      64 ≤ numerical32 ctrlCfg.rule.domain.range.upper := by
    have hLo := (ctrlCfg_domain_contains ⟨0xc2800000⟩
      (by change |(-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)| ≤ 64; norm_num)).1
    have hHi := (ctrlCfg_domain_contains ⟨0x42800000⟩
      (by change |(1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)| ≤ 64; norm_num)).2
    have h1 : numerical32 ⟨0xc2800000⟩ = -64 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
    have h2 : numerical32 ⟨0x42800000⟩ = 64 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
    rw [h1] at hLo; rw [h2] at hHi
    exact ⟨hLo, hHi⟩
  have hNextWLe60 : env.wMax + (dM * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u) + u ≤ 60 :=
    hAdm.wFits
  have hWApprox := firstLoopElement_weight_approx st idx delta vDelta (decayOf .discounted)
    6 (by omega) hDeltaFin hVDFin hSlot.zFin hSlot.zDeltaFin hProd1 hProd2 hSubCap hRawCap
    (by
      have h1 := (abs_le.mp hSlot.wBd).1
      have h2 := (abs_le.mp hExactBd).1
      change numerical32 ctrlCfg.rule.domain.range.lower ≤
        numerical32 w + exactWeightDelta (numerical32 delta) (numerical32 z)
          (numerical32 zd) (numerical32 vDelta) - 4 * u
      linarith [hDomBds.1])
    (by
      have h1 := (abs_le.mp hSlot.wBd).2
      have h2 := (abs_le.mp hExactBd).2
      change numerical32 w + exactWeightDelta (numerical32 delta) (numerical32 z)
          (numerical32 zd) (numerical32 vDelta) + 4 * u ≤
        numerical32 ctrlCfg.rule.domain.range.upper
      linarith [hDomBds.2])
  obtain ⟨hDwFin, hRawFin, hDwErr, hElemW, hNotClip, hWErr⟩ := hWApprox
  have hWBd' : |numerical32 ((st.firstLoopElement idx delta vDelta
      (decayOf .discounted)).1.weights.get idx).value| ≤ (env.next band L R).wMax := by
    have hTri := abs_add_le
      (numerical32 ((st.firstLoopElement idx delta vDelta
        (decayOf .discounted)).1.weights.get idx).value -
        (numerical32 w + exactWeightDelta (numerical32 delta) (numerical32 z)
          (numerical32 zd) (numerical32 vDelta)))
      (numerical32 w + exactWeightDelta (numerical32 delta) (numerical32 z)
        (numerical32 zd) (numerical32 vDelta))
    rw [sub_add_cancel] at hTri
    have hT2 := abs_add_le (numerical32 w)
      (exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd) (numerical32 vDelta))
    change _ ≤ env.wMax + (dM * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u) + u
    have hWErr' : |numerical32 ((st.firstLoopElement idx delta vDelta
          (decayOf .discounted)).1.weights.get idx).value -
        (numerical32 w + exactWeightDelta (numerical32 delta) (numerical32 z)
          (numerical32 zd) (numerical32 vDelta))| ≤ 4 * u := hWErr
    linarith [hSlot.wBd, hExactBd, hWErr']
  have hDwBd' : |numerical32 ((delta.mul z).sub (zd.mul vDelta))| ≤ (env.next band L R).dwMax := by
    have hTri := abs_add_le
      (numerical32 ((delta.mul z).sub (zd.mul vDelta)) -
        exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd) (numerical32 vDelta))
      (exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd) (numerical32 vDelta))
    rw [sub_add_cancel] at hTri
    have hDwErr' : |numerical32 ((delta.mul z).sub (zd.mul vDelta)) -
        exactWeightDelta (numerical32 delta) (numerical32 z) (numerical32 zd)
          (numerical32 vDelta)| ≤ 3 * u := hDwErr
    change _ ≤ dM * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u
    linarith [hDwErr', hExactBd]
  have hStepAlpha : st.stepSize idx = Portable.exp (st.beta.get idx).value := by
    rw [st.stepSize_eq]; rfl
  have hExp := band.exp_in_band (st.beta.get idx).value hSlot.betaFin
    (le_trans hSlot.betaBd hBetaRadLe)
  have hAlphaNe : numerical32 (st.stepSize idx) ≠ 0 := by
    rw [hStepAlpha]; linarith [hExp.2.1, band.alphaLo_pos]
  have hRatio : |numerical32 ctrlCfg.metaStep / numerical32 (st.stepSize idx)| <
      (2 : ℚ) ^ (6 : Int) := by
    rw [hStepAlpha, abs_of_nonneg (div_nonneg ctrlCfg_metaStep_bounds.2.1
      (by linarith [hExp.2.1, band.alphaLo_pos]))]
    have hLe : numerical32 ctrlCfg.metaStep / numerical32 (Portable.exp (st.beta.get idx).value) ≤
        (1001 / 1000000 : ℚ) / band.alphaLo :=
      div_le_div₀ (by norm_num) ctrlCfg_metaStep_bounds.2.2 band.alphaLo_pos hExp.2.1
    norm_num
    linarith [band.metaRatio_lt]
  have hDiv := binary32_div_strict_error ctrlCfg.metaStep (st.stepSize idx)
    ctrlCfg_metaStep_bounds.1 (by rw [hStepAlpha]; exact hExp.1) hAlphaNe 6 (by omega) hRatio
  have hDivBd : |numerical32 (ctrlCfg.metaStep.div (st.stepSize idx))| ≤ band.metaRatioCap := by
    have hTri := abs_add_le
      (numerical32 (ctrlCfg.metaStep.div (st.stepSize idx)) -
        numerical32 ctrlCfg.metaStep / numerical32 (st.stepSize idx))
      (numerical32 ctrlCfg.metaStep / numerical32 (st.stepSize idx))
    rw [sub_add_cancel] at hTri
    have hPos : 0 ≤ numerical32 ctrlCfg.metaStep / numerical32 (st.stepSize idx) :=
      div_nonneg ctrlCfg_metaStep_bounds.2.1
        (by rw [hStepAlpha]; linarith [hExp.2.1, band.alphaLo_pos])
    rw [abs_of_nonneg hPos] at hTri
    have hLe : numerical32 ctrlCfg.metaStep / numerical32 (st.stepSize idx) ≤
        (1001 / 1000000 : ℚ) / band.alphaLo := by
      rw [hStepAlpha]
      exact div_le_div₀ (by norm_num) ctrlCfg_metaStep_bounds.2.2 band.alphaLo_pos hExp.2.1
    have hM := band.metaRatio_ok
    unfold ulpHalf at hM
    linarith [hDiv.2]
  have hSubDv := binary32_sub_strict_error delta vDelta hDeltaFin hVDFin 6 (by omega) (by
    have hT := abs_sub (numerical32 delta) (numerical32 vDelta)
    norm_num; linarith [hAdm.diffFits])
  have hSubDvBd : |numerical32 (delta.sub vDelta)| ≤ dM + env.vDeltaMax + u := by
    have hTri := abs_add_le
      (numerical32 (delta.sub vDelta) - (numerical32 delta - numerical32 vDelta))
      (numerical32 delta - numerical32 vDelta)
    rw [sub_add_cancel] at hTri
    have hT := abs_sub (numerical32 delta) (numerical32 vDelta)
    unfold u ulpHalf; linarith [hSubDv.2]
  have hMRNonneg : 0 ≤ band.metaRatioCap := le_trans (abs_nonneg _) hDivBd
  have hMProd1 := binary32_mul_strict_error (ctrlCfg.metaStep.div (st.stepSize idx))
    (delta.sub vDelta) hDiv.1 hSubDv.1 10 (by omega) (by
    rw [abs_mul]
    have hLe := mul_le_mul hDivBd hSubDvBd (abs_nonneg _) hMRNonneg
    norm_num; linarith [hAdm.metaProdFits])
  have hMProd1Bd : |numerical32 ((ctrlCfg.metaStep.div (st.stepSize idx)).mul
      (delta.sub vDelta))| ≤ band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10 := by
    have hTri := abs_add_le
      (numerical32 ((ctrlCfg.metaStep.div (st.stepSize idx)).mul (delta.sub vDelta)) -
        numerical32 (ctrlCfg.metaStep.div (st.stepSize idx)) *
          numerical32 (delta.sub vDelta))
      (numerical32 (ctrlCfg.metaStep.div (st.stepSize idx)) * numerical32 (delta.sub vDelta))
    rw [sub_add_cancel, abs_mul] at hTri
    have hLe := mul_le_mul hDivBd hSubDvBd (abs_nonneg _) hMRNonneg
    unfold ulpHalf; linarith [hMProd1.2]
  have hMProd2 := binary32_mul_strict_error
    ((ctrlCfg.metaStep.div (st.stepSize idx)).mul (delta.sub vDelta)) p
    hMProd1.1 hSlot.pFin 6 (by omega) (by
    rw [abs_mul]
    have hLe := mul_le_mul hMProd1Bd hSlot.pBd (abs_nonneg _)
      (le_trans (abs_nonneg _) hMProd1Bd)
    norm_num; linarith [hAdm.metaDeltaFits])
  set metaDelta := ((ctrlCfg.metaStep.div (st.stepSize idx)).mul (delta.sub vDelta)).mul p
  have hMDBd : |numerical32 metaDelta| ≤
      (band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) * env.pMax + u := by
    have hTri := abs_add_le
      (numerical32 metaDelta -
        numerical32 ((ctrlCfg.metaStep.div (st.stepSize idx)).mul (delta.sub vDelta)) *
          numerical32 p)
      (numerical32 ((ctrlCfg.metaStep.div (st.stepSize idx)).mul (delta.sub vDelta)) *
        numerical32 p)
    rw [sub_add_cancel, abs_mul] at hTri
    have hPBdP : |numerical32 p| ≤ env.pMax := hSlot.pBd
    have hLe := mul_le_mul hMProd1Bd hPBdP (abs_nonneg _)
      (le_trans (abs_nonneg _) hMProd1Bd)
    have hME : |numerical32 metaDelta -
        numerical32 ((ctrlCfg.metaStep.div (st.stepSize idx)).mul (delta.sub vDelta)) *
          numerical32 p| ≤ u := hMProd2.2
    linarith
  have hBetaAdd := binary32_add_finite_strict_error (st.beta.get idx).value metaDelta
    hSlot.betaFin hMProd2.1 6 (by omega) (by
    have hT1 := abs_add_le (numerical32 (st.beta.get idx).value) (numerical32 metaDelta)
    have hB := abs_le.mp hSlot.betaBd
    rw [slotOf_beta, logStepWord_value] at hB
    have hBAbs : |numerical32 (st.beta.get idx).value| ≤ 12 := by
      have hR := band.beta_in_rails
      rw [logStepWord_value] at hR
      rw [abs_le]; constructor <;> linarith [hB.1, hB.2, hBetaRadLe]
    have hNextB := hAdm.betaFits
    change env.betaRad + ((band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) *
      env.pMax + u) + u ≤ band.betaRadCap at hNextB
    have hBRNN : 0 ≤ env.betaRad := le_trans (abs_nonneg _) hSlot.betaBd
    have hCap4 : band.betaRadCap ≤ 4 := by
      linarith [band.beta_in_rails.1, band.beta_in_rails.2]
    norm_num; linarith [hMDBd, hNextB, hBRNN, hCap4, hU])
  have hSteppedRad : |numerical32 ((st.beta.get idx).value.add metaDelta) -
      numerical32 logStepWord| ≤ (env.next band L R).betaRad := by
    have hEq : numerical32 ((st.beta.get idx).value.add metaDelta) - numerical32 logStepWord =
        (numerical32 ((st.beta.get idx).value.add metaDelta) -
          (numerical32 (st.beta.get idx).value + numerical32 metaDelta)) +
        ((numerical32 (st.beta.get idx).value - numerical32 logStepWord) +
          numerical32 metaDelta) := by ring
    have hT1 := abs_add_le
      (numerical32 ((st.beta.get idx).value.add metaDelta) -
        (numerical32 (st.beta.get idx).value + numerical32 metaDelta))
      ((numerical32 (st.beta.get idx).value - numerical32 logStepWord) + numerical32 metaDelta)
    have hT2 := abs_add_le (numerical32 (st.beta.get idx).value - numerical32 logStepWord)
      (numerical32 metaDelta)
    rw [← hEq] at hT1
    have hSB : |numerical32 (st.beta.get idx).value - numerical32 logStepWord| ≤ env.betaRad :=
      hSlot.betaBd
    change _ ≤ env.betaRad + ((band.metaRatioCap * (dM + env.vDeltaMax + u) + ulpHalf 10) *
      env.pMax + u) + u
    have hBErr : |numerical32 ((st.beta.get idx).value.add metaDelta) -
        (numerical32 (st.beta.get idx).value + numerical32 metaDelta)| ≤ u := hBetaAdd.2
    linarith [hMDBd]
  have hSteppedRails : (StepSizeRails.ofConfig ctrlCfg).range.Contains
      ((st.beta.get idx).value.add metaDelta) := by
    have hSides := abs_le.mp (le_trans hSteppedRad hAdm.betaFits)
    exact ctrlCfg_rails_contains _ hBetaAdd.1
      (by linarith [band.beta_in_rails.1]) (by linarith [band.beta_in_rails.2])
  have hProjBeta : (LogStepSize.project st.rails
      ((st.beta.get idx).value.add metaDelta)).value =
      (st.beta.get idx).value.add metaDelta := by
    have hAux : ∀ (r : StepSizeRails ctrlCfg) (x : Binary32),
        r = StepSizeRails.ofConfig ctrlCfg →
        (StepSizeRails.ofConfig ctrlCfg).range.Contains x →
        (LogStepSize.project r x).value = x := by
      intro r x hr hc
      subst hr
      exact Interval32.saturate_identity _ _ hc
    exact hAux st.rails _ hRails hSteppedRails
  have hDec := ctrlCfg_decay_bounds
  have hZSm : Small z := ⟨hSlot.zFin, by
    rw [abs_of_nonneg hSlot.zLo]; linarith [hSlot.zHi, band.zCap_le_one]⟩
  have hZBarSm : Small zBar := ⟨hSlot.zBarFin, by
    rw [abs_of_nonneg hSlot.zBarLo]; linarith [hSlot.zBarHi, band.zCap_le_one]⟩
  have hZMul := binary32_mul_strict_error z (decayOf .discounted) hSlot.zFin hDec.1
    0 (by omega) (by
    rw [abs_mul, abs_of_nonneg hSlot.zLo, abs_of_nonneg (by linarith [hDec.2.1])]
    have hLe := mul_le_mul hSlot.zHi hDec.2.2 (by linarith [hDec.2.1]) band.zCap_nonneg
    norm_num; linarith [band.zCap_le_one])
  have hZMulLo : 0 ≤ numerical32 (z.mul (decayOf .discounted)) :=
    mul_nonneg' hZSm (small_decay .discounted) hSlot.zLo (decay_nonneg .discounted)
  have hZMulHi : numerical32 (z.mul (decayOf .discounted)) ≤ band.zDecCap := by
    have hHi := (abs_le.mp hZMul.2).2
    have hLe := mul_le_mul hSlot.zHi hDec.2.2 (by linarith [hDec.2.1]) band.zCap_nonneg
    have hZDO := band.zDec_ok
    unfold ulpHalf at hZDO
    linarith
  have hZBMul := binary32_mul_strict_error zBar (decayOf .discounted) hSlot.zBarFin hDec.1
    0 (by omega) (by
    rw [abs_mul, abs_of_nonneg hSlot.zBarLo, abs_of_nonneg (by linarith [hDec.2.1])]
    have hLe := mul_le_mul hSlot.zBarHi hDec.2.2 (by linarith [hDec.2.1]) band.zCap_nonneg
    norm_num; linarith [band.zCap_le_one])
  have hZBMulLo : 0 ≤ numerical32 (zBar.mul (decayOf .discounted)) :=
    mul_nonneg' hZBarSm (small_decay .discounted) hSlot.zBarLo (decay_nonneg .discounted)
  have hZBMulHi : numerical32 (zBar.mul (decayOf .discounted)) ≤ band.zDecCap := by
    have hHi := (abs_le.mp hZBMul.2).2
    have hLe := mul_le_mul hSlot.zBarHi hDec.2.2 (by linarith [hDec.2.1]) band.zCap_nonneg
    have hZDO := band.zDec_ok
    unfold ulpHalf at hZDO
    linarith
  set hMidCap := env.hMax + dM * band.zCap + band.alphaHi * env.vDeltaMax + 4 * u
  have hMidLe60 : hMidCap < 60 := by
    have hHF := hAdm.hFits
    change (101 / 100 : ℚ) * hMidCap + 4 * u < 60 at hHF
    have hMNN : 0 ≤ hMidCap := by
      have h1 : 0 ≤ dM * band.zCap := mul_nonneg hDMPos band.zCap_nonneg
      have h2 : 0 ≤ band.alphaHi * env.vDeltaMax := mul_nonneg hAlphaPos hAdm.nonnegVDelta
      linarith [hAdm.nonnegH]
    linarith
  have hDZB := binary32_mul_strict_error delta zBar hDeltaFin hSlot.zBarFin 6 (by omega) (by
    rw [abs_mul, abs_of_nonneg hSlot.zBarLo]
    have hLe := mul_le_mul hDeltaBd hSlot.zBarHi hSlot.zBarLo hDMPos
    have hSub : dM * band.zCap ≤ dM * 1 := mul_le_mul_of_nonneg_left
      (by linarith [band.zCap_le_one]) hDMPos
    norm_num; linarith [hAdm.deltaFits])
  have hDZBBd : |numerical32 (delta.mul zBar)| ≤ dM * band.zCap + u := by
    have hTri := abs_add_le
      (numerical32 (delta.mul zBar) - numerical32 delta * numerical32 zBar)
      (numerical32 delta * numerical32 zBar)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hSlot.zBarLo] at hTri
    have hLe := mul_le_mul hDeltaBd hSlot.zBarHi hSlot.zBarLo hDMPos
    unfold u ulpHalf; linarith [hDZB.2]
  have hHAdd := binary32_add_finite_strict_error hTemp (delta.mul zBar)
    hSlot.hTempFin hDZB.1 6 (by omega) (by
    have hT := abs_add_le (numerical32 hTemp) (numerical32 (delta.mul zBar))
    have h2 : 0 ≤ band.alphaHi * env.vDeltaMax := mul_nonneg hAlphaPos hAdm.nonnegVDelta
    norm_num; linarith [hSlot.hTempBd, hDZBBd, hMidLe60])
  have hHAddBd : |numerical32 (hTemp.add (delta.mul zBar))| ≤
      env.hMax + dM * band.zCap + 2 * u := by
    have hTri := abs_add_le
      (numerical32 (hTemp.add (delta.mul zBar)) -
        (numerical32 hTemp + numerical32 (delta.mul zBar)))
      (numerical32 hTemp + numerical32 (delta.mul zBar))
    rw [sub_add_cancel] at hTri
    have hT := abs_add_le (numerical32 hTemp) (numerical32 (delta.mul zBar))
    unfold u ulpHalf at hDZBBd ⊢; linarith [hHAdd.2, hSlot.hTempBd]
  have hZDVD := binary32_mul_strict_error zd vDelta hSlot.zDeltaFin hVDFin 6 (by omega) hProd2
  have hZDVDBd : |numerical32 (zd.mul vDelta)| ≤ band.alphaHi * env.vDeltaMax + u := by
    have hTri := abs_add_le
      (numerical32 (zd.mul vDelta) - numerical32 zd * numerical32 vDelta)
      (numerical32 zd * numerical32 vDelta)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hSlot.zDeltaLo] at hTri
    have hLe := mul_le_mul hSlot.zDeltaHi hVDBd (abs_nonneg _) hAlphaPos
    unfold u ulpHalf; linarith [hZDVD.2]
  have hNextH := binary32_sub_strict_error (hTemp.add (delta.mul zBar)) (zd.mul vDelta)
    hHAdd.1 hZDVD.1 6 (by omega) (by
    have hT := abs_sub (numerical32 (hTemp.add (delta.mul zBar))) (numerical32 (zd.mul vDelta))
    norm_num; linarith [hHAddBd, hZDVDBd, hMidLe60])
  have hNextHBd : |numerical32 ((hTemp.add (delta.mul zBar)).sub (zd.mul vDelta))| ≤ hMidCap := by
    have hTri := abs_add_le
      (numerical32 ((hTemp.add (delta.mul zBar)).sub (zd.mul vDelta)) -
        (numerical32 (hTemp.add (delta.mul zBar)) - numerical32 (zd.mul vDelta)))
      (numerical32 (hTemp.add (delta.mul zBar)) - numerical32 (zd.mul vDelta))
    rw [sub_add_cancel] at hTri
    have hT := abs_sub (numerical32 (hTemp.add (delta.mul zBar))) (numerical32 (zd.mul vDelta))
    unfold hMidCap u ulpHalf at hHAddBd hZDVDBd ⊢
    linarith [hNextH.2]
  have hDecAbs : |numerical32 (decayOf .discounted)| = numerical32 (decayOf .discounted) :=
    abs_of_nonneg (by linarith [hDec.2.1])
  have hPBdP : |numerical32 p| ≤ env.pMax := hSlot.pBd
  have hPMul := binary32_mul_strict_error p (decayOf .discounted) hSlot.pFin hDec.1
    6 (by omega) (by
    rw [abs_mul, hDecAbs]
    have hLe := mul_le_mul hPBdP hDec.2.2 (by linarith [hDec.2.1]) hAdm.nonnegP
    have hPF := hAdm.pFits
    change (8911 / 10000 : ℚ) * env.pMax + hMidCap + 2 * u < 60 at hPF
    have hMNN : 0 ≤ hMidCap := by
      have h1 : 0 ≤ dM * band.zCap := mul_nonneg hDMPos band.zCap_nonneg
      have h2 : 0 ≤ band.alphaHi * env.vDeltaMax := mul_nonneg hAlphaPos hAdm.nonnegVDelta
      linarith [hAdm.nonnegH]
    norm_num; linarith)
  have hPMulBd : |numerical32 (p.mul (decayOf .discounted))| ≤
      (8911 / 10000 : ℚ) * env.pMax + u := by
    have hTri := abs_add_le
      (numerical32 (p.mul (decayOf .discounted)) -
        numerical32 p * numerical32 (decayOf .discounted))
      (numerical32 p * numerical32 (decayOf .discounted))
    rw [sub_add_cancel, abs_mul, hDecAbs] at hTri
    have hLe := mul_le_mul hPBdP hDec.2.2 (by linarith [hDec.2.1]) hAdm.nonnegP
    have hPE : |numerical32 (p.mul (decayOf .discounted)) -
        numerical32 p * numerical32 (decayOf .discounted)| ≤ u := hPMul.2
    linarith
  have hElemUnfold :
      let elem := (st.firstLoopElement idx delta vDelta (decayOf .discounted)).1
      (elem.beta.get idx).value = (st.beta.get idx).value.add metaDelta ∧
      (slotOf elem idx).z = z.mul (decayOf .discounted) ∧
      (slotOf elem idx).zBar = zBar.mul (decayOf .discounted) ∧
      (slotOf elem idx).zDelta = .zero ∧
      (slotOf elem idx).lastAlpha = (slotOf st idx).lastAlpha ∧
      (slotOf elem idx).deltaWeight = (delta.mul z).sub (zd.mul vDelta) ∧
      (slotOf elem idx).h = (hTemp.add (delta.mul zBar)).sub (zd.mul vDelta) ∧
      (slotOf elem idx).hOld = h ∧
      (slotOf elem idx).hTemp = (hTemp.add (delta.mul zBar)).sub (zd.mul vDelta) ∧
      (slotOf elem idx).p = p.mul (decayOf .discounted) := by
    dsimp only
    have hNC : (!(Weight.project ctrlCfg.rule
        ((st.weights.get idx).value.add ((delta.mul (st.transient.z.get idx).value).sub
          ((st.transient.zDelta.get idx).value.mul vDelta)))).value.numericallyEqual
        ((st.weights.get idx).value.add ((delta.mul (st.transient.z.get idx).value).sub
          ((st.transient.zDelta.get idx).value.mul vDelta)))) = false := hNotClip
    simp only [vector_get] at hNC
    simp only [NumericState.firstLoopElement, slotOf_z, slotOf_zBar, slotOf_zDelta,
      slotOf_lastAlpha, slotOf_deltaWeight, slotOf_h, slotOf_hOld, slotOf_hTemp, slotOf_p,
      vector_get, Vector.getElem_set_self]
    simp only [hNC, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hPEq : st.transient.p[idx.val].value = p := rfl
      rw [hPEq]
      simpa only [vector_get] using hProjBeta
    all_goals trivial
  refine ⟨hWErr, hElemW ▸ hRawFin, hWBd',
    hElemUnfold.1 ▸ hBetaAdd.1, hElemUnfold.1 ▸ hSteppedRad,
    hElemUnfold.2.1 ▸ hZMul.1, hElemUnfold.2.1 ▸ hZMulLo, hElemUnfold.2.1 ▸ hZMulHi,
    hElemUnfold.2.2.1 ▸ hZBMul.1, hElemUnfold.2.2.1 ▸ hZBMulLo, hElemUnfold.2.2.1 ▸ hZBMulHi,
    hElemUnfold.2.2.2.1, hElemUnfold.2.2.2.2.1,
    hElemUnfold.2.2.2.2.2.1 ▸ hDwFin, hElemUnfold.2.2.2.2.2.1 ▸ hDwBd',
    hElemUnfold.2.2.2.2.2.2.1 ▸ hNextH.1, hElemUnfold.2.2.2.2.2.2.1 ▸ hNextHBd,
    hElemUnfold.2.2.2.2.2.2.2.1,
    hElemUnfold.2.2.2.2.2.2.2.2.1.trans hElemUnfold.2.2.2.2.2.2.1.symm,
    hElemUnfold.2.2.2.2.2.2.2.2.2 ▸ hPMul.1, hElemUnfold.2.2.2.2.2.2.2.2.2 ▸ hPMulBd⟩

private theorem slotOf_eq_of_parts {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} {idx : FeatIdx dim}
    (hw : s1.weights.get idx = s2.weights.get idx)
    (hb : (s1.beta.get idx).value = (s2.beta.get idx).value)
    (hr : registers s1 idx = registers s2 idx) :
    slotOf s1 idx = slotOf s2 idx := by
  simp only [slotOf, hw, hb, hr]

private theorem ctrlInEnv_secondLoop_elem {dim : Dimension}
    (band : BetaBand) (L : ℕ) (R : ℚ) (env : PostRewardEnv)
    (hAdm : env.Admissible band L R)
    (midAct : NumericState ctrlCfg dim) (idx : FeatIdx dim)
    (hMSlot : SlotInEnv band (env.next band L R) (slotOf midAct idx))
    (hZDec : numerical32 (slotOf midAct idx).z ≤ band.zDecCap)
    (hZBarDec : numerical32 (slotOf midAct idx).zBar ≤ band.zDecCap)
    (hHMid : |numerical32 (slotOf midAct idx).h| ≤
      env.hMax + env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax +
        4 * ulpHalf 6)
    (hHOMid : |numerical32 (slotOf midAct idx).hOld| ≤
      env.hMax + env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax +
        4 * ulpHalf 6)
    (hPMid : |numerical32 (slotOf midAct idx).p| ≤
      (8911 / 10000 : ℚ) * env.pMax + ulpHalf 6)
    (hA : (midAct.beta.get idx).alpha.Finite ∧
      band.alphaLo ≤ numerical32 (midAct.beta.get idx).alpha ∧
      numerical32 (midAct.beta.get idx).alpha ≤ band.alphaHi)
    (tSum : Binary32)
    (hOneSubTFin : (Binary32.one.sub tSum).Finite)
    (hOneSubTLo : band.oneSubTLo ≤ numerical32 (Binary32.one.sub tSum))
    (hOneSubTHi : numerical32 (Binary32.one.sub tSum) ≤ 1) :
    let step1 := (NumericState.secondLoopElement ctrlCfg false ctrlCfg.eta tSum midAct .zero
      idx).1
    SlotInEnv band (env.next band L R) (slotOf step1 idx) ∧
      band.freshZLo ≤ numerical32 (slotOf step1 idx).z := by
  dsimp only
  set u := ulpHalf 6
  set env' := env.next band L R
  set oneSubT := Binary32.one.sub tSum
  have hU : 0 ≤ u := ulpHalf_nonneg 6
  have hU0 : 0 ≤ ulpHalf 0 := ulpHalf_nonneg 0
  have hU0Lt : ulpHalf 0 ≤ 1 := by unfold ulpHalf; norm_num
  have hASm : Small (midAct.beta.get idx).alpha := ⟨hA.1, by
    rw [abs_of_nonneg (by linarith [hA.2.1, band.alphaLo_pos])]
    linarith [hA.2.2, band.alphaHi_le_one]⟩
  have hZD := one_mul_numerical_eq (midAct.beta.get idx).alpha hASm
  set zd := Binary32.one.mul (midAct.beta.get idx).alpha
  have hZDAbs : |numerical32 zd| = numerical32 (midAct.beta.get idx).alpha := by
    rw [hZD.2, abs_of_nonneg (by linarith [hA.2.1, band.alphaLo_pos])]
  have hZDSm : Small zd := ⟨hZD.1, by rw [hZD.2]; exact hASm.2⟩
  have hOneSubTSm : Small oneSubT := ⟨hOneSubTFin, by
    rw [abs_of_nonneg (by linarith [band.oneSubTLo_pos])]; linarith⟩
  have hMulZ := binary32_mul_strict_error zd oneSubT hZD.1 hOneSubTFin 0 (by omega) (by
    rw [abs_mul, hZD.2, abs_of_nonneg (by linarith [hA.2.1, band.alphaLo_pos]),
      abs_of_nonneg (by linarith [band.oneSubTLo_pos])]
    have hLe : numerical32 (midAct.beta.get idx).alpha * numerical32 oneSubT ≤
        band.alphaHi * 1 := mul_le_mul hA.2.2 hOneSubTHi
      (by linarith [band.oneSubTLo_pos]) (by linarith [band.alphaLo_pos, band.alpha_ordered])
    norm_num; linarith [band.alphaHi_le_one])
  have hMulZLo : 0 ≤ numerical32 (zd.mul oneSubT) :=
    mul_nonneg' hZDSm hOneSubTSm (by rw [hZD.2]; linarith [hA.2.1, band.alphaLo_pos])
      (by linarith [band.oneSubTLo_pos])
  have hMulZHi : numerical32 (zd.mul oneSubT) ≤ band.alphaHi + ulpHalf 0 := by
    have hHi := (abs_le.mp hMulZ.2).2
    rw [hZD.2] at hHi
    have hLe : numerical32 (midAct.beta.get idx).alpha * numerical32 oneSubT ≤
        band.alphaHi * 1 := mul_le_mul hA.2.2 hOneSubTHi
      (by linarith [band.oneSubTLo_pos]) (by linarith [band.alphaLo_pos, band.alpha_ordered])
    unfold ulpHalf; linarith
  have hMulZFresh : band.alphaLo * band.oneSubTLo - ulpHalf 0 ≤
      numerical32 (zd.mul oneSubT) := by
    have hLo := (abs_le.mp hMulZ.2).1
    rw [hZD.2] at hLo
    have hGe : band.alphaLo * band.oneSubTLo ≤
        numerical32 (midAct.beta.get idx).alpha * numerical32 oneSubT :=
      mul_le_mul hA.2.1 hOneSubTLo (le_of_lt band.oneSubTLo_pos)
        (by linarith [hA.2.1, band.alphaLo_pos])
    unfold ulpHalf; linarith
  have hZAdd := binary32_add_finite_strict_error (midAct.transient.z.get idx).value
    (zd.mul oneSubT) hMSlot.zFin hMulZ.1 0 (by omega) (by
    have hZLo : 0 ≤ numerical32 (midAct.transient.z.get idx).value := hMSlot.zLo
    have hZHi : numerical32 (midAct.transient.z.get idx).value ≤ band.zDecCap := hZDec
    rw [abs_of_nonneg (add_nonneg hZLo hMulZLo)]
    norm_num; linarith [hMulZHi, band.zClose_ok, band.zCap_le_one])
  have hZAddLo : 0 ≤ numerical32 ((midAct.transient.z.get idx).value.add (zd.mul oneSubT)) := by
    have hZSm : Small (midAct.transient.z.get idx).value := ⟨hMSlot.zFin, by
      have hL : 0 ≤ numerical32 (midAct.transient.z.get idx).value := hMSlot.zLo
      have hH : numerical32 (midAct.transient.z.get idx).value ≤ band.zCap := hMSlot.zHi
      rw [abs_of_nonneg hL]; linarith [band.zCap_le_one]⟩
    have hMSm : Small (zd.mul oneSubT) := ⟨hMulZ.1, by
      rw [abs_of_nonneg hMulZLo]
      linarith [hMulZHi, band.alphaHi_le_one, hU0Lt]⟩
    exact add_nonneg' hZSm hMSm hMSlot.zLo hMulZLo
  have hZAddHi : numerical32 ((midAct.transient.z.get idx).value.add (zd.mul oneSubT)) ≤
      band.zCap := by
    have hHi := (abs_le.mp hZAdd.2).2
    have hZHi : numerical32 (midAct.transient.z.get idx).value ≤ band.zDecCap := hZDec
    have hCl := band.zClose_ok
    unfold ulpHalf at hCl hMulZHi
    linarith
  have hZFresh : band.freshZLo ≤
      numerical32 ((midAct.transient.z.get idx).value.add (zd.mul oneSubT)) := by
    have hLo := (abs_le.mp hZAdd.2).1
    have hZLo : 0 ≤ numerical32 (midAct.transient.z.get idx).value := hMSlot.zLo
    have hFO := band.freshZ_ok
    unfold ulpHalf at hFO hMulZFresh
    linarith
  have hZBarSm : Small (midAct.transient.zBar.get idx).value := ⟨hMSlot.zBarFin, by
    have hL : 0 ≤ numerical32 (midAct.transient.zBar.get idx).value := hMSlot.zBarLo
    have hH : numerical32 (midAct.transient.zBar.get idx).value ≤ band.zCap := hMSlot.zBarHi
    rw [abs_of_nonneg hL]; linarith [band.zCap_le_one]⟩
  have hZBarSub := binary32_sub_strict_error oneSubT (midAct.transient.zBar.get idx).value
    hOneSubTFin hMSlot.zBarFin 1 (by omega) (by
    have hL : 0 ≤ numerical32 (midAct.transient.zBar.get idx).value := hMSlot.zBarLo
    have hH : numerical32 (midAct.transient.zBar.get idx).value ≤ band.zDecCap := hZBarDec
    rw [abs_of_nonneg (by linarith [band.zDec_le_oneSubT, hOneSubTLo])]
    norm_num; linarith [hOneSubTHi])
  have hZBarSubLo : 0 ≤ numerical32 (oneSubT.sub (midAct.transient.zBar.get idx).value) := by
    have hH : numerical32 (midAct.transient.zBar.get idx).value ≤ band.zDecCap := hZBarDec
    exact rounded_nonneg (sub_small hOneSubTSm hZBarSm).2
      (by linarith [band.zDec_le_oneSubT, hOneSubTLo])
  have hZBarSubHi : numerical32 (oneSubT.sub (midAct.transient.zBar.get idx).value) ≤ 1 := by
    have hL : 0 ≤ numerical32 (midAct.transient.zBar.get idx).value := hMSlot.zBarLo
    have hMono := (sub_small hOneSubTSm hZBarSm).2.mono (exact_word hOneSubTFin) (by linarith)
    linarith
  have hZBarMul := binary32_mul_strict_error zd
    (oneSubT.sub (midAct.transient.zBar.get idx).value) hZD.1 hZBarSub.1 0 (by omega) (by
    rw [abs_mul, hZD.2, abs_of_nonneg (by linarith [hA.2.1, band.alphaLo_pos]),
      abs_of_nonneg hZBarSubLo]
    have hLe : numerical32 (midAct.beta.get idx).alpha *
        numerical32 (oneSubT.sub (midAct.transient.zBar.get idx).value) ≤ band.alphaHi * 1 :=
      mul_le_mul hA.2.2 hZBarSubHi hZBarSubLo (by linarith [band.alphaLo_pos, band.alpha_ordered])
    norm_num; linarith [band.alphaHi_le_one])
  have hZBarMulLo : 0 ≤ numerical32 (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value)) :=
    mul_nonneg' hZDSm ⟨hZBarSub.1, by rw [abs_of_nonneg hZBarSubLo]; linarith⟩
      (by rw [hZD.2]; linarith [hA.2.1, band.alphaLo_pos]) hZBarSubLo
  have hZBarMulHi : numerical32 (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value)) ≤
      band.alphaHi + ulpHalf 0 := by
    have hHi := (abs_le.mp hZBarMul.2).2
    rw [hZD.2] at hHi
    have hLe : numerical32 (midAct.beta.get idx).alpha *
        numerical32 (oneSubT.sub (midAct.transient.zBar.get idx).value) ≤ band.alphaHi * 1 :=
      mul_le_mul hA.2.2 hZBarSubHi hZBarSubLo (by linarith [band.alphaLo_pos, band.alpha_ordered])
    unfold ulpHalf; linarith
  have hZBarAdd := binary32_add_finite_strict_error (midAct.transient.zBar.get idx).value
    (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value)) hMSlot.zBarFin hZBarMul.1
    0 (by omega) (by
    have hL : 0 ≤ numerical32 (midAct.transient.zBar.get idx).value := hMSlot.zBarLo
    have hH : numerical32 (midAct.transient.zBar.get idx).value ≤ band.zDecCap := hZBarDec
    rw [abs_of_nonneg (add_nonneg hL hZBarMulLo)]
    norm_num; linarith [hZBarMulHi, band.zClose_ok, band.zCap_le_one])
  have hZBarAddLo : 0 ≤ numerical32 ((midAct.transient.zBar.get idx).value.add
      (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value))) := by
    have hMSm : Small (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value)) :=
      ⟨hZBarMul.1, by
        rw [abs_of_nonneg hZBarMulLo]
        linarith [hZBarMulHi, band.alphaHi_le_one, hU0Lt]⟩
    exact add_nonneg' hZBarSm hMSm hMSlot.zBarLo hZBarMulLo
  have hZBarAddHi : numerical32 ((midAct.transient.zBar.get idx).value.add
      (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value))) ≤ band.zCap := by
    have hHi := (abs_le.mp hZBarAdd.2).2
    have hH : numerical32 (midAct.transient.zBar.get idx).value ≤ band.zDecCap := hZBarDec
    have hCl := band.zClose_ok
    unfold ulpHalf at hCl hZBarMulHi
    linarith
  set hMidCap := env.hMax + env.deltaBound L R * band.zCap +
    band.alphaHi * env.vDeltaMax + 4 * u
  have hHMid' : |numerical32 (midAct.transient.h.get idx).value| ≤ hMidCap := hHMid
  have hHOMid' : |numerical32 (midAct.transient.hOld.get idx).value| ≤ hMidCap := hHOMid
  have hPMid' : |numerical32 (midAct.transient.p.get idx).value| ≤
      (8911 / 10000 : ℚ) * env.pMax + u := hPMid
  have hMidCapNN : 0 ≤ hMidCap := le_trans (abs_nonneg _) hHMid'
  have hMidLe60 : hMidCap < 60 := by
    have hHF := hAdm.hFits
    change (101 / 100 : ℚ) * hMidCap + 4 * u < 60 at hHF
    linarith
  have hPAdd := binary32_add_finite_strict_error (midAct.transient.p.get idx).value
    (midAct.transient.h.get idx).value hMSlot.pFin hMSlot.hFin 6 (by omega) (by
    have hT := abs_add_le (numerical32 (midAct.transient.p.get idx).value)
      (numerical32 (midAct.transient.h.get idx).value)
    have hPF := hAdm.pFits
    change (8911 / 10000 : ℚ) * env.pMax + hMidCap + 2 * u < 60 at hPF
    norm_num; linarith)
  have hPAddBd : |numerical32 ((midAct.transient.p.get idx).value.add
      (midAct.transient.h.get idx).value)| ≤ env'.pMax := by
    have hTri := abs_add_le
      (numerical32 ((midAct.transient.p.get idx).value.add
        (midAct.transient.h.get idx).value) -
        (numerical32 (midAct.transient.p.get idx).value +
          numerical32 (midAct.transient.h.get idx).value))
      (numerical32 (midAct.transient.p.get idx).value +
        numerical32 (midAct.transient.h.get idx).value)
    rw [sub_add_cancel] at hTri
    have hT := abs_add_le (numerical32 (midAct.transient.p.get idx).value)
      (numerical32 (midAct.transient.h.get idx).value)
    change _ ≤ (8911 / 10000 : ℚ) * env.pMax + hMidCap + 2 * u
    have hPAdd2 : |numerical32 ((midAct.transient.p.get idx).value.add
          (midAct.transient.h.get idx).value) -
        (numerical32 (midAct.transient.p.get idx).value +
          numerical32 (midAct.transient.h.get idx).value)| ≤ u := hPAdd.2
    linarith
  set zNew := (midAct.transient.z.get idx).value.add (zd.mul oneSubT)
  have hZSubZD := binary32_sub_strict_error zNew zd hZAdd.1 hZD.1 0 (by omega) (by
    have hT := abs_sub (numerical32 zNew) (numerical32 zd)
    have hZNewAbs : |numerical32 zNew| = numerical32 zNew := abs_of_nonneg hZAddLo
    rw [hZNewAbs, hZDAbs] at hT
    norm_num; linarith [hZAddHi, band.zCap_le_one, hA.2.2, band.alphaHi_le_one])
  have hZSubZDBd : |numerical32 (zNew.sub zd)| ≤ band.zCap + ulpHalf 0 := by
    have hTri := abs_add_le
      (numerical32 (zNew.sub zd) - (numerical32 zNew - numerical32 zd))
      (numerical32 zNew - numerical32 zd)
    rw [sub_add_cancel] at hTri
    have hAbsDiff : |numerical32 zNew - numerical32 zd| ≤ band.zCap := by
      rw [abs_le, hZD.2]
      have hALeZ : band.alphaHi ≤ band.zCap := by
        have hZDN : 0 ≤ band.zDecCap := by linarith [band.zCap_nonneg, band.zDec_ok]
        linarith [band.zClose_ok]
      constructor <;> linarith [hZAddLo, hZAddHi, hA.2.1, hA.2.2, band.alphaLo_pos]
    unfold ulpHalf; linarith [hZSubZD.2]
  have hZSubCap : band.zCap + ulpHalf 0 ≤ 1 / 100 := by
    linarith [band.hScale_ok, band.alphaLo_pos, band.alpha_ordered]
  have hT1Mul := binary32_mul_strict_error (midAct.transient.hOld.get idx).value
    (zNew.sub zd) hMSlot.hOldFin hZSubZD.1 6 (by omega) (by
    rw [abs_mul]
    have hLe := mul_le_mul hHOMid' hZSubZDBd (abs_nonneg _) hMidCapNN
    have hSub : hMidCap * (band.zCap + ulpHalf 0) ≤ hMidCap * (1 / 100) :=
      mul_le_mul_of_nonneg_left hZSubCap hMidCapNN
    norm_num; linarith)
  have hT1MulBd : |numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))| ≤
      hMidCap * (band.zCap + ulpHalf 0) + u := by
    have hTri := abs_add_le
      (numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)) -
        numerical32 (midAct.transient.hOld.get idx).value * numerical32 (zNew.sub zd))
      (numerical32 (midAct.transient.hOld.get idx).value * numerical32 (zNew.sub zd))
    rw [sub_add_cancel, abs_mul] at hTri
    have hLe := mul_le_mul hHOMid' hZSubZDBd (abs_nonneg _) hMidCapNN
    have hErr : |numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)) -
        numerical32 (midAct.transient.hOld.get idx).value * numerical32 (zNew.sub zd)| ≤ u :=
      hT1Mul.2
    linarith
  have hHT1 := binary32_sub_strict_error (midAct.transient.h.get idx).value
    ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)) hMSlot.hFin hT1Mul.1
    6 (by omega) (by
    have hT := abs_sub (numerical32 (midAct.transient.h.get idx).value)
      (numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)))
    have hHF := hAdm.hFits
    change (101 / 100 : ℚ) * hMidCap + 4 * u < 60 at hHF
    have hSub : hMidCap * (band.zCap + ulpHalf 0) ≤ hMidCap * (1 / 100) :=
      mul_le_mul_of_nonneg_left hZSubCap hMidCapNN
    norm_num; linarith [hHMid', hT1MulBd])
  have hHT1Bd : |numerical32 ((midAct.transient.h.get idx).value.sub
      ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)))| ≤
      hMidCap * (1 + band.zCap + ulpHalf 0) + 2 * u := by
    have hTri := abs_add_le
      (numerical32 ((midAct.transient.h.get idx).value.sub
        ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))) -
        (numerical32 (midAct.transient.h.get idx).value -
          numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))))
      (numerical32 (midAct.transient.h.get idx).value -
        numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)))
    rw [sub_add_cancel] at hTri
    have hT := abs_sub (numerical32 (midAct.transient.h.get idx).value)
      (numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)))
    have hErr : |numerical32 ((midAct.transient.h.get idx).value.sub
        ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))) -
        (numerical32 (midAct.transient.h.get idx).value -
          numerical32 ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)))| ≤ u := hHT1.2
    linarith [hHMid', hT1MulBd]
  have hT2Mul := binary32_mul_strict_error (midAct.transient.h.get idx).value zd
    hMSlot.hFin hZD.1 6 (by omega) (by
    rw [abs_mul, hZDAbs]
    have hLe := mul_le_mul hHMid' hA.2.2 (by linarith [hA.2.1, band.alphaLo_pos]) hMidCapNN
    have hSub : hMidCap * band.alphaHi ≤ hMidCap * (1 / 100) :=
      mul_le_mul_of_nonneg_left band.alphaHi_le_one hMidCapNN
    norm_num; linarith)
  have hT2MulBd : |numerical32 ((midAct.transient.h.get idx).value.mul zd)| ≤
      hMidCap * band.alphaHi + u := by
    have hTri := abs_add_le
      (numerical32 ((midAct.transient.h.get idx).value.mul zd) -
        numerical32 (midAct.transient.h.get idx).value * numerical32 zd)
      (numerical32 (midAct.transient.h.get idx).value * numerical32 zd)
    rw [sub_add_cancel, abs_mul, hZDAbs] at hTri
    have hLe := mul_le_mul hHMid' hA.2.2 (by linarith [hA.2.1, band.alphaLo_pos]) hMidCapNN
    have hErr : |numerical32 ((midAct.transient.h.get idx).value.mul zd) -
        numerical32 (midAct.transient.h.get idx).value * numerical32 zd| ≤ u := hT2Mul.2
    linarith
  have hHScale : hMidCap * (band.zCap + ulpHalf 0 + band.alphaHi) ≤ hMidCap * (1 / 100) :=
    mul_le_mul_of_nonneg_left band.hScale_ok hMidCapNN
  have hHT2 := binary32_sub_strict_error
    ((midAct.transient.h.get idx).value.sub
      ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd)))
    ((midAct.transient.h.get idx).value.mul zd) hHT1.1 hT2Mul.1 6 (by omega) (by
    have hT := abs_sub
      (numerical32 ((midAct.transient.h.get idx).value.sub
        ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))))
      (numerical32 ((midAct.transient.h.get idx).value.mul zd))
    have hHF := hAdm.hFits
    change (101 / 100 : ℚ) * hMidCap + 4 * u < 60 at hHF
    norm_num; linarith [hHT1Bd, hT2MulBd, hHScale])
  have hHT2Bd : |numerical32 (((midAct.transient.h.get idx).value.sub
      ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))).sub
      ((midAct.transient.h.get idx).value.mul zd))| ≤ env'.hMax := by
    have hTri := abs_add_le
      (numerical32 (((midAct.transient.h.get idx).value.sub
          ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))).sub
          ((midAct.transient.h.get idx).value.mul zd)) -
        (numerical32 ((midAct.transient.h.get idx).value.sub
            ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))) -
          numerical32 ((midAct.transient.h.get idx).value.mul zd)))
      (numerical32 ((midAct.transient.h.get idx).value.sub
          ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))) -
        numerical32 ((midAct.transient.h.get idx).value.mul zd))
    rw [sub_add_cancel] at hTri
    have hT := abs_sub
      (numerical32 ((midAct.transient.h.get idx).value.sub
        ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))))
      (numerical32 ((midAct.transient.h.get idx).value.mul zd))
    change _ ≤ (101 / 100 : ℚ) * hMidCap + 4 * u
    have hErr : |numerical32 (((midAct.transient.h.get idx).value.sub
          ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))).sub
          ((midAct.transient.h.get idx).value.mul zd)) -
        (numerical32 ((midAct.transient.h.get idx).value.sub
            ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))) -
          numerical32 ((midAct.transient.h.get idx).value.mul zd))| ≤ u := hHT2.2
    linarith [hHT1Bd, hT2MulBd, hHScale]
  have hUnfold :
      slotOf (NumericState.secondLoopElement ctrlCfg false ctrlCfg.eta tSum midAct .zero
        idx).1 idx =
      ⟨(midAct.weights.get idx).value, (midAct.beta.get idx).value,
        #v[zNew, zd,
          (midAct.transient.zBar.get idx).value.add
            (zd.mul (oneSubT.sub (midAct.transient.zBar.get idx).value)),
          zd, (midAct.transient.deltaWeight.get idx).value,
          (midAct.transient.h.get idx).value, (midAct.transient.hOld.get idx).value,
          ((midAct.transient.h.get idx).value.sub
            ((midAct.transient.hOld.get idx).value.mul (zNew.sub zd))).sub
            ((midAct.transient.h.get idx).value.mul zd),
          (midAct.transient.p.get idx).value.add (midAct.transient.h.get idx).value]⟩ := by
    simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt,
      ctrlCfg_scale_one, slotOf, registers, vector_get, Vector.getElem_set_self,
      Bool.false_eq_true, ite_false, oneSubT, zd, zNew]
  rw [hUnfold]
  refine ⟨⟨hMSlot.wFin, hMSlot.wBd, hMSlot.betaFin, hMSlot.betaBd,
    hZAdd.1, hZAddLo, hZAddHi, hZBarAdd.1, hZBarAddLo, hZBarAddHi,
    hZD.1, by change 0 ≤ numerical32 zd; rw [hZD.2]; linarith [hA.2.1, band.alphaLo_pos],
    by change numerical32 zd ≤ band.alphaHi; rw [hZD.2]; exact hA.2.2,
    hZD.1, by change 0 ≤ numerical32 zd; rw [hZD.2]; linarith [hA.2.1, band.alphaLo_pos],
    by change numerical32 zd ≤ band.alphaHi; rw [hZD.2]; exact hA.2.2,
    hMSlot.dwFin, hMSlot.dwBd, hMSlot.hFin, hMSlot.hBd, hMSlot.hOldFin, hMSlot.hOldBd,
    hHT2.1, hHT2Bd, hPAdd.1, hPAddBd⟩, hZFresh⟩

private theorem ctrlInEnv_firstLoop_row {dim : Dimension} {actions : Nat}
    (band : BetaBand) (L : ℕ) (R : ℚ) (env : PostRewardEnv)
    (hAdm : env.Admissible band L R)
    (controller : Features.Controller ctrlCfg dim actions)
    (hEnv : CtrlInEnv band env controller)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32)
    (hDeltaFin : ((reward.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld).Finite)
    (hDeltaBd : |numerical32 ((reward.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld)| ≤
      env.deltaBound L R)
    (row : Features.Action actions) (idx : FeatIdx dim) :
    let u := ulpHalf 6
    let env' := env.next band L R
    let delta := (reward.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld
    let mid := (controller.learners.get row).state.learnFirstLoop
      ctrlCfg delta controller.vDelta (decayOf .discounted)
    SlotInEnv band env' (slotOf mid idx) ∧
      numerical32 (slotOf mid idx).z ≤ band.zDecCap ∧
      numerical32 (slotOf mid idx).zBar ≤ band.zDecCap ∧
      |numerical32 (slotOf mid idx).h| ≤
        env.hMax + env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax + 4 * u ∧
      |numerical32 (slotOf mid idx).hOld| ≤
        env.hMax + env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax + 4 * u ∧
      |numerical32 (slotOf mid idx).p| ≤ (8911 / 10000 : ℚ) * env.pMax + u ∧
      (idx ∈ (controller.learners.get row).state.transient.eligible →
        |numerical32 (mid.weights.get idx).value -
          (numerical32 ((controller.learners.get row).state.weights.get idx).value +
            stepDeltaExact controller features action reward row idx)| ≤ 4 * u) := by
  dsimp only
  set u := ulpHalf 6
  set env' := env.next band L R
  set delta := (reward.add (ctrlCfg.rule.gamma.mul
    ((controller.predictAll features).get action))).sub controller.vOld
  set st := (controller.learners.get row).state
  have hU : 0 ≤ u := ulpHalf_nonneg 6
  have hU0 : 0 ≤ ulpHalf 0 := ulpHalf_nonneg 0
  have hU10 : 0 ≤ ulpHalf 10 := ulpHalf_nonneg 10
  have hVBoundNN : 0 ≤ env.vBound L :=
    mul_nonneg (Nat.cast_nonneg L) (by linarith [hAdm.nonnegW])
  have hDM : 0 ≤ env.deltaBound L R := by
    unfold PostRewardEnv.deltaBound; linarith [hAdm.nonnegR, hVBoundNN, hAdm.nonnegVOld]
  have hAlphaPos : 0 ≤ band.alphaHi := by linarith [band.alphaLo_pos, band.alpha_ordered]
  have hDWNN : 0 ≤ env'.dwMax := by
    change 0 ≤ env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u
    have h1 := mul_nonneg hDM band.zCap_nonneg
    have h2 := mul_nonneg hAlphaPos hAdm.nonnegVDelta
    linarith
  have hHMidNN : 0 ≤ env.hMax + env.deltaBound L R * band.zCap +
      band.alphaHi * env.vDeltaMax + 4 * u := by
    have h1 := mul_nonneg hDM band.zCap_nonneg
    have h2 := mul_nonneg hAlphaPos hAdm.nonnegVDelta
    linarith [hAdm.nonnegH]
  have hHNN : 0 ≤ env'.hMax := by change 0 ≤ (101 / 100 : ℚ) * _ + 4 * u; linarith
  have hPNN : 0 ≤ env'.pMax := by
    change 0 ≤ (8911 / 10000 : ℚ) * env.pMax + _ + 2 * u; linarith [hAdm.nonnegP]
  have hMR : 0 ≤ band.metaRatioCap := by
    have ha : 0 ≤ (1001 / 1000000 : ℚ) / band.alphaLo :=
      div_nonneg (by norm_num) (le_of_lt band.alphaLo_pos)
    linarith [band.metaRatio_ok]
  have hMD : 0 ≤ (band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + u) +
      ulpHalf 10) * env.pMax + u := by
    have ha : 0 ≤ band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + u) :=
      mul_nonneg hMR (by linarith [hAdm.nonnegVDelta])
    have hb : 0 ≤ (band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + u) +
        ulpHalf 10) * env.pMax := mul_nonneg (by linarith) hAdm.nonnegP
    linarith
  have hWMono : env.wMax ≤ env'.wMax := by
    change env.wMax ≤ env.wMax + env'.dwMax + u; linarith
  have hBMono : env.betaRad ≤ env'.betaRad := by
    change env.betaRad ≤ env.betaRad + _ + u; linarith
  have hHMono1 : env.hMax ≤ env.hMax + env.deltaBound L R * band.zCap +
      band.alphaHi * env.vDeltaMax + 4 * u := by
    have h1 := mul_nonneg hDM band.zCap_nonneg
    have h2 := mul_nonneg hAlphaPos hAdm.nonnegVDelta
    linarith
  have hHMono2 : env.hMax + env.deltaBound L R * band.zCap +
      band.alphaHi * env.vDeltaMax + 4 * u ≤ env'.hMax := by
    change _ ≤ (101 / 100 : ℚ) * _ + 4 * u; linarith
  have hPMono : (8911 / 10000 : ℚ) * env.pMax + u ≤ env'.pMax := by
    change _ ≤ (8911 / 10000 : ℚ) * env.pMax + _ + 2 * u; linarith
  have hFP := firstLoop_pointwise st (row_unique controller row) delta
    controller.vDelta (decayOf .discounted)
  have hCore := (CurrentControl.controller_schedule controller row).1
  have hSlot := hEnv.slots row idx
  by_cases hMem : idx ∈ st.transient.eligible
  · have hAt := hFP.2.2.2.2.2.2 idx hMem
    have hElem := ctrlInEnv_firstLoop_elem band L R env hAdm st (hEnv.rails row) idx hSlot
      delta controller.vDelta hDeltaFin hDeltaBd hEnv.vDeltaFin hEnv.vDeltaBd
    have hStepW : |numerical32 ((st.learnFirstLoop ctrlCfg delta controller.vDelta
          (decayOf .discounted)).weights.get idx).value -
        (numerical32 (st.weights.get idx).value +
          stepDeltaExact controller features action reward row idx)| ≤ 4 * u := by
      rw [hAt.1]
      have hSD : stepDeltaExact controller features action reward row idx =
          exactWeightDelta (numerical32 delta) (numerical32 (slotOf st idx).z)
            (numerical32 (slotOf st idx).zDelta) (numerical32 controller.vDelta) :=
        ite_eq_left hMem
      rw [hSD]
      exact hElem.1
    cases hPr : (st.firstLoopElement idx delta controller.vDelta (decayOf .discounted)).2
    · have hRegs := hAt.2.2
      simp only [hPr, Bool.false_eq_true, ite_false] at hRegs
      have hSEq : slotOf (st.learnFirstLoop ctrlCfg delta controller.vDelta
          (decayOf .discounted)) idx =
          slotOf (st.firstLoopElement idx delta controller.vDelta (decayOf .discounted)).1 idx :=
        slotOf_eq_of_parts hAt.1 hAt.2.1 hRegs
      rw [hSEq]
      refine ⟨⟨hElem.2.1, hElem.2.2.1, hElem.2.2.2.1, hElem.2.2.2.2.1,
        hElem.2.2.2.2.2.1, hElem.2.2.2.2.2.2.1,
          le_trans hElem.2.2.2.2.2.2.2.1 band.zDec_le_zCap,
        hElem.2.2.2.2.2.2.2.2.1, hElem.2.2.2.2.2.2.2.2.2.1,
          le_trans hElem.2.2.2.2.2.2.2.2.2.2.1 band.zDec_le_zCap,
        by rw [hElem.2.2.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [hElem.2.2.2.2.2.2.2.2.2.2.2.1, zero_value],
        by
          rw [hElem.2.2.2.2.2.2.2.2.2.2.2.1, zero_value]
          linarith [band.alphaLo_pos, band.alpha_ordered],
        by rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hSlot.lastAlphaFin,
        by rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hSlot.lastAlphaLo,
        by rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hSlot.lastAlphaHi,
        hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          le_trans hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hHMono2,
        by rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hSlot.hFin,
        by
          rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact le_trans hSlot.hBd (le_trans hHMono1 hHMono2),
        by
          rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by
          rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact le_trans hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hHMono2,
        hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        le_trans hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hPMono⟩,
        hElem.2.2.2.2.2.2.2.1, hElem.2.2.2.2.2.2.2.2.2.2.1,
        hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by
          rw [hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact le_trans hSlot.hBd hHMono1,
        hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        fun _ => hStepW⟩
    · have hRegs := hAt.2.2
      simp only [hPr, ite_true] at hRegs
      have hClr := slotInEnv_cleared band env' hDWNN hHNN hPNN (slotOf _ idx)
        (by rw [slotOf_weight, hAt.1]; exact hElem.2.1)
        (by rw [slotOf_weight, hAt.1]; exact hElem.2.2.1)
        (by rw [slotOf_beta, hAt.2.1]; exact hElem.2.2.2.1)
        (by rw [slotOf_beta, hAt.2.1]; exact hElem.2.2.2.2.1) hRegs
      have hZ0 : (slotOf _ idx).z = .zero := congrArg (·[0]) hRegs
      have hZB0 : (slotOf _ idx).zBar = .zero := congrArg (·[2]) hRegs
      have hH0 : (slotOf _ idx).h = .zero := congrArg (·[5]) hRegs
      have hHO0 : (slotOf _ idx).hOld = .zero := congrArg (·[6]) hRegs
      have hP0 : (slotOf _ idx).p = .zero := congrArg (·[8]) hRegs
      refine ⟨hClr,
        by rw [hZ0, zero_value]; linarith [band.zCap_nonneg, band.zDec_ok],
        by rw [hZB0, zero_value]; linarith [band.zCap_nonneg, band.zDec_ok],
        by rw [hH0, zero_value, abs_zero]; linarith [hAdm.nonnegH, hHMono1],
        by rw [hHO0, zero_value, abs_zero]; linarith [hAdm.nonnegH, hHMono1],
        by rw [hP0, zero_value, abs_zero]; linarith [hAdm.nonnegP],
        fun _ => hStepW⟩
  · have hAt := hFP.2.2.2.2.2.1 idx hMem
    have hRegsZ : registers st idx = Vector.replicate 9 .zero := hCore.1 idx hMem
    have hRegs : registers (st.learnFirstLoop ctrlCfg delta controller.vDelta
        (decayOf .discounted)) idx = Vector.replicate 9 .zero := hAt.2.2.trans hRegsZ
    have hClr := slotInEnv_cleared band env' hDWNN hHNN hPNN (slotOf _ idx)
      (by rw [slotOf_weight, hAt.1]; exact hSlot.wFin)
      (by rw [slotOf_weight, hAt.1]; exact le_trans hSlot.wBd hWMono)
      (by rw [slotOf_beta, hAt.2.1]; exact hSlot.betaFin)
      (by rw [slotOf_beta, hAt.2.1]; exact le_trans hSlot.betaBd hBMono) hRegs
    have hZ0 : (slotOf _ idx).z = .zero := congrArg (·[0]) hRegs
    have hZB0 : (slotOf _ idx).zBar = .zero := congrArg (·[2]) hRegs
    have hH0 : (slotOf _ idx).h = .zero := congrArg (·[5]) hRegs
    have hHO0 : (slotOf _ idx).hOld = .zero := congrArg (·[6]) hRegs
    have hP0 : (slotOf _ idx).p = .zero := congrArg (·[8]) hRegs
    refine ⟨hClr,
      by rw [hZ0, zero_value]; linarith [band.zCap_nonneg, band.zDec_ok],
      by rw [hZB0, zero_value]; linarith [band.zCap_nonneg, band.zDec_ok],
      by rw [hH0, zero_value, abs_zero]; linarith [hAdm.nonnegH, hHMono1],
      by rw [hHO0, zero_value, abs_zero]; linarith [hAdm.nonnegH, hHMono1],
      by rw [hP0, zero_value, abs_zero]; linarith [hAdm.nonnegP],
      fun hIn => absurd hIn hMem⟩

theorem ctrlInEnv_step {dim : Dimension} {actions : Nat}
    (band : BetaBand) (L : ℕ) (R : ℚ) (env : PostRewardEnv)
    (hAdm : env.Admissible band L R)
    (controller : Features.Controller ctrlCfg dim actions)
    (hEnv : CtrlInEnv band env controller)
    (features : SwiftTd.ActiveSet dim) (hLen : features.indices.length ≤ L)
    (action : Features.Action actions) (reward : Binary32)
    (hRewFin : reward.Finite) (hRewBd : |numerical32 reward| ≤ R) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (ctrlCfg.rule.gamma.mul v)).sub controller.vOld
    let midAction := (controller.learners.get action).state.learnFirstLoop
      ctrlCfg delta controller.vDelta (decayOf .discounted)
    let next := (controller.step features action reward).1
    CtrlInEnv band (env.next band L R) next ∧
      ctrlCfg.eta.less (Binary32.sumFrom .zero
        (features.indices.map fun idx => (midAction.beta.get idx).alpha)) = false ∧
      delta.Finite ∧
      |numerical32 delta -
        (numerical32 reward + numerical32 ctrlCfg.rule.gamma * numerical32 v -
          numerical32 controller.vOld)| ≤ 3 * ulpHalf 6 ∧
      (∀ row idx, idx ∈ (controller.learners.get row).state.transient.eligible →
        |numerical32 ((next.learners.get row).state.weights.get idx).value -
          (numerical32 ((controller.learners.get row).state.weights.get idx).value +
            stepDeltaExact controller features action reward row idx)| ≤ 4 * ulpHalf 6) ∧
      (∀ idx ∈ features.indices,
        band.freshZLo ≤ numerical32 (((next.learners.get action).state.transient.z.get
          idx).value) ∧
        idx ∈ (next.learners.get action).state.transient.eligible) := by
  dsimp only
  set u := ulpHalf 6
  set v := (controller.predictAll features).get action
  set delta := (reward.add (ctrlCfg.rule.gamma.mul v)).sub controller.vOld
  set env' := env.next band L R
  have hU : 0 ≤ u := ulpHalf_nonneg 6
  have hU0 : 0 ≤ ulpHalf 0 := ulpHalf_nonneg 0
  have hU10 : 0 ≤ ulpHalf 10 := ulpHalf_nonneg 10
  have hLenQ : (features.indices.length : ℚ) ≤ (L : ℚ) := by exact_mod_cast hLen
  have hVPred := linearPrediction_approx (controller.learners.get action).state features
    env.wMax hAdm.nonnegW (fun idx _ => (hEnv.slots action idx).wBd) 6 (by omega) (by
      have hLe : (features.indices.length : ℚ) * (env.wMax + u) ≤ env.vBound L :=
        mul_le_mul_of_nonneg_right hLenQ (by linarith [hAdm.nonnegW])
      norm_num; linarith [hAdm.vFits])
  have hVEq : v = (controller.learners.get action).state.linearPrediction features := by
    rw [show v = (controller.predictAll features).get action from rfl,
      Controller.predictAll_def, get_map_vec]
  have hVFin : v.Finite := hVEq ▸ hVPred.1
  have hVBd : |numerical32 v| ≤ env.vBound L := by
    rw [hVEq]
    exact le_trans hVPred.2.2
      (mul_le_mul_of_nonneg_right hLenQ (by linarith [hAdm.nonnegW]))
  have hVBoundNN : 0 ≤ env.vBound L :=
    mul_nonneg (Nat.cast_nonneg L) (by linarith [hAdm.nonnegW])
  have hGMul := binary32_mul_strict_error ctrlCfg.rule.gamma v
    ctrlCfg_gamma_bounds.1 hVFin 6 (by omega) (by
    rw [abs_mul, abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1])]
    have hLe : numerical32 ctrlCfg.rule.gamma * |numerical32 v| ≤ 1 * env.vBound L :=
      mul_le_mul ctrlCfg_gamma_bounds.2.2 hVBd (abs_nonneg _) (by norm_num)
    norm_num; linarith [hAdm.vFits])
  have hGMulBd : |numerical32 (ctrlCfg.rule.gamma.mul v)| ≤ env.vBound L + u := by
    have hTri := abs_add_le
      (numerical32 (ctrlCfg.rule.gamma.mul v) - numerical32 ctrlCfg.rule.gamma * numerical32 v)
      (numerical32 ctrlCfg.rule.gamma * numerical32 v)
    have hGAbs : |numerical32 ctrlCfg.rule.gamma| = numerical32 ctrlCfg.rule.gamma :=
      abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1])
    rw [sub_add_cancel, abs_mul, hGAbs] at hTri
    have hLe : numerical32 ctrlCfg.rule.gamma * |numerical32 v| ≤ 1 * env.vBound L :=
      mul_le_mul ctrlCfg_gamma_bounds.2.2 hVBd (abs_nonneg _) (by norm_num)
    have hErr : |numerical32 (ctrlCfg.rule.gamma.mul v) -
        numerical32 ctrlCfg.rule.gamma * numerical32 v| ≤ u := hGMul.2
    linarith
  have hRAdd := binary32_add_finite_strict_error reward (ctrlCfg.rule.gamma.mul v)
    hRewFin hGMul.1 6 (by omega) (by
    have hT := abs_add_le (numerical32 reward) (numerical32 (ctrlCfg.rule.gamma.mul v))
    have hDF := hAdm.deltaFits
    unfold PostRewardEnv.deltaBound at hDF
    norm_num; linarith [hRewBd, hGMulBd, hAdm.nonnegVOld])
  have hRAddBd : |numerical32 (reward.add (ctrlCfg.rule.gamma.mul v))| ≤
      R + env.vBound L + 2 * u := by
    have hTri := abs_add_le
      (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
        (numerical32 reward + numerical32 (ctrlCfg.rule.gamma.mul v)))
      (numerical32 reward + numerical32 (ctrlCfg.rule.gamma.mul v))
    rw [sub_add_cancel] at hTri
    have hT := abs_add_le (numerical32 reward) (numerical32 (ctrlCfg.rule.gamma.mul v))
    unfold u ulpHalf at hGMulBd ⊢; linarith [hRAdd.2, hRewBd]
  have hDeltaOp := binary32_sub_strict_error (reward.add (ctrlCfg.rule.gamma.mul v))
    controller.vOld hRAdd.1 hEnv.vOldFin 6 (by omega) (by
    have hT := abs_sub (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)))
      (numerical32 controller.vOld)
    have hDF := hAdm.deltaFits
    unfold PostRewardEnv.deltaBound at hDF
    norm_num; linarith [hRAddBd, hEnv.vOldBd])
  have hDeltaErr : |numerical32 delta -
      (numerical32 reward + numerical32 ctrlCfg.rule.gamma * numerical32 v -
        numerical32 controller.vOld)| ≤ 3 * u := by
    have hEq : numerical32 delta -
        (numerical32 reward + numerical32 ctrlCfg.rule.gamma * numerical32 v -
          numerical32 controller.vOld) =
        (numerical32 delta - (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
          numerical32 controller.vOld)) +
        ((numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
          (numerical32 reward + numerical32 (ctrlCfg.rule.gamma.mul v))) +
        (numerical32 (ctrlCfg.rule.gamma.mul v) -
          numerical32 ctrlCfg.rule.gamma * numerical32 v)) := by ring
    have hT1 := abs_add_le
      (numerical32 delta - (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
        numerical32 controller.vOld))
      ((numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
        (numerical32 reward + numerical32 (ctrlCfg.rule.gamma.mul v))) +
      (numerical32 (ctrlCfg.rule.gamma.mul v) -
        numerical32 ctrlCfg.rule.gamma * numerical32 v))
    have hT2 := abs_add_le
      (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
        (numerical32 reward + numerical32 (ctrlCfg.rule.gamma.mul v)))
      (numerical32 (ctrlCfg.rule.gamma.mul v) -
        numerical32 ctrlCfg.rule.gamma * numerical32 v)
    rw [← hEq] at hT1
    unfold u ulpHalf; linarith [hDeltaOp.2, hRAdd.2, hGMul.2]
  have hDeltaBd : |numerical32 delta| ≤ env.deltaBound L R := by
    have hTri := abs_add_le
      (numerical32 delta - (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
        numerical32 controller.vOld))
      (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) - numerical32 controller.vOld)
    rw [sub_add_cancel] at hTri
    have hT := abs_sub (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)))
      (numerical32 controller.vOld)
    have hErr : |numerical32 delta - (numerical32 (reward.add (ctrlCfg.rule.gamma.mul v)) -
        numerical32 controller.vOld)| ≤ u := hDeltaOp.2
    change |numerical32 delta| ≤ R + env.vBound L + env.vOldMax + 3 * u
    linarith [hRAddBd, hEnv.vOldBd]
  have hEnv'NN : 0 ≤ env'.wMax ∧ 0 ≤ env'.dwMax ∧ 0 ≤ env'.hMax ∧ 0 ≤ env'.pMax ∧
      0 ≤ env'.vOldMax ∧ 0 ≤ env'.vDeltaMax ∧ 0 ≤ env'.betaRad := by
    have hDM : 0 ≤ env.deltaBound L R := by
      unfold PostRewardEnv.deltaBound; linarith [hAdm.nonnegR, hVBoundNN, hAdm.nonnegVOld]
    have hAlphaPos : 0 ≤ band.alphaHi := by linarith [band.alphaLo_pos, band.alpha_ordered]
    have hDW : 0 ≤ env'.dwMax := by
      change 0 ≤ env.deltaBound L R * band.zCap + band.alphaHi * env.vDeltaMax + 3 * u
      have h1 := mul_nonneg hDM band.zCap_nonneg
      have h2 := mul_nonneg hAlphaPos hAdm.nonnegVDelta
      linarith
    have hHMid : 0 ≤ env.hMax + env.deltaBound L R * band.zCap +
        band.alphaHi * env.vDeltaMax + 4 * u := by
      have h1 := mul_nonneg hDM band.zCap_nonneg
      have h2 := mul_nonneg hAlphaPos hAdm.nonnegVDelta
      linarith [hAdm.nonnegH]
    have hMR : 0 ≤ band.metaRatioCap := by
      have h1 : 0 ≤ (1001 / 1000000 : ℚ) / band.alphaLo :=
        div_nonneg (by norm_num) (le_of_lt band.alphaLo_pos)
      linarith [band.metaRatio_ok]
    have hMD : 0 ≤ (band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + u) +
        ulpHalf 10) * env.pMax + u := by
      have h1 : 0 ≤ band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + u) :=
        mul_nonneg hMR (by linarith [hAdm.nonnegVDelta])
      have h2 : 0 ≤ (band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + u) +
          ulpHalf 10) * env.pMax := mul_nonneg (by linarith) hAdm.nonnegP
      linarith
    refine ⟨by change 0 ≤ env.wMax + env'.dwMax + u; linarith [hAdm.nonnegW],
      hDW,
      by change 0 ≤ (101 / 100 : ℚ) * _ + 4 * u; linarith,
      by change 0 ≤ (8911 / 10000 : ℚ) * env.pMax + _ + 2 * u; linarith [hAdm.nonnegP],
      hVBoundNN,
      by change 0 ≤ (L : ℚ) * (env'.dwMax + u); exact mul_nonneg (Nat.cast_nonneg L) (by linarith),
      by change 0 ≤ env.betaRad + _ + u; linarith [hAdm.nonnegBeta]⟩
  have hMidSlot := fun row idx => ctrlInEnv_firstLoop_row band L R env hAdm controller hEnv
    features action reward hDeltaOp.1 hDeltaBd row idx
  set midAct := (controller.learners.get action).state.learnFirstLoop
    ctrlCfg delta controller.vDelta (decayOf .discounted)
  have hAlphaMid : ∀ idx, (midAct.beta.get idx).alpha.Finite ∧
      band.alphaLo ≤ numerical32 (midAct.beta.get idx).alpha ∧
      numerical32 (midAct.beta.get idx).alpha ≤ band.alphaHi := by
    intro idx
    have hS := (hMidSlot action idx).1
    exact band.exp_in_band (midAct.beta.get idx).value hS.betaFin
      (le_trans hS.betaBd hAdm.betaFits)
  have hFrameLe : (features.indices.length : ℚ) ≤ (band.frameCap : ℚ) := by
    exact_mod_cast le_trans hLen hAdm.frameFits
  have hRateSum := sumFrom_nonneg_bound
    (features.indices.map fun idx => (midAct.beta.get idx).alpha)
    (fun x hx => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hAlphaMid idx).1, by linarith [(hAlphaMid idx).2.1, band.alphaLo_pos]⟩)
    ((features.indices.length : ℚ) * band.alphaHi) (-3) (by omega)
    (by
      have hSumLe : ∀ xs : List (FeatIdx dim),
          ((xs.map fun idx => (midAct.beta.get idx).alpha).map numerical32).sum ≤
            (xs.length : ℚ) * band.alphaHi := by
        intro xs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [(hAlphaMid a).2.2]
      exact hSumLe features.indices)
    (by
      rw [List.length_map]
      have hLe : (features.indices.length : ℚ) * (band.alphaHi + ulpHalf (-3)) ≤
          (band.frameCap : ℚ) * (band.alphaHi + ulpHalf (-3)) :=
        mul_le_mul_of_nonneg_right hFrameLe
          (by linarith [band.alphaLo_pos, band.alpha_ordered, ulpHalf_nonneg (-3)])
      have hRC := band.rate_cap
      unfold ulpHalf at hLe hRC
      linarith)
  have hNoOvershoot : ctrlCfg.eta.less (Binary32.sumFrom .zero
      (features.indices.map fun idx => (midAct.beta.get idx).alpha)) = false := by
    rw [Binary32.less_eq_key]
    have hNotLt : ¬ctrlCfg.eta.key < (Binary32.sumFrom .zero
        (features.indices.map fun idx => (midAct.beta.get idx).alpha)).key := by
      intro hLt
      have hValLt := (numerical32_strict_order _ _ ctrlCfg_eta_gt.1 hRateSum.1).mpr hLt
      have hSumLe : ((features.indices.map fun idx => (midAct.beta.get idx).alpha).map
          numerical32).sum ≤ (features.indices.length : ℚ) * band.alphaHi := by
        have hAux : ∀ xs : List (FeatIdx dim),
            ((xs.map fun idx => (midAct.beta.get idx).alpha).map numerical32).sum ≤
              (xs.length : ℚ) * band.alphaHi := by
          intro xs
          induction xs with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith [(hAlphaMid a).2.2]
        exact hAux features.indices
      have hHi := (abs_le.mp hRateSum.2.2).2
      rw [List.length_map] at hHi
      have hLe : (features.indices.length : ℚ) * (band.alphaHi + ulpHalf (-3)) ≤
          (band.frameCap : ℚ) * (band.alphaHi + ulpHalf (-3)) :=
        mul_le_mul_of_nonneg_right hFrameLe
          (by linarith [band.alphaLo_pos, band.alpha_ordered, ulpHalf_nonneg (-3)])
      have hRO := band.rate_ok
      unfold ulpHalf at hLe hRO
      linarith [ctrlCfg_eta_gt.2]
    simp [hNotLt]
  set tSum := Binary32.sumFrom .zero
    (features.indices.map fun idx => (midAct.transient.z.get idx).value)
  have hTSum := sumFrom_nonneg_bound
    (features.indices.map fun idx => (midAct.transient.z.get idx).value)
    (fun x hx => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hMidSlot action idx).1.zFin, (hMidSlot action idx).1.zLo⟩)
    ((features.indices.length : ℚ) * band.zDecCap) 0 (by omega)
    (by
      have hAux : ∀ xs : List (FeatIdx dim),
          ((xs.map fun idx => (midAct.transient.z.get idx).value).map numerical32).sum ≤
            (xs.length : ℚ) * band.zDecCap := by
        intro xs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hZa : numerical32 (midAct.transient.z.get a).value ≤ band.zDecCap :=
            (hMidSlot action a).2.1
          linarith
      exact hAux features.indices)
    (by
      rw [List.length_map]
      have hZDN : 0 ≤ band.zDecCap := by linarith [band.zCap_nonneg, band.zDec_ok]
      have hLe : (features.indices.length : ℚ) * (band.zDecCap + ulpHalf 0) ≤
          (band.frameCap : ℚ) * (band.zDecCap + ulpHalf 0) :=
        mul_le_mul_of_nonneg_right hFrameLe (by linarith)
      have hTC := band.t_cap
      unfold ulpHalf at hLe hTC
      norm_num at hLe hTC ⊢; linarith)
  have hTUpper : numerical32 tSum ≤ (band.frameCap : ℚ) * (band.zDecCap + ulpHalf 0) := by
    have hHi := (abs_le.mp hTSum.2.2).2
    rw [List.length_map] at hHi
    have hAux : ∀ xs : List (FeatIdx dim),
        ((xs.map fun idx => (midAct.transient.z.get idx).value).map numerical32).sum ≤
          (xs.length : ℚ) * band.zDecCap := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hZa : numerical32 (midAct.transient.z.get a).value ≤ band.zDecCap :=
          (hMidSlot action a).2.1
        linarith
    have hSumLe := hAux features.indices
    have hZDN : 0 ≤ band.zDecCap := by linarith [band.zCap_nonneg, band.zDec_ok]
    have hLe : (features.indices.length : ℚ) * (band.zDecCap + ulpHalf 0) ≤
        (band.frameCap : ℚ) * (band.zDecCap + ulpHalf 0) :=
      mul_le_mul_of_nonneg_right hFrameLe (by linarith)
    unfold ulpHalf at hLe ⊢
    linarith
  set oneSubT := Binary32.one.sub tSum
  have hTSm : Small tSum := ⟨hTSum.1, by
    rw [abs_of_nonneg hTSum.2.1]; linarith [hTUpper, band.t_cap]⟩
  have hOneSubTOp : oneSubT.Finite ∧
      |numerical32 oneSubT - (numerical32 Binary32.one - numerical32 tSum)| ≤ ulpHalf 0 := by
    by_cases hTZ : numerical32 tSum = 0
    · have hSub := sub_small small_one hTSm
      have hEq1 : numerical32 oneSubT = numerical32 Binary32.one :=
        rounded_unique (by simpa only [hTZ, sub_zero] using hSub.2) (exact_word small_one.1)
      refine ⟨hSub.1, ?_⟩
      rw [hEq1, hTZ]
      have hU0 : 0 ≤ ulpHalf 0 := ulpHalf_nonneg 0
      simpa using hU0
    · have hTPos : 0 < numerical32 tSum := lt_of_le_of_ne hTSum.2.1 (Ne.symm hTZ)
      exact binary32_sub_strict_error Binary32.one tSum (by decide) hTSum.1 0 (by omega) (by
        rw [one_value, abs_of_nonneg (by linarith [band.t_cap, hTUpper])]
        norm_num; linarith)
  have hOneSubTLo : band.oneSubTLo ≤ numerical32 oneSubT := by
    have hLo := (abs_le.mp hOneSubTOp.2).1
    rw [one_value] at hLo
    have hTO := band.t_ok
    unfold ulpHalf at hTO hTUpper hLo
    linarith
  have hOneSubTHi : numerical32 oneSubT ≤ 1 := by
    have hMono := (sub_small small_one hTSm).2.mono (exact_word small_one.1)
      (by linarith [hTSum.2.1])
    rw [one_value] at hMono
    exact hMono
  have hPw := controllerStep_pointwise controller hEnv.restart features action reward
  have hVDNew : (controller.step features action reward).1.vDelta.Finite ∧
      |numerical32 (controller.step features action reward).1.vDelta| ≤ env'.vDeltaMax := by
    rw [hPw.2.2.1]
    let xs := features.indices.map fun idx => (midAct.transient.deltaWeight.get idx).value
    change (Binary32.sumFrom .zero xs).Finite ∧
      |numerical32 (Binary32.sumFrom .zero xs)| ≤ env'.vDeltaMax
    have hXsFin : ∀ x ∈ xs, x.Finite := by
      intro x hx
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
      exact (hMidSlot action idx).1.dwFin
    have hPref : ∀ p q, xs = p ++ q → p ≠ [] →
        |(p.map numerical32).sum| ≤ (features.indices.length : ℚ) * env'.dwMax := by
      intro p q hpq hPNe
      have hMem : ∀ y ∈ p, |numerical32 y| ≤ env'.dwMax := by
        intro y hy
        have hyXs : y ∈ xs := hpq ▸ List.mem_append_left _ hy
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hyXs
        exact (hMidSlot action idx).1.dwBd
      have hPLen : p.length ≤ features.indices.length := by
        have hL := congrArg List.length hpq
        simp only [xs, List.length_map, List.length_append] at hL
        omega
      have hSumAbs : |(p.map numerical32).sum| ≤ (p.length : ℚ) * env'.dwMax := by
        clear hpq hPLen q hPNe
        induction p with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hA := hMem a List.mem_cons_self
          have hTl := ih (fun y hy => hMem y (List.mem_cons_of_mem _ hy))
          have hTri := abs_add_le (numerical32 a) (tl.map numerical32).sum
          linarith
      exact le_trans hSumAbs (mul_le_mul_of_nonneg_right (by exact_mod_cast hPLen) hEnv'NN.2.1)
    have hVDF := hAdm.vDeltaFits
    have hCap : (features.indices.length : ℚ) * env'.dwMax +
        (xs.length : ℚ) * ((2 : ℚ) ^ (max ((6 : Int) - 24) (-149)) / 2) < (2 : ℚ) ^ (6 : Int) := by
      rw [List.length_map]
      have hLe : (features.indices.length : ℚ) * (env'.dwMax + u) ≤ env'.vDeltaMax :=
        mul_le_mul_of_nonneg_right hLenQ (by linarith [hEnv'NN.2.1])
      unfold u ulpHalf at hLe
      norm_num at hLe ⊢; linarith
    have hSum := sumFrom_error_bound xs hXsFin ((features.indices.length : ℚ) * env'.dwMax)
      6 (by omega) hPref hCap
    refine ⟨hSum.1, ?_⟩
    have hExAbs : |(xs.map numerical32).sum| ≤ (features.indices.length : ℚ) * env'.dwMax := by
      by_cases hE : xs = []
      · rw [hE]; simp [mul_nonneg (Nat.cast_nonneg _) hEnv'NN.2.1]
      · exact hPref xs [] (by simp) hE
    have hTri := abs_add_le
      (numerical32 (Binary32.sumFrom .zero xs) - (xs.map numerical32).sum)
      (xs.map numerical32).sum
    rw [sub_add_cancel] at hTri
    rw [List.length_map] at hSum
    have hLe : (features.indices.length : ℚ) * (env'.dwMax + u) ≤ env'.vDeltaMax :=
      mul_le_mul_of_nonneg_right hLenQ (by linarith [hEnv'NN.2.1])
    unfold u ulpHalf at hLe
    linarith [hSum.2]
  have hSecAct : ∀ idx ∈ features.indices,
      SlotInEnv band env' (slotOf ((midAct.learnSecondLoop ctrlCfg features .zero).1) idx) ∧
      band.freshZLo ≤ numerical32
        (((midAct.learnSecondLoop ctrlCfg features .zero).1.transient.z.get idx).value) := by
    intro idx hMem
    have hSecPw := secondLoop_pointwise midAct features .zero
    have hAt := hSecPw.2.2.2.2.2.2 idx hMem
    have hMS := hMidSlot action idx
    have hElem := ctrlInEnv_secondLoop_elem band L R env hAdm midAct idx
      hMS.1 hMS.2.1 hMS.2.2.1 hMS.2.2.2.1 hMS.2.2.2.2.1 hMS.2.2.2.2.2.1
      (hAlphaMid idx) tSum hOneSubTOp.1 hOneSubTLo hOneSubTHi
    have hStep1Eq : slotOf (midAct.learnSecondLoop ctrlCfg features .zero).1 idx =
        slotOf (NumericState.secondLoopElement ctrlCfg false ctrlCfg.eta tSum midAct .zero
          idx).1 idx := by
      have hS := slotOf_eq_of_parts hAt.1 hAt.2.1 hAt.2.2
      simp only [hNoOvershoot, Bool.false_eq_true, ite_false] at hS
      exact hS
    rw [← slotOf_z, hStep1Eq]
    exact hElem
  have hDecEq : ctrlCfg.rule.gamma.mul ctrlCfg.lambda = decayOf .discounted := rfl
  refine ⟨⟨hPw.2.1, by rw [hPw.1]; exact hVFin, by rw [hPw.1]; exact hVBd, hVDNew.1, hVDNew.2,
      ?_, ?_⟩, hNoOvershoot, hDeltaOp.1, hDeltaErr, ?_, ?_⟩
  · intro row
    exact (hPw.2.2.2 row).1.trans (hEnv.rails row)
  · intro row idx
    by_cases hAct : action = row
    · subst hAct
      rw [controllerStep_row_action controller hEnv.restart features action reward, hDecEq]
      by_cases hMem : idx ∈ features.indices
      · exact (hSecAct idx hMem).1
      · have hSecPw := secondLoop_pointwise midAct features .zero
        have hAt := hSecPw.2.2.2.2.2.1 idx hMem
        have hEq := slotOf_eq_of_parts hAt.1 hAt.2.1 hAt.2.2
        rw [hEq]
        exact (hMidSlot action idx).1
    · rw [controllerStep_row_other controller hEnv.restart features action row hAct reward, hDecEq]
      exact (hMidSlot row idx).1
  · intro row idx hMem
    by_cases hAct : action = row
    · subst hAct
      rw [controllerStep_row_action controller hEnv.restart features action reward, hDecEq,
        second_loop_weights]
      exact (hMidSlot action idx).2.2.2.2.2.2 hMem
    · rw [controllerStep_row_other controller hEnv.restart features action row hAct reward, hDecEq]
      exact (hMidSlot row idx).2.2.2.2.2.2 hMem
  · intro idx hMem
    refine ⟨?_, ?_⟩
    · rw [controllerStep_row_action controller hEnv.restart features action reward, hDecEq]
      exact (hSecAct idx hMem).2
    · exact ((hPw.2.2.2 action).2.1 idx).mpr (Or.inr ⟨rfl, hMem⟩)

end PostRewardEnvelope

section MultiStepComposition

def PostRewardEnv.AllAdmissible (band : BetaBand) (L : ℕ) : PostRewardEnv → List ℚ → Prop
  | _, [] => True
  | env, R :: rest =>
      env.Admissible band L R ∧ (env.next band L R).AllAdmissible band L rest

theorem ctrlInEnv_of_orderEquiv {dim : Dimension} {actions : Nat}
    {band : BetaBand} {env : PostRewardEnv}
    {c1 c2 : Features.Controller ctrlCfg dim actions}
    (hEq : ControllerOrderEquiv c1 c2) (hEnv : CtrlInEnv band env c1) :
    CtrlInEnv band env c2 where
  restart := hEq.restart.symm.trans hEnv.restart
  vOldFin := hEq.vOld ▸ hEnv.vOldFin
  vOldBd := hEq.vOld ▸ hEnv.vOldBd
  vDeltaFin := hEq.vDelta ▸ hEnv.vDeltaFin
  vDeltaBd := hEq.vDelta ▸ hEnv.vDeltaBd
  rails row := (hEq.rows row).rails.symm.trans (hEnv.rails row)
  slots row idx := by
    rw [← (hEq.rows row).slotOf_eq idx]
    exact hEnv.slots row idx

theorem controllerStep_zDelta_zero_of_unlaid {cfg : Acorn.Config} {dim : Dimension}
    {actions : Nat} (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32)
    (row : Features.Action actions) (idx : FeatIdx dim)
    (hUnlaid : ¬(action = row ∧ idx ∈ features.indices)) :
    (((controller.step features action reward).1.learners.get row).state.transient.zDelta.get
      idx).value = .zero := by
  set v := (controller.predictAll features).get action
  set delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
  set decay := cfg.rule.gamma.mul cfg.lambda
  set st := (controller.learners.get row).state
  set mid := st.learnFirstLoop cfg delta controller.vDelta decay
  have hMidZD : (mid.transient.zDelta.get idx).value = .zero := by
    have hFPw := firstLoop_pointwise st (row_unique controller row)
      delta controller.vDelta decay
    by_cases hMem : idx ∈ st.transient.eligible
    · have hAt := hFPw.2.2.2.2.2.2 idx hMem
      have hZD := congrArg (fun r => r[1]) hAt.2.2
      cases hPrune : (st.firstLoopElement idx delta controller.vDelta decay).2
      · simp only [hPrune, Bool.false_eq_true, ↓reduceIte, registers, Vector.getElem_mk,
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hZD
        rw [hZD]
        simp only [NumericState.firstLoopElement, vector_get, Vector.getElem_set_self]
      · simp only [hPrune, ↓reduceIte, registers, Vector.getElem_replicate, Vector.getElem_mk,
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hZD
        exact hZD
    · have hAt := hFPw.2.2.2.2.2.1 idx hMem
      have hZD := congrArg (fun r => r[1]) hAt.2.2
      have hSupp := congrArg (fun r => r[1]) (row_supported controller row idx hMem)
      simp only [registers, Vector.getElem_replicate, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hZD hSupp
      exact hZD.trans hSupp
  by_cases hAct : action = row
  · subst hAct
    have hNotIn : idx ∉ features.indices := fun hIn => hUnlaid ⟨rfl, hIn⟩
    rw [controllerStep_row_action controller hRestart features action reward]
    have hSPw := secondLoop_pointwise mid features .zero
    have hAt := hSPw.2.2.2.2.2.1 idx hNotIn
    have hZD := congrArg (fun r => r[1]) hAt.2.2
    simp only [registers, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_succ, List.getElem_cons_zero] at hZD
    exact hZD.trans hMidZD
  · rw [controllerStep_row_other controller hRestart features action row hAct reward]
    exact hMidZD

private theorem zero_mul_numerical_eq (x : Binary32) (hFin : x.Finite) :
    (Binary32.zero.mul x).Finite ∧ numerical32 (Binary32.zero.mul x) = 0 := by
  have hOp := binary32_rounded_mul Binary32.zero x (by decide) hFin
    (by rw [zero_value, zero_mul, abs_zero]; norm_num)
  refine ⟨hOp.1, rounded_unique ?_ rounded_zero⟩
  simpa only [zero_value, zero_mul] using hOp.2

private theorem zero_add_small_eq (x : Binary32) (hSm : Small x) :
    Small (Binary32.zero.add x) ∧ numerical32 (Binary32.zero.add x) = numerical32 x := by
  have hOp := add_small small_zero hSm
  have hEq : numerical32 (Binary32.zero.add x) = numerical32 x :=
    rounded_unique (by simpa only [zero_value, zero_add] using hOp.2) (exact_word hSm.1)
  exact ⟨⟨hOp.1, by rw [hEq]; exact hSm.2⟩, hEq⟩

private theorem sub_zero_small_eq (x y : Binary32) (hX : Small x) (hYFin : y.Finite)
    (hY0 : numerical32 y = 0) :
    Small (x.sub y) ∧ numerical32 (x.sub y) = numerical32 x := by
  have hY : Small y := ⟨hYFin, by rw [hY0]; norm_num⟩
  have hOp := sub_small hX hY
  have hEq : numerical32 (x.sub y) = numerical32 x :=
    rounded_unique (by simpa only [hY0, sub_zero] using hOp.2) (exact_word hX.1)
  exact ⟨⟨hOp.1, by rw [hEq]; exact hX.2⟩, hEq⟩

theorem firstLoopElement_weight_nondecreasing {dim : Dimension}
    (st : NumericState ctrlCfg dim) (idx : FeatIdx dim) (delta vDelta : Binary32)
    (hW : Small (st.weights.get idx).value)
    (hWNN : 0 ≤ numerical32 (st.weights.get idx).value)
    (hDelta : Small delta) (hDeltaNN : 0 ≤ numerical32 delta)
    (hZ : Small (st.transient.z.get idx).value)
    (hZNN : 0 ≤ numerical32 (st.transient.z.get idx).value)
    (hZD0 : (st.transient.zDelta.get idx).value = .zero)
    (hVDFin : vDelta.Finite)
    (hProdCap : numerical32 delta * numerical32 (st.transient.z.get idx).value < 4)
    (hSumCap : numerical32 (st.weights.get idx).value +
      numerical32 delta * numerical32 (st.transient.z.get idx).value + 2 * ulpHalf 2 < 4) :
    let elem := (st.firstLoopElement idx delta vDelta (decayOf .discounted)).1
    Small (elem.weights.get idx).value ∧
      numerical32 (st.weights.get idx).value ≤ numerical32 (elem.weights.get idx).value := by
  dsimp only
  set w := (st.weights.get idx).value
  set z := (st.transient.z.get idx).value
  have hDZOp := binary32_mul_strict_error delta z hDelta.1 hZ.1 2 (by omega) (by
    rw [abs_of_nonneg (mul_nonneg hDeltaNN hZNN)]; norm_num; linarith)
  have hDZNN : 0 ≤ numerical32 (delta.mul z) := mul_nonneg' hDelta hZ hDeltaNN hZNN
  have hDZHi : numerical32 (delta.mul z) ≤ numerical32 delta * numerical32 z + ulpHalf 2 := by
    have hHi := (abs_le.mp hDZOp.2).2
    unfold ulpHalf; linarith
  have hDZSm : Small (delta.mul z) := ⟨hDZOp.1, by
    rw [abs_of_nonneg hDZNN]
    have hU2 : 0 ≤ ulpHalf 2 := ulpHalf_nonneg 2
    linarith⟩
  have hZDM := zero_mul_numerical_eq vDelta hVDFin
  have hDw := sub_zero_small_eq (delta.mul z) (Binary32.zero.mul vDelta) hDZSm hZDM.1 hZDM.2
  have hDwNN : 0 ≤ numerical32 ((delta.mul z).sub (Binary32.zero.mul vDelta)) := by
    rw [hDw.2]; exact hDZNN
  have hRawOp := binary32_add_finite_strict_error w ((delta.mul z).sub (Binary32.zero.mul vDelta))
    hW.1 hDw.1.1 2 (by omega) (by
    rw [hDw.2, abs_of_nonneg (add_nonneg hWNN hDZNN)]
    have hU2 : 0 ≤ ulpHalf 2 := ulpHalf_nonneg 2
    norm_num; linarith [hDZHi, hSumCap])
  have hRawGe : numerical32 w ≤
      numerical32 (w.add ((delta.mul z).sub (Binary32.zero.mul vDelta))) :=
    le_add_right hW hDw.1 hDwNN
  have hRawHi : numerical32 (w.add ((delta.mul z).sub (Binary32.zero.mul vDelta))) < 4 := by
    have hHi := (abs_le.mp hRawOp.2).2
    rw [hDw.2] at hHi
    unfold ulpHalf at hSumCap hDZHi
    linarith
  have hRawSm : Small (w.add ((delta.mul z).sub (Binary32.zero.mul vDelta))) := ⟨hRawOp.1, by
    rw [abs_of_nonneg (le_trans hWNN hRawGe)]; linarith⟩
  have hDom := ctrlCfg_domain_contains (w.add ((delta.mul z).sub (Binary32.zero.mul vDelta)))
    (by linarith [hRawSm.2])
  have hUnclip := weight_project_unclipped ctrlCfg.rule
    (w.add ((delta.mul z).sub (Binary32.zero.mul vDelta))) hRawOp.1 hDom.1 hDom.2
  have hElemW : ((st.firstLoopElement idx delta vDelta (decayOf .discounted)).1.weights.get
      idx).value = w.add ((delta.mul z).sub (Binary32.zero.mul vDelta)) := by
    have hZD0' : st.transient.zDelta[idx.val].value = .zero := by
      simpa only [vector_get] using hZD0
    have hEq := hUnclip.1
    dsimp only [w, z] at hEq ⊢
    simp only [NumericState.firstLoopElement, vector_get, Vector.getElem_set_self, hZD0']
    simpa only [vector_get] using hEq
  rw [hElemW]
  exact ⟨hRawSm, hRawGe⟩

theorem controllerStep_weight_nondecreasing {dim : Dimension} {actions : Nat}
    (controller : Features.Controller ctrlCfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32)
    (row : Features.Action actions) (idx : FeatIdx dim)
    (hW : Small ((controller.learners.get row).state.weights.get idx).value)
    (hWNN : 0 ≤ numerical32 ((controller.learners.get row).state.weights.get idx).value)
    (hDelta : Small ((reward.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld))
    (hDeltaNN : 0 ≤ numerical32 ((reward.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld))
    (hZ : Small ((controller.learners.get row).state.transient.z.get idx).value)
    (hZNN : 0 ≤ numerical32 ((controller.learners.get row).state.transient.z.get idx).value)
    (hZD0 : ((controller.learners.get row).state.transient.zDelta.get idx).value = .zero)
    (hVDFin : controller.vDelta.Finite)
    (hProdCap : numerical32 ((reward.add (ctrlCfg.rule.gamma.mul
      ((controller.predictAll features).get action))).sub controller.vOld) *
      numerical32 ((controller.learners.get row).state.transient.z.get idx).value < 4)
    (hSumCap : numerical32 ((controller.learners.get row).state.weights.get idx).value +
      numerical32 ((reward.add (ctrlCfg.rule.gamma.mul
        ((controller.predictAll features).get action))).sub controller.vOld) *
        numerical32 ((controller.learners.get row).state.transient.z.get idx).value +
      2 * ulpHalf 2 < 4) :
    numerical32 ((controller.learners.get row).state.weights.get idx).value ≤
      numerical32 (((controller.step features action reward).1.learners.get row).state.weights.get
        idx).value := by
  have hPw := controllerStep_pointwise controller hRestart features action reward
  have hRow := hPw.2.2.2 row
  by_cases hMem : idx ∈ (controller.learners.get row).state.transient.eligible
  · rw [hRow.2.2.2 idx hMem]
    exact (firstLoopElement_weight_nondecreasing (controller.learners.get row).state idx _
      controller.vDelta hW hWNN hDelta hDeltaNN hZ hZNN hZD0 hVDFin hProdCap hSumCap).2
  · rw [hRow.2.2.1 idx hMem]

theorem linearPrediction_ge_of_nonneg {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim)
    (wMax : ℚ) (hWMax : 0 ≤ wMax)
    (hNonneg : ∀ idx ∈ features.indices, 0 ≤ numerical32 (st.weights.get idx).value)
    (hBound : ∀ idx ∈ features.indices, numerical32 (st.weights.get idx).value ≤ wMax)
    (hCap : (features.indices.length : ℚ) * (wMax + ulpHalf 2) < 4) :
    Small (st.linearPrediction features) ∧
      0 ≤ numerical32 (st.linearPrediction features) ∧
      ∀ slot ∈ features.indices,
        numerical32 (st.weights.get slot).value ≤ numerical32 (st.linearPrediction features) := by
  rw [NumericState.linearPrediction_eq_sumFrom]
  have hU2 : 0 ≤ ulpHalf 2 := ulpHalf_nonneg 2
  have hAux : ∀ slots : List (FeatIdx dim),
      (∀ idx ∈ slots, 0 ≤ numerical32 (st.weights.get idx).value ∧
        numerical32 (st.weights.get idx).value ≤ wMax) →
      (slots.length : ℚ) * (wMax + ulpHalf 2) < 4 →
      let s := Binary32.sumFrom .zero (slots.map fun idx => (st.weights.get idx).value)
      Small s ∧ 0 ≤ numerical32 s ∧
        ∀ slot ∈ slots, numerical32 (st.weights.get slot).value ≤ numerical32 s := by
    intro slots
    induction slots using List.reverseRecOn with
    | nil =>
      intro _ _
      simp only [List.map_nil, Binary32.sumFrom_def, List.foldl_nil]
      exact ⟨small_zero, le_of_eq zero_value.symm, fun _ h => absurd h List.not_mem_nil⟩
    | append_singleton xs last ih =>
      intro hEach hLenCap
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hLenCap
      have hXsCap : (xs.length : ℚ) * (wMax + ulpHalf 2) < 4 := by nlinarith
      have hPrev := ih (fun idx h => hEach idx (List.mem_append_left _ h)) hXsCap
      have hLastB := hEach last (List.mem_append_right xs (List.mem_singleton.mpr rfl))
      have hLastFin : (st.weights.get last).value.Finite :=
        (weight_numerical_bound cfg.rule (st.weights.get last)).1
      have hLastSm : Small (st.weights.get last).value := ⟨hLastFin, by
        rw [abs_of_nonneg hLastB.1]
        have hGe1 : (1 : ℚ) ≤ (xs.length : ℚ) + 1 := by
          have : (0 : ℚ) ≤ (xs.length : ℚ) := Nat.cast_nonneg _
          linarith
        nlinarith⟩
      have hFullSm : Small (Binary32.sumFrom .zero ((xs ++ [last]).map fun idx =>
          (st.weights.get idx).value)) := by
        let ys := (xs ++ [last]).map fun idx => (st.weights.get idx).value
        have hYsFin : ∀ y ∈ ys, y.Finite := by
          intro y hy
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hy
          exact (weight_numerical_bound cfg.rule (st.weights.get idx)).1
        have hPref : ∀ p q, ys = p ++ q → p ≠ [] →
            |(p.map numerical32).sum| ≤ ((xs ++ [last]).length : ℚ) * wMax := by
          intro p q hpq hPNe
          have hMem : ∀ y ∈ p, |numerical32 y| ≤ wMax := by
            intro y hy
            have hyYs : y ∈ ys := hpq ▸ List.mem_append_left _ hy
            obtain ⟨idx, hIdx, rfl⟩ := List.mem_map.mp hyYs
            have hB := hEach idx hIdx
            rw [abs_of_nonneg hB.1]; exact hB.2
          have hPLen : p.length ≤ (xs ++ [last]).length := by
            have hL := congrArg List.length hpq
            simp only [ys, List.length_map, List.length_append] at hL ⊢
            omega
          have hSumAbs : |(p.map numerical32).sum| ≤ (p.length : ℚ) * wMax := by
            clear hpq hPLen q hPNe
            induction p with
            | nil => simp
            | cons a tl ihp =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              have hA := hMem a List.mem_cons_self
              have hTl := ihp (fun y hy => hMem y (List.mem_cons_of_mem _ hy))
              have hTri := abs_add_le (numerical32 a) (tl.map numerical32).sum
              linarith
          exact le_trans hSumAbs (mul_le_mul_of_nonneg_right (by exact_mod_cast hPLen) hWMax)
        have hSumB := sumFrom_error_bound ys hYsFin (((xs ++ [last]).length : ℚ) * wMax)
          2 (by omega) hPref (by
            have hLen : ys.length = (xs ++ [last]).length := List.length_map ..
            rw [hLen, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
            unfold ulpHalf at hLenCap
            norm_num at hLenCap ⊢; linarith)
        have hExAbs : |(ys.map numerical32).sum| ≤ ((xs ++ [last]).length : ℚ) * wMax := by
          have hNe : ys ≠ [] := by simp [ys]
          exact hPref ys [] (by simp) hNe
        have hTri := abs_add_le
          (numerical32 (Binary32.sumFrom .zero ys) - (ys.map numerical32).sum)
          (ys.map numerical32).sum
        rw [sub_add_cancel] at hTri
        have hLen : ys.length = (xs ++ [last]).length := List.length_map ..
        rw [hLen] at hSumB
        rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
          at hSumB hExAbs
        unfold ulpHalf at hLenCap
        exact ⟨hSumB.1, by linarith [hSumB.2]⟩
      have hStepEq : Binary32.sumFrom .zero ((xs ++ [last]).map fun idx =>
          (st.weights.get idx).value) =
          (Binary32.sumFrom .zero (xs.map fun idx => (st.weights.get idx).value)).add
            (st.weights.get last).value := by
        simp only [List.map_append, List.map_cons, List.map_nil, Binary32.sumFrom_append]
        rw [Binary32.sumFrom_def]; rfl
      refine ⟨hFullSm, ?_, ?_⟩
      · rw [hStepEq]
        exact add_nonneg' hPrev.1 hLastSm hPrev.2.1 hLastB.1
      · intro slot hSlot
        rw [hStepEq]
        rcases List.mem_append.mp hSlot with hInXs | hEqLast
        · exact le_trans (hPrev.2.2 slot hInXs) (le_add_right hPrev.1 hLastSm hLastB.1)
        · rw [List.mem_singleton.mp hEqLast]
          exact le_add_left hPrev.1 hLastSm hPrev.2.1
  exact hAux features.indices (fun idx h => ⟨hNonneg idx h, hBound idx h⟩) hCap

theorem linearPrediction_isZero_of_weights_zero {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim)
    (hZero : ∀ idx ∈ features.indices, (st.weights.get idx).value.isZero = true) :
    (st.linearPrediction features).isZero = true := by
  rw [NumericState.linearPrediction_eq_sumFrom, Binary32.sumFrom_def]
  apply zeroWord_foldlAdd _ _ (by decide)
  intro x hx
  obtain ⟨idx, hIdx, rfl⟩ := List.mem_map.mp hx
  exact hZero idx hIdx

theorem agent_action_of_nonneg_winner {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (agent : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (winner : Features.Action interface.actions.word.toNat)
    (wMax : ℚ) (hWMax : 0 ≤ wMax)
    (lower : Binary32) (hLowerSm : Small lower)
    (hGap : 0 < numerical32 (lower.sub tieWindow))
    (hUnserved : (explorerOf (Kernel.memoryAt world (executedAgent agent) start
      time).control).run.bind ExploratoryRun.serve = none)
    (hCalm : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt world (executedAgent agent) start time).control).rng).1 =
      none)
    (hWinNonneg : ∀ idx ∈ (laidAt agent world start time).features.indices,
      0 ≤ numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        time)).learners.get winner).state.weights.get idx).value)
    (hWinBound : ∀ idx ∈ (laidAt agent world start time).features.indices,
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        time)).learners.get winner).state.weights.get idx).value ≤ wMax)
    (hWinCap : ((laidAt agent world start time).features.indices.length : ℚ) *
      (wMax + ulpHalf 2) < 4)
    (winSlot : FeatIdx dimension)
    (hWinMem : winSlot ∈ (laidAt agent world start time).features.indices)
    (hWinLeads : numerical32 lower ≤
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        time)).learners.get winner).state.weights.get winSlot).value)
    (hCompZero : ∀ other, other ≠ winner →
      ∀ idx ∈ (laidAt agent world start time).features.indices,
        (((controlOf (Kernel.memoryAt world (executedAgent agent) start
          time)).learners.get other).state.weights.get idx).value.isZero = true) :
    Kernel.actionAt world (executedAgent agent) start time = winner := by
  let mem : Agent interface profile config criterion dimension planning :=
    Kernel.memoryAt world (executedAgent agent) start time
  let percept := Kernel.perceptAt world (executedAgent agent) start time
  let feat := (laidAt agent world start time).features
  let snap := (controlOf mem).snapshot feat declaredRate
  have hDrawn := (act_draws mem primitive declared percept).1
  have hSnapVal : ∀ row, snap.values.get row =
      ((controlOf mem).learners.get row).state.linearPrediction feat := by
    intro row
    dsimp only [snap]
    rw [Controller.snapshot_def, Controller.predictAll_def, get_map_vec]
  have hWinPred := linearPrediction_ge_of_nonneg ((controlOf mem).learners.get winner).state
    feat wMax hWMax hWinNonneg hWinBound hWinCap
  have hLone := lone_candidate snap winner
    (by rw [hSnapVal winner]; exact hWinPred.1)
    lower hLowerSm hGap
    (by rw [hSnapVal winner]; exact le_trans hWinLeads (hWinPred.2.2 winSlot hWinMem))
    (fun other hNe => by
      rw [hSnapVal other]
      exact linearPrediction_isZero_of_weights_zero _ feat (hCompZero other hNe))
  have hEps : snap.epsilon = declaredRate := by
    dsimp only [snap]; rw [Controller.snapshot_def]
  have hGreedy := Explorer.stepOver_greedy (explorerOf mem.control) snap hUnserved
    (by rw [hEps]; exact hCalm)
  change (mem.act percept).2.action = winner
  rw [hDrawn]
  change ((explorerOf mem.control).stepOver snap).1 = winner
  rw [hGreedy]
  exact hLone.2 _

theorem ctrlInEnv_fold {dim : Dimension} {actions : Nat}
    (band : BetaBand) (L : ℕ) :
    ∀ (steps : List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32))
      (rs : List ℚ) (env : PostRewardEnv)
      (controller : Features.Controller ctrlCfg dim actions),
      CtrlInEnv band env controller →
      env.AllAdmissible band L rs →
      List.Forall₂
        (fun s R => s.1.indices.length ≤ L ∧ s.2.2.Finite ∧ |numerical32 s.2.2| ≤ R)
        steps rs →
      CtrlInEnv band (env.fold band L rs) (controllerFold controller steps) ∧
        ∀ row idx, ∃ totalDelta activeSteps,
          activeSteps ≤ steps.length ∧
          MultiStepWeightTrace 6 row idx controller steps (totalDelta, activeSteps) ∧
          |numerical32 (((controllerFold controller steps).learners.get row).state.weights.get
              idx).value -
            (numerical32 ((controller.learners.get row).state.weights.get idx).value +
              totalDelta)| ≤
            4 * (activeSteps : ℚ) * ulpHalf 6 := by
  intro steps
  induction steps with
  | nil =>
    intro rs env controller hEnv _ hForall
    cases hForall
    refine ⟨hEnv, fun row idx => ⟨0, 0, le_rfl, ⟨rfl, rfl⟩, ?_⟩⟩
    simp [controllerFold]
  | cons s rest ih =>
    intro rs env controller hEnv hAdm hForall
    cases hForall with
    | cons hHead hTail =>
      rename_i R rRest
      obtain ⟨hAdmHere, hAdmRest⟩ := hAdm
      obtain ⟨hLen, hRewFin, hRewBd⟩ := hHead
      have hStep := ctrlInEnv_step band L R env hAdmHere controller hEnv s.1 hLen s.2.1 s.2.2
        hRewFin hRewBd
      have hRec := ih rRest (env.next band L R) (controller.step s.1 s.2.1 s.2.2).1
        hStep.1 hAdmRest hTail
      refine ⟨hRec.1, fun row idx => ?_⟩
      obtain ⟨dRest, aRest, hALe, hTraceRest, _⟩ := hRec.2 row idx
      let dHere := stepDeltaExact controller s.1 s.2.1 s.2.2 row idx
      let aHere := stepActiveCount controller row idx
      have hTrace : MultiStepWeightTrace 6 row idx controller (s :: rest)
          (dHere + dRest, aHere + aRest) :=
        ⟨hEnv.restart, fun hMem => hStep.2.2.2.2.1 row idx hMem,
          dRest, aRest, rfl, rfl, hTraceRest⟩
      have hAHereLe : aHere ≤ 1 := by
        dsimp only [aHere, stepActiveCount]
        split <;> omega
      refine ⟨dHere + dRest, aHere + aRest, by rw [List.length_cons]; omega, hTrace, ?_⟩
      exact controller_multiStep_weight 6 row idx (s :: rest) controller
        (dHere + dRest) (aHere + aRest) hTrace

theorem agent_young_step {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (young : agent.clock.toNat + time < config.tester.maturity) :
    controlOf (Kernel.memoryAt world (executedAgent agent) start (time + 1)) =
      ((controlOf (Kernel.memoryAt world (executedAgent agent) start time)).step
        (laidAt agent world start time).features (laidAt agent world start time).row
        (Kernel.perceptAt world (executedAgent agent) start time).reward).1 := by
  have hClock := loop_clock primitive agent world start time
  have hStepped := young_step primitive perStep
    (Kernel.memoryAt world (executedAgent agent) start time)
    (Kernel.perceptAt world (executedAgent agent) start time) (by omega)
  exact (congrArg (fun memory : Agent interface profile config .discounted dimension planning =>
    controlOf memory) (loop_step agent world start time)).trans hStepped

def agentSteps {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (agent : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (origin count : ℕ) :
    List (SwiftTd.ActiveSet dimension × Features.Action interface.actions.word.toNat ×
      Binary32) :=
  (List.range' origin count).map fun t =>
    ((laidAt agent world start t).features, (laidAt agent world start t).row,
      (Kernel.perceptAt world (executedAgent agent) start t).reward)

theorem agent_controller_fold {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (world : Kernel.World interface) (start : world.State) :
    ∀ (count origin : ℕ),
      agent.clock.toNat + (origin + count) ≤ config.tester.maturity →
      controlOf (Kernel.memoryAt world (executedAgent agent) start (origin + count)) =
        controllerFold (controlOf (Kernel.memoryAt world (executedAgent agent) start origin))
          (agentSteps agent world start origin count) := by
  intro count
  induction count with
  | zero =>
    intro origin _
    rfl
  | succ count ih =>
    intro origin young
    have hStep := agent_young_step primitive perStep agent world start origin (by omega)
    have hRec := ih (origin + 1) (by omega)
    have hAdd : origin + (count + 1) = origin + 1 + count := by omega
    rw [hAdd, hRec, hStep]
    unfold agentSteps controllerFold
    rw [List.range'_succ, List.map_cons, List.foldl_cons]

theorem loop_quietTight {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (history : List (Laid dimension interface.actions.word.toNat))
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) history)
    (tight : CtrlQuietTight (controlOf agent))
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (young : agent.clock.toNat + time ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < time →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fits : ∀ earlier, earlier < time →
      (laidAt agent world start earlier).features.indices.length ≤ 1999) :
    CtrlQuietTight (controlOf (Kernel.memoryAt world (executedAgent agent) start time)) := by
  induction time with
  | zero => exact tight
  | succ t ih =>
    have hPrevTight := ih (by omega)
      (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    obtain ⟨_, hPrevQuiet⟩ := loop_quiet primitive perStep agent history quiet ctrl world start t
      (by omega) (fun e he => silent e (by omega)) (fun e he => fits e (by omega))
    rw [agent_young_step primitive perStep agent world start t (by omega),
      silent t (by omega)]
    exact ctrlQuietTight_step hPrevQuiet hPrevTight _ _ (fits t (by omega))

private theorem list_forall₂_of_getElem {α β : Type} (P : α → β → Prop) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ (i : ℕ) (h1 : i < xs.length) (h2 : i < ys.length), P xs[i] ys[i]) →
      List.Forall₂ P xs ys
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, [], hL, _ => by simp at hL
  | [], _ :: _, hL, _ => by simp at hL
  | a :: as, b :: bs, hL, hAll =>
    List.Forall₂.cons (hAll 0 (by simp) (by simp))
      (list_forall₂_of_getElem P as bs
        (by simp only [List.length_cons, Nat.add_right_cancel_iff] at hL; exact hL)
        (fun i h1 h2 => hAll (i + 1) (by simp; omega) (by simp; omega)))

theorem agent_postReward_env {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (history : List (Laid dimension interface.actions.word.toNat))
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) history)
    (tight : CtrlQuietTight (controlOf agent))
    (world : Kernel.World interface) (start : world.State) (paid : ℕ)
    (band : BetaBand) (L : ℕ) (rs : List ℚ)
    (young : agent.clock.toNat + (paid + rs.length) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fitsBefore : ∀ earlier, earlier < paid →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (hAdm : PostRewardEnv.ofQuiet.AllAdmissible band L rs)
    (hPost : ∀ (i : ℕ) (hi : i < rs.length),
      (laidAt agent world start (paid + i)).features.indices.length ≤ L ∧
      (Kernel.perceptAt world (executedAgent agent) start (paid + i)).reward.Finite ∧
      |numerical32 (Kernel.perceptAt world (executedAgent agent) start (paid + i)).reward| ≤
        rs[i]) :
    CtrlInEnv band (PostRewardEnv.ofQuiet.fold band L rs)
        (controlOf (Kernel.memoryAt world (executedAgent agent) start (paid + rs.length))) ∧
      ∀ row idx, ∃ totalDelta activeSteps,
        activeSteps ≤ rs.length ∧
        MultiStepWeightTrace 6 row idx
          (controlOf (Kernel.memoryAt world (executedAgent agent) start paid))
          (agentSteps agent world start paid rs.length) (totalDelta, activeSteps) ∧
        |numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
            (paid + rs.length))).learners.get row).state.weights.get idx).value -
          (numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
            paid)).learners.get row).state.weights.get idx).value + totalDelta)| ≤
          4 * (activeSteps : ℚ) * ulpHalf 6 := by
  obtain ⟨_, hQPaid⟩ := loop_quiet primitive perStep agent history quiet ctrl world start paid
    (by omega) silent fitsBefore
  have hTPaid := loop_quietTight primitive perStep agent history quiet ctrl tight world start paid
    (by omega) silent fitsBefore
  have hEnvPaid := ctrlInEnv_of_ctrlQuiet band hQPaid hTPaid
  have hForall : List.Forall₂
      (fun s R => s.1.indices.length ≤ L ∧ s.2.2.Finite ∧ |numerical32 s.2.2| ≤ R)
      (agentSteps agent world start paid rs.length) rs := by
    apply list_forall₂_of_getElem _ _ _ (by simp [agentSteps])
    intro i hi1 hi2
    simp only [agentSteps, List.getElem_map, List.getElem_range']
    have hIdx : paid + 1 * i = paid + i := by omega
    rw [hIdx]
    exact hPost i hi2
  have hFold := ctrlInEnv_fold band L (agentSteps agent world start paid rs.length) rs
    PostRewardEnv.ofQuiet
    (controlOf (Kernel.memoryAt world (executedAgent agent) start paid))
    hEnvPaid hAdm hForall
  have hCtrlEq := agent_controller_fold primitive perStep agent world start rs.length paid young
  rw [hCtrlEq]
  refine ⟨hFold.1, fun row idx => ?_⟩
  obtain ⟨d, a, hALe, hTr, hBd⟩ := hFold.2 row idx
  refine ⟨d, a, by simp only [agentSteps, List.length_map, List.length_range'] at hALe; exact hALe,
    hTr, hBd⟩

theorem agent_postReward_ineligible_zero {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (paid k : ℕ)
    (young : agent.clock.toNat + (paid + k) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fitsBefore : ∀ earlier, earlier < paid →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (row : Features.Action interface.actions.word.toNat) (slot : FeatIdx dimension)
    (apartBefore : ∀ earlier, earlier < paid → paid ≤ earlier + creditReach .discounted →
      Kernel.actionAt world (executedAgent agent) start earlier = row →
      slot ∉ (laidAt agent world start earlier).features.indices)
    (apartAfter : ∀ s, paid ≤ s → s < paid + k →
      Kernel.actionAt world (executedAgent agent) start s = row →
      slot ∉ (laidAt agent world start s).features.indices) :
    slot ∉ ((controlOf (Kernel.memoryAt world (executedAgent agent) start
        (paid + k))).learners.get row).state.transient.eligible ∧
      (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        (paid + k))).learners.get row).state.weights.get slot).value.isZero = true := by
  obtain ⟨_, hQPaid⟩ := loop_quiet primitive perStep agent [] quiet ctrl world start paid
    (by omega) silent fitsBefore
  rw [List.nil_append] at hQPaid
  have hDorm := ctrlQuiet_dormant hQPaid row slot
    (unlaid_window agent world start paid (creditReach .discounted) row slot apartBefore)
  have hPersist := controller_fold_ineligible_persists row slot
    (agentSteps agent world start paid k)
    (controlOf (Kernel.memoryAt world (executedAgent agent) start paid))
    hQPaid.restart hDorm.1 (fun s hs hLay => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      have hR := List.mem_range'_1.mp ht
      have hAct : Kernel.actionAt world (executedAgent agent) start t = row :=
        (laidAt_row agent world start t).symm.trans hLay.1
      exact apartAfter t (by omega) (by omega) hAct hLay.2)
  have hCtrlEq := agent_controller_fold primitive perStep agent world start k paid young
  rw [hCtrlEq]
  dsimp only [controllerFold]
  exact ⟨hPersist.2.1, by rw [hPersist.2.2]; exact hDorm.2⟩

theorem agent_postReward_competitor_predict_zero {interface : Interface}
    {profile : FeatureProfile} {config : Features.Config} {dimension : Dimension}
    {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (world : Kernel.World interface) (start : world.State) (paid k : ℕ)
    (young : agent.clock.toNat + (paid + k) ≤ config.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero)
    (fitsBefore : ∀ earlier, earlier < paid →
      (laidAt agent world start earlier).features.indices.length ≤ 1999)
    (row : Features.Action interface.actions.word.toNat) (frame : SwiftTd.ActiveSet dimension)
    (apartBefore : ∀ slot ∈ frame.indices, ∀ earlier, earlier < paid →
      paid ≤ earlier + creditReach .discounted →
      Kernel.actionAt world (executedAgent agent) start earlier = row →
      slot ∉ (laidAt agent world start earlier).features.indices)
    (apartAfter : ∀ slot ∈ frame.indices, ∀ s, paid ≤ s → s < paid + k →
      Kernel.actionAt world (executedAgent agent) start s = row →
      slot ∉ (laidAt agent world start s).features.indices) :
    (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        (paid + k))).predictAll frame).get row).isZero = true := by
  rw [Controller.predictAll_def, get_map_vec]
  apply linearPrediction_isZero_of_weights_zero
  intro slot hSlot
  exact (agent_postReward_ineligible_zero primitive perStep agent quiet ctrl world start paid k
    young silent fitsBefore row slot (apartBefore slot hSlot) (apartAfter slot hSlot)).2

private theorem postReward_silent_weight_nondecreasing {dim : Dimension} {actions : Nat}
    {env : PostRewardEnv} (c : Features.Controller ctrlCfg dim actions)
    (hEnv : CtrlInEnv BetaBand.grid env c) (hWCap : env.wMax ≤ 6 / 10000)
    (hVOldZero : c.vOld.isZero = true)
    (hWNN : ∀ row idx, 0 ≤ numerical32 ((c.learners.get row).state.weights.get idx).value)
    (features : SwiftTd.ActiveSet dim) (hLen : features.indices.length ≤ 1712)
    (action row : Features.Action actions) (idx : FeatIdx dim)
    (hZD0 : ((c.learners.get row).state.transient.zDelta.get idx).value = .zero) :
    numerical32 ((c.learners.get row).state.weights.get idx).value ≤
      numerical32 (((c.step features action .zero).1.learners.get row).state.weights.get
        idx).value := by
  have hLenQ : (features.indices.length : ℚ) ≤ 1712 := by exact_mod_cast hLen
  have hVPred : Small ((c.predictAll features).get action) ∧
      0 ≤ numerical32 ((c.predictAll features).get action) := by
    rw [Controller.predictAll_def, get_map_vec]
    have hP := linearPrediction_ge_of_nonneg (c.learners.get action).state features
      (6 / 10000) (by norm_num) (fun i _ => hWNN action i)
      (fun i _ => by
        have hBd : |numerical32 ((c.learners.get action).state.weights.get i).value| ≤ env.wMax :=
          (hEnv.slots action i).wBd
        rw [abs_of_nonneg (hWNN action i)] at hBd; linarith)
      (by unfold ulpHalf; norm_num; nlinarith)
    exact ⟨hP.1, hP.2.1⟩
  have hVUpper : numerical32 ((c.predictAll features).get action) ≤ 2 := by
    rw [Controller.predictAll_def, get_map_vec]
    have hA := linearPrediction_approx (c.learners.get action).state features
      (6 / 10000) (by norm_num)
      (fun i _ => by
        have hBd : |numerical32 ((c.learners.get action).state.weights.get i).value| ≤ env.wMax :=
          (hEnv.slots action i).wBd
        linarith)
      2 (by omega) (by unfold ulpHalf; norm_num; nlinarith)
    have hHi := (abs_le.mp hA.2.2).2
    unfold ulpHalf at hHi; norm_num at hHi; nlinarith
  have hGammaSm : Small ctrlCfg.rule.gamma := ⟨ctrlCfg_gamma_bounds.1, by
    rw [abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1])]
    linarith [ctrlCfg_gamma_bounds.2.2]⟩
  have hGVOp := binary32_mul_strict_error ctrlCfg.rule.gamma ((c.predictAll features).get action)
    ctrlCfg_gamma_bounds.1 hVPred.1.1 2 (by omega) (by
    rw [abs_mul, abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1]), abs_of_nonneg hVPred.2]
    norm_num; nlinarith [ctrlCfg_gamma_bounds.2.2, hVUpper])
  have hGVNN : 0 ≤ numerical32 (ctrlCfg.rule.gamma.mul ((c.predictAll features).get action)) :=
    mul_nonneg' hGammaSm hVPred.1 (by linarith [ctrlCfg_gamma_bounds.2.1]) hVPred.2
  have hGVHi : numerical32 (ctrlCfg.rule.gamma.mul ((c.predictAll features).get action)) ≤ 3 := by
    have hHi := (abs_le.mp hGVOp.2).2
    have hLe : numerical32 ctrlCfg.rule.gamma *
        numerical32 ((c.predictAll features).get action) ≤ 2 := by
      nlinarith [ctrlCfg_gamma_bounds.2.2, hVUpper, hVPred.2]
    norm_num at hHi; linarith
  have hGVSm : Small (ctrlCfg.rule.gamma.mul ((c.predictAll features).get action)) :=
    ⟨hGVOp.1, by rw [abs_of_nonneg hGVNN]; linarith⟩
  have hAdd0 := zero_add_small_eq _ hGVSm
  have hDelta := sub_zero_small_eq _ _ hAdd0.1 (zero_finite hVOldZero) (zero_reads hVOldZero)
  have hDeltaNN : 0 ≤ numerical32 ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
      ((c.predictAll features).get action))).sub c.vOld) := by
    rw [hDelta.2, hAdd0.2]; exact hGVNN
  have hDeltaHi : numerical32 ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
      ((c.predictAll features).get action))).sub c.vOld) ≤ 3 := by
    rw [hDelta.2, hAdd0.2]; exact hGVHi
  have hS := hEnv.slots row idx
  have hWBd : |numerical32 ((c.learners.get row).state.weights.get idx).value| ≤ env.wMax := hS.wBd
  have hWSm : Small ((c.learners.get row).state.weights.get idx).value :=
    ⟨hS.wFin, by linarith⟩
  have hZLo : 0 ≤ numerical32 ((c.learners.get row).state.transient.z.get idx).value := hS.zLo
  have hZHi : numerical32 ((c.learners.get row).state.transient.z.get idx).value ≤ 53 / 100000 :=
    hS.zHi
  have hZSm : Small ((c.learners.get row).state.transient.z.get idx).value :=
    ⟨hS.zFin, by rw [abs_of_nonneg hZLo]; linarith⟩
  have hWLe : numerical32 ((c.learners.get row).state.weights.get idx).value ≤ 6 / 10000 := by
    rw [abs_of_nonneg (hWNN row idx)] at hWBd; linarith
  exact controllerStep_weight_nondecreasing c hEnv.restart features action .zero row idx
    hWSm (hWNN row idx) hDelta.1 hDeltaNN hZSm hZLo hZD0 hEnv.vDeltaFin
    (by nlinarith) (by unfold ulpHalf; norm_num; nlinarith)

private theorem tieWindow_le : numerical32 tieWindow ≤ 1 / 1000000 := by
  change (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) ≤ 1 / 1000000
  norm_num

private theorem agent_explorer_of_margin {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (agent : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (time : ℕ)
    (winner : Features.Action interface.actions.word.toNat) (limit : Int) (hLim : limit ≤ 33)
    (hUnserved : (explorerOf (Kernel.memoryAt world (executedAgent agent) start
      time).control).run.bind ExploratoryRun.serve = none)
    (hCalm : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt world (executedAgent agent) start time).control).rng).1 =
      none)
    (hCap : |numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        time)).predictAll (laidAt agent world start time).features).get winner) -
      numerical32 tieWindow| < (2 : ℚ) ^ limit)
    (hGap : ∀ other, other ≠ winner →
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
          time)).predictAll (laidAt agent world start time).features).get other) +
        numerical32 tieWindow + ulpHalf limit <
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
          time)).predictAll (laidAt agent world start time).features).get winner)) :
    explorerOf (Kernel.memoryAt world (executedAgent agent) start (time + 1)).control =
      ⟨none, (beginExploration interface.actions declaredRate
        (explorerOf (Kernel.memoryAt world (executedAgent agent) start
          time).control).rng).2.next.2⟩ := by
  let mem : Agent interface profile config criterion dimension planning :=
    Kernel.memoryAt world (executedAgent agent) start time
  let percept := Kernel.perceptAt world (executedAgent agent) start time
  let feat := (laidAt agent world start time).features
  let snap := (controlOf mem).snapshot feat declaredRate
  have hDrawn := (act_draws mem primitive declared percept).2
  have hSnapVal : ∀ row, snap.values.get row = ((controlOf mem).predictAll feat).get row := by
    intro row
    dsimp only [snap]
    rw [Controller.snapshot_def]
  have hCand := snapshot_candidates_of_margin snap winner limit hLim
    (fun row => by
      rw [hSnapVal row]
      exact prediction_finite (controlOf mem) feat row)
    (by rw [hSnapVal winner]; exact hCap)
    (fun other hNe => by rw [hSnapVal other, hSnapVal winner]; exact hGap other hNe)
  have hEps : snap.epsilon = declaredRate := by
    dsimp only [snap]
    rw [Controller.snapshot_def]
  change explorerOf (mem.act percept).1.control = _
  rw [hDrawn]
  change ((explorerOf mem.control).stepOver snap).2 = _
  unfold Explorer.stepOver
  rw [hUnserved]
  dsimp only
  rw [PolicySnapshot.drawPersistent_def, hEps]
  dsimp only
  rw [hCalm]
  dsimp only
  rw [PolicySnapshot.greedy_def, hCand.1, reservoir_cons]
  dsimp only
  rw [reservoir_nil, Rng.nextBelow_transition]
  rfl

private theorem explorer_after_quiet {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (agent : Agent interface profile config criterion dimension planning)
    (quiet : Quiet agent.control) (world : Kernel.World interface) (start : world.State)
    (paid : ℕ)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt world (executedAgent agent) start earlier).reward = .zero) :
    (∀ e, e ≤ paid → Kernel.actionAt world (executedAgent agent) start e =
        (explorerOf agent.control).actionAt e) ∧
      explorerOf (Kernel.memoryAt world (executedAgent agent) start (paid + 1)).control =
        (explorerOf agent.control).after (paid + 1) := by
  have hUnpaid : ∀ e, e < paid →
      (Kernel.perceptAt world (executedAgent agent) start e).reward.isZero = true := fun e he => by
    rw [silent e he]; rfl
  have hQPaid := quiet_actions primitive declared agent quiet world start paid hUnpaid
  have hExpPaid := act_explores (Kernel.memoryAt world (executedAgent agent) start paid)
    primitive declared hQPaid.1.control
    (Kernel.perceptAt world (executedAgent agent) start paid)
  refine ⟨fun e he => ?_, ?_⟩
  · exact (quiet_actions primitive declared agent quiet world start e
      (fun k hk => hUnpaid k (by omega))).2.2
  · change explorerOf ((Kernel.memoryAt world (executedAgent agent) start paid).act
      (Kernel.perceptAt world (executedAgent agent) start paid)).1.control = _
    rw [hExpPaid.2, hQPaid.2.1]
    rfl

private theorem sumFrom_zero_of_all_zero (xs : List Binary32)
    (h : ∀ x ∈ xs, x = .zero) : Binary32.sumFrom .zero xs = .zero := by
  rw [Binary32.sumFrom_def]
  induction xs with
  | nil => simp only [List.foldl_nil]
  | cons x rest ih =>
    rw [List.foldl_cons, h x List.mem_cons_self]
    have hZ : Binary32.zero.add Binary32.zero = .zero := by decide
    rw [hZ]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem cold_step0_exact {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (feat0 : SwiftTd.ActiveSet dimension) (act0 : Features.Action interface.actions.word.toNat)
    (hLen : feat0.indices.length ≤ 1999) :
    let c0 := controlOf (Agent.initial interface profile config .discounted dimension planning)
    let c1 := (c0.step feat0 act0 .zero).1
    (∀ row idx, ((c1.learners.get row).state.weights.get idx).value.isZero = true) ∧
      (∀ idx ∈ feat0.indices,
        ((c1.learners.get act0).state.transient.z.get idx).value = stepWord) ∧
      (∀ row idx, ¬(row = act0 ∧ idx ∈ feat0.indices) →
        ((c1.learners.get row).state.transient.z.get idx).value = .zero ∧
          idx ∉ (c1.learners.get row).state.transient.eligible) := by
  dsimp only
  set c0 := controlOf (Agent.initial interface profile config .discounted dimension planning)
  have hQ0 : CtrlQuiet .discounted c0 [] := ctrlQuiet_initial
  have hDorm0 : ∀ row idx,
      idx ∉ (c0.learners.get row).state.transient.eligible ∧
        ((c0.learners.get row).state.weights.get idx).value.isZero = true := fun row idx =>
    ctrlQuiet_dormant hQ0 row idx (fun s hs => nomatch hs)
  have hPw := controllerStep_pointwise c0 hQ0.restart feat0 act0 .zero
  have hDecEq : ctrlCfg.rule.gamma.mul ctrlCfg.lambda = decayOf .discounted := rfl
  have hMidEq : ∀ row idx,
      let v := (c0.predictAll feat0).get act0
      let delta := (Binary32.zero.add (ctrlCfg.rule.gamma.mul v)).sub c0.vOld
      let mid := (c0.learners.get row).state.learnFirstLoop ctrlCfg delta c0.vDelta
        (decayOf .discounted)
      (mid.weights.get idx).value = ((c0.learners.get row).state.weights.get idx).value ∧
        (mid.beta.get idx).value = ((c0.learners.get row).state.beta.get idx).value ∧
        registers mid idx = Vector.replicate 9 .zero := by
    intro row idx
    set v := (c0.predictAll feat0).get act0
    set delta := (Binary32.zero.add (ctrlCfg.rule.gamma.mul v)).sub c0.vOld
    have hFP := firstLoop_pointwise (c0.learners.get row).state (row_unique c0 row)
      delta c0.vDelta (decayOf .discounted)
    have hAt := hFP.2.2.2.2.2.1 idx (hDorm0 row idx).1
    have hSupp := row_supported c0 row idx (hDorm0 row idx).1
    exact ⟨congrArg Weight.value hAt.1, hAt.2.1, hAt.2.2.trans hSupp⟩
  have hLag : ((c0.predictAll feat0).get act0).isZero = true := ctrlQuiet_predict hQ0 feat0 act0
  have hDeltaZ : ((Binary32.zero.add (ctrlCfg.rule.gamma.mul
      ((c0.predictAll feat0).get act0))).sub c0.vOld).isZero = true :=
    zeroWord_sub (zeroWord_add (by decide)
      (finite_mul_zero ctrlCfg_gamma_bounds.1 hLag)) hQ0.vOld
  refine ⟨fun row idx => ?_, fun idx hIdx => ?_, fun row idx hNot => ?_⟩
  · rw [(hPw.2.2.2 row).2.2.1 idx (hDorm0 row idx).1]
    exact (hDorm0 row idx).2
  · rw [controllerStep_row_action c0 hQ0.restart feat0 act0 .zero, hDecEq]
    set delta := (Binary32.zero.add (ctrlCfg.rule.gamma.mul
      ((c0.predictAll feat0).get act0))).sub c0.vOld
    set mid := (c0.learners.get act0).state.learnFirstLoop ctrlCfg delta c0.vDelta
      (decayOf .discounted)
    have hMidEntry := fun slot => quiet_first_entry (c0.learners.get act0).state [] act0
      (hQ0.rows act0) (row_unique c0 act0) (row_supported c0 act0) hDeltaZ hQ0.vDelta slot
    have hEntry := quiet_entry mid feat0 hLen hMidEntry
    have hSec := secondLoop_pointwise mid feat0 .zero
    have hAt := (hSec.2.2.2.2.2.2 idx hIdx).2.2
    have hOv := hEntry.1
    simp only [hOv, Bool.false_eq_true, ite_false] at hAt
    have hTSum : Binary32.sumFrom .zero
        (feat0.indices.map fun i => (mid.transient.z.get i).value) = .zero := by
      apply sumFrom_zero_of_all_zero
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      have hR := congrArg (·[0]) (hMidEq act0 i).2.2
      simpa [registers] using hR
    have hQS := quiet_second mid idx
      (Binary32.sumFrom .zero (feat0.indices.map fun i => (mid.transient.z.get i).value))
      .zero (hMidEntry idx).1.beta
    have hZMid : (mid.transient.z.get idx).value = .zero := by
      have hR := congrArg (·[0]) (hMidEq act0 idx).2.2
      simpa [registers] using hR
    have hReg0 : (registers (mid.learnSecondLoop ctrlCfg feat0 .zero).1 idx)[0] =
        (Binary32.zero.add (stepWord.mul (Binary32.one.sub .zero))) := by
      have h0 := congrArg (·[0]) hAt
      rw [h0]
      have hZ1 := congrArg Slot.z hQS.1
      simp only [Slot.z, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero] at hZ1
      change (registers (NumericState.secondLoopElement ctrlCfg false ctrlCfg.eta
        (Binary32.sumFrom .zero (feat0.indices.map fun i => (mid.transient.z.get i).value))
        mid .zero idx).1 idx)[0] = _ at hZ1
      rw [hZ1, hTSum]
      change (mid.transient.z.get idx).value.add _ = _
      rw [hZMid]
    have hEval : Binary32.zero.add (stepWord.mul (Binary32.one.sub .zero)) = stepWord := by
      decide
    simpa [registers, hEval] using hReg0
  · have hNotEl :
        idx ∉ ((c0.step feat0 act0 .zero).1.learners.get row).state.transient.eligible := by
      rw [(hPw.2.2.2 row).2.1 idx]
      rintro (⟨hIn, _⟩ | ⟨hEq, hMem⟩)
      · exact (hDorm0 row idx).1 hIn
      · exact hNot ⟨hEq.symm, hMem⟩
    have hZ : (((c0.step feat0 act0 .zero).1.learners.get row).state.transient.z.get idx).value =
        .zero := by
      have hSupp := row_supported (c0.step feat0 act0 .zero).1 row idx hNotEl
      have h0 := congrArg (·[0]) hSupp
      simpa [registers] using h0
    exact ⟨hZ, hNotEl⟩

private theorem controllerStep_dormant_row {dim : Dimension} {actions : Nat}
    (band : BetaBand) (L : ℕ) (R : ℚ) (env : PostRewardEnv)
    (hAdm : env.Admissible band L R)
    (c : Features.Controller ctrlCfg dim actions) (hEnv : CtrlInEnv band env c)
    (feat : SwiftTd.ActiveSet dim) (hLen : feat.indices.length ≤ L)
    (act r : Features.Action actions) (rew : Binary32)
    (hDorm : ∀ idx, idx ∉ (c.learners.get r).state.transient.eligible ∧
      ((c.learners.get r).state.weights.get idx).value.isZero = true) :
    let c' := (c.step feat act rew).1
    (∀ idx, ((c'.learners.get r).state.weights.get idx).value.isZero = true) ∧
      (act = r → c'.vDelta.isZero = true) ∧
      (∀ idx, numerical32 ((c'.learners.get r).state.transient.z.get idx).value ≤ band.alphaHi) ∧
      (act ≠ r → ∀ idx,
        idx ∉ (c'.learners.get r).state.transient.eligible ∧
          ((c'.learners.get r).state.transient.z.get idx).value = .zero ∧
          ((c'.learners.get r).state.transient.zDelta.get idx).value = .zero) := by
  dsimp only
  have hPw := controllerStep_pointwise c hEnv.restart feat act rew
  set v := (c.predictAll feat).get act
  set delta := (rew.add (ctrlCfg.rule.gamma.mul v)).sub c.vOld
  set decay := ctrlCfg.rule.gamma.mul ctrlCfg.lambda
  set st := (c.learners.get r).state
  set mid := st.learnFirstLoop ctrlCfg delta c.vDelta decay
  have hFP := firstLoop_pointwise st (row_unique c r) delta c.vDelta decay
  have hMidEq : ∀ idx,
      (mid.weights.get idx).value = (st.weights.get idx).value ∧
        (mid.beta.get idx).value = (st.beta.get idx).value ∧
        registers mid idx = Vector.replicate 9 .zero := fun idx => by
    have hAt := hFP.2.2.2.2.2.1 idx (hDorm idx).1
    have hSupp := row_supported c r idx (hDorm idx).1
    exact ⟨congrArg Weight.value hAt.1, hAt.2.1, hAt.2.2.trans hSupp⟩
  have hWZero : ∀ idx, (((c.step feat act rew).1.learners.get r).state.weights.get
      idx).value.isZero = true := fun idx => by
    rw [(hPw.2.2.2 r).2.2.1 idx (hDorm idx).1]
    exact (hDorm idx).2
  have hVDZero : act = r → (c.step feat act rew).1.vDelta.isZero = true := fun hAct => by
    rw [hPw.2.2.1]
    subst hAct
    have hAll0 : Binary32.sumFrom .zero
        (feat.indices.map fun idx => (mid.transient.deltaWeight.get idx).value) = .zero := by
      apply sumFrom_zero_of_all_zero
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      have hR := congrArg (·[4]) (hMidEq i).2.2
      simpa [registers] using hR
    rw [hAll0]; rfl
  have hNeDorm : act ≠ r → ∀ idx,
      idx ∉ ((c.step feat act rew).1.learners.get r).state.transient.eligible ∧
        (((c.step feat act rew).1.learners.get r).state.transient.z.get idx).value = .zero ∧
        (((c.step feat act rew).1.learners.get r).state.transient.zDelta.get idx).value =
          .zero := by
    intro hNe idx
    have hNotEl : idx ∉ ((c.step feat act rew).1.learners.get r).state.transient.eligible := by
      rw [(hPw.2.2.2 r).2.1 idx]
      rintro (⟨hIn, _⟩ | ⟨hEq, _⟩)
      · exact (hDorm idx).1 hIn
      · exact hNe hEq
    have hSupp := row_supported (c.step feat act rew).1 r idx hNotEl
    refine ⟨hNotEl, ?_, ?_⟩
    · have h0 := congrArg (·[0]) hSupp; simpa [registers] using h0
    · have h1 := congrArg (·[1]) hSupp; simpa [registers] using h1
  refine ⟨hWZero, hVDZero, fun idx => ?_, hNeDorm⟩
  by_cases hAct : act = r
  · subst hAct
    rw [controllerStep_row_action c hEnv.restart feat act rew]
    have hSec := secondLoop_pointwise mid feat .zero
    by_cases hMem : idx ∈ feat.indices
    · have hBetaMid : ∀ i,
          ((mid.beta.get i).alpha).Finite ∧
            band.alphaLo ≤ numerical32 (mid.beta.get i).alpha ∧
            numerical32 (mid.beta.get i).alpha ≤ band.alphaHi := fun i => by
        have hS := hEnv.slots act i
        have hBRad : env.betaRad ≤ band.betaRadCap := by
          have hNext := hAdm.betaFits
          have hU := ulpHalf_nonneg 6
          have hU10 := ulpHalf_nonneg 10
          have hDM : 0 ≤ env.deltaBound L R := by
            unfold PostRewardEnv.deltaBound PostRewardEnv.vBound
            have h1 : 0 ≤ (L : ℚ) * (env.wMax + ulpHalf 6) :=
              mul_nonneg (Nat.cast_nonneg L) (by linarith [hAdm.nonnegW])
            linarith [hAdm.nonnegR, hAdm.nonnegVOld]
          have hMR : 0 ≤ band.metaRatioCap := by
            have hDiv : 0 ≤ (1001 / 1000000 : ℚ) / band.alphaLo :=
              div_nonneg (by norm_num) (le_of_lt band.alphaLo_pos)
            linarith [band.metaRatio_ok]
          have hMNN : 0 ≤ (band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + ulpHalf 6) +
              ulpHalf 10) * env.pMax + ulpHalf 6 := by
            have hF : 0 ≤ band.metaRatioCap * (env.deltaBound L R + env.vDeltaMax + ulpHalf 6) +
                ulpHalf 10 := by
              have hSumNN : 0 ≤ env.deltaBound L R + env.vDeltaMax + ulpHalf 6 := by
                linarith [hDM, hAdm.nonnegVDelta, hU]
              have hProd := mul_nonneg hMR hSumNN
              linarith
            have hP := mul_nonneg hF hAdm.nonnegP
            linarith
          unfold PostRewardEnv.next at hNext
          dsimp only at hNext
          linarith [hNext, hMNN, hU]
        have hBFin : (mid.beta.get i).value.Finite := by rw [(hMidEq i).2.1]; exact hS.betaFin
        have hBBd : |numerical32 (mid.beta.get i).value - numerical32 logStepWord| ≤
            band.betaRadCap := by
          rw [(hMidEq i).2.1]; exact le_trans hS.betaBd hBRad
        exact band.exp_in_band (mid.beta.get i).value hBFin hBBd
      have hFrameLe : (feat.indices.length : ℚ) ≤ (band.frameCap : ℚ) := by
        exact_mod_cast le_trans hLen hAdm.frameFits
      have hRateSum := sumFrom_nonneg_bound
        (feat.indices.map fun i => (mid.beta.get i).alpha)
        (fun x hx => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
          exact ⟨(hBetaMid i).1, by linarith [(hBetaMid i).2.1, band.alphaLo_pos]⟩)
        ((feat.indices.length : ℚ) * band.alphaHi) (-3) (by omega)
        (by
          have hSumLe : ∀ xs : List (FeatIdx dim),
              ((xs.map fun i => (mid.beta.get i).alpha).map numerical32).sum ≤
                (xs.length : ℚ) * band.alphaHi := by
            intro xs
            induction xs with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith [(hBetaMid a).2.2]
          exact hSumLe feat.indices)
        (by
          rw [List.length_map]
          have hLe : (feat.indices.length : ℚ) * (band.alphaHi + ulpHalf (-3)) ≤
              (band.frameCap : ℚ) * (band.alphaHi + ulpHalf (-3)) :=
            mul_le_mul_of_nonneg_right hFrameLe
              (by linarith [band.alphaLo_pos, band.alpha_ordered, ulpHalf_nonneg (-3)])
          have hRC := band.rate_cap
          unfold ulpHalf at hLe hRC
          linarith)
      have hNoOv : ctrlCfg.eta.less (Binary32.sumFrom .zero
          (feat.indices.map fun i => (mid.beta.get i).alpha)) = false := by
        rw [Binary32.less_eq_key]
        have hNotLt : ¬ctrlCfg.eta.key < (Binary32.sumFrom .zero
            (feat.indices.map fun i => (mid.beta.get i).alpha)).key := by
          intro hLt
          have hValLt := (numerical32_strict_order _ _ ctrlCfg_eta_gt.1 hRateSum.1).mpr hLt
          have hSumLe : ((feat.indices.map fun i => (mid.beta.get i).alpha).map
              numerical32).sum ≤ (feat.indices.length : ℚ) * band.alphaHi := by
            have hAux : ∀ xs : List (FeatIdx dim),
                ((xs.map fun i => (mid.beta.get i).alpha).map numerical32).sum ≤
                  (xs.length : ℚ) * band.alphaHi := by
              intro xs
              induction xs with
              | nil => simp
              | cons a tl ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                  Nat.cast_one]
                linarith [(hBetaMid a).2.2]
            exact hAux feat.indices
          have hHi := (abs_le.mp hRateSum.2.2).2
          rw [List.length_map] at hHi
          have hLe : (feat.indices.length : ℚ) * (band.alphaHi + ulpHalf (-3)) ≤
              (band.frameCap : ℚ) * (band.alphaHi + ulpHalf (-3)) :=
            mul_le_mul_of_nonneg_right hFrameLe
              (by linarith [band.alphaLo_pos, band.alpha_ordered, ulpHalf_nonneg (-3)])
          have hRO := band.rate_ok
          unfold ulpHalf at hLe hRO
          linarith [ctrlCfg_eta_gt.2]
        simp [hNotLt]
      have hTSum : Binary32.sumFrom .zero
          (feat.indices.map fun i => (mid.transient.z.get i).value) = .zero := by
        apply sumFrom_zero_of_all_zero
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        have hR := congrArg (·[0]) (hMidEq i).2.2
        simpa [registers] using hR
      have hAt := (hSec.2.2.2.2.2.2 idx hMem).2.2
      simp only [hNoOv, Bool.false_eq_true, ite_false] at hAt
      have hReg0 := congrArg (·[0]) hAt
      have hZMid : (mid.transient.z.get idx).value = .zero := by
        have hR := congrArg (·[0]) (hMidEq idx).2.2; simpa [registers] using hR
      have hScale1 : ctrlCfg.eta.div ctrlCfg.eta = Binary32.one := by decide
      have hOneSub0 : Binary32.one.sub .zero = Binary32.one := by decide
      have hA := hBetaMid idx
      have hASm : Small (mid.beta.get idx).alpha :=
        ⟨hA.1, by
          rw [abs_of_nonneg (by linarith [hA.2.1, band.alphaLo_pos])]
          linarith [hA.2.2, band.alphaHi_le_one]⟩
      have hScaleMul := one_mul_numerical_eq (mid.beta.get idx).alpha hASm
      have hMul1 := mul_small ⟨hScaleMul.1, by rw [hScaleMul.2]; exact hASm.2⟩ small_one
      have hMul1Eq : numerical32 ((Binary32.one.mul (mid.beta.get idx).alpha).mul Binary32.one) =
          numerical32 (mid.beta.get idx).alpha := by
        have hEq := rounded_unique (by simpa only [hScaleMul.2, one_value, mul_one] using hMul1.2)
          (exact_word hA.1)
        exact hEq
      have hAdd0 := zero_add_small_eq ((Binary32.one.mul (mid.beta.get idx).alpha).mul Binary32.one)
        ⟨hMul1.1, by rw [hMul1Eq]; exact hASm.2⟩
      change numerical32 ((registers (mid.learnSecondLoop ctrlCfg feat .zero).1 idx)[0]) ≤ _
      rw [hReg0, hTSum]
      simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt,
        registers, vector_get, Vector.getElem_set_self, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, hScale1, hOneSub0]
      have hZMid' : mid.transient.z[idx.val].value = .zero := hZMid
      have hAlpha' : mid.beta[idx.val].alpha = (mid.beta.get idx).alpha := rfl
      rw [hZMid', hAlpha', hAdd0.2, hMul1Eq]
      exact hA.2.2
    · have hAt := (hSec.2.2.2.2.2.1 idx hMem).2.2
      have hReg0 := congrArg (·[0]) hAt
      have hZMid : (mid.transient.z.get idx).value = .zero := by
        have hR := congrArg (·[0]) (hMidEq idx).2.2; simpa [registers] using hR
      change numerical32 ((registers (mid.learnSecondLoop ctrlCfg feat .zero).1 idx)[0]) ≤ _
      rw [hReg0]
      change numerical32 (mid.transient.z.get idx).value ≤ _
      rw [hZMid, zero_value]
      linarith [band.alphaLo_pos, band.alpha_ordered]
  · rw [(hNeDorm hAct idx).2.1, zero_value]
    linarith [band.alphaLo_pos, band.alpha_ordered]

private theorem controllerStep_weight_approx_0 {dim : Dimension} {actions : Nat}
    (c : Features.Controller ctrlCfg dim actions) (hRestart : c.restartPending = false)
    (feat : SwiftTd.ActiveSet dim) (act row : Features.Action actions) (rew : Binary32)
    (idx : FeatIdx dim)
    (hDeltaFin : ((rew.add (ctrlCfg.rule.gamma.mul
      ((c.predictAll feat).get act))).sub c.vOld).Finite)
    (hVDFin : c.vDelta.Finite)
    (hWAbs : |numerical32 ((c.learners.get row).state.weights.get idx).value| ≤ 1 / 10)
    (hZFin : ((c.learners.get row).state.transient.z.get idx).value.Finite)
    (hZDFin : ((c.learners.get row).state.transient.zDelta.get idx).value.Finite)
    (hP1 : |numerical32 ((rew.add (ctrlCfg.rule.gamma.mul
        ((c.predictAll feat).get act))).sub c.vOld) *
      numerical32 ((c.learners.get row).state.transient.z.get idx).value| < 1)
    (hP2 : |numerical32 ((c.learners.get row).state.transient.zDelta.get idx).value *
      numerical32 c.vDelta| < 1)
    (hEx : |exactWeightDelta
      (numerical32 ((rew.add (ctrlCfg.rule.gamma.mul
        ((c.predictAll feat).get act))).sub c.vOld))
      (numerical32 ((c.learners.get row).state.transient.z.get idx).value)
      (numerical32 ((c.learners.get row).state.transient.zDelta.get idx).value)
      (numerical32 c.vDelta)| + 4 * ulpHalf 0 < 1 / 2) :
    let delta := (rew.add (ctrlCfg.rule.gamma.mul ((c.predictAll feat).get act))).sub c.vOld
    |numerical32 (((c.step feat act rew).1.learners.get row).state.weights.get idx).value -
      (numerical32 ((c.learners.get row).state.weights.get idx).value +
        exactWeightDelta (numerical32 delta)
          (numerical32 ((c.learners.get row).state.transient.z.get idx).value)
          (numerical32 ((c.learners.get row).state.transient.zDelta.get idx).value)
          (numerical32 c.vDelta))| ≤ 4 * ulpHalf 0 := by
  dsimp only
  set st := (c.learners.get row).state
  set delta := (rew.add (ctrlCfg.rule.gamma.mul ((c.predictAll feat).get act))).sub c.vOld
  have hPw := controllerStep_pointwise c hRestart feat act rew
  by_cases hEl : idx ∈ st.transient.eligible
  · rw [(hPw.2.2.2 row).2.2.2 idx hEl]
    have hDomBds : numerical32 ctrlCfg.rule.domain.range.lower ≤ -64 ∧
        64 ≤ numerical32 ctrlCfg.rule.domain.range.upper := by
      have hLo := (ctrlCfg_domain_contains ⟨0xc2800000⟩
        (by change |(-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)| ≤ 64; norm_num)).1
      have hHi := (ctrlCfg_domain_contains ⟨0x42800000⟩
        (by change |(1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)| ≤ 64; norm_num)).2
      have h1 : numerical32 ⟨0xc2800000⟩ = -64 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
      have h2 : numerical32 ⟨0x42800000⟩ = 64 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
      rw [h1] at hLo; rw [h2] at hHi; exact ⟨hLo, hHi⟩
    have hExLt : |exactWeightDelta (numerical32 delta)
        (numerical32 (st.transient.z.get idx).value)
        (numerical32 (st.transient.zDelta.get idx).value)
        (numerical32 c.vDelta)| < 1 / 2 := by
      have hU := ulpHalf_nonneg 0; linarith
    have hSumAbs := abs_add_le (numerical32 (st.weights.get idx).value)
      (exactWeightDelta (numerical32 delta)
        (numerical32 (st.transient.z.get idx).value)
        (numerical32 (st.transient.zDelta.get idx).value)
        (numerical32 c.vDelta))
    have hApprox := firstLoopElement_weight_approx st idx delta c.vDelta
      (ctrlCfg.rule.gamma.mul ctrlCfg.lambda) 0 (by omega) hDeltaFin hVDFin hZFin hZDFin
      (by simpa using hP1) (by simpa using hP2)
      (by unfold ulpHalf at hEx ⊢; norm_num at hEx ⊢; linarith)
      (by
        unfold ulpHalf at hEx ⊢; norm_num at hEx ⊢
        linarith [hWAbs, hEx, hSumAbs])
      (by
        have h1 := (abs_le.mp hWAbs).1
        have h2 := (abs_le.mp (le_of_lt hExLt)).1
        unfold ulpHalf; norm_num; linarith [hDomBds.1])
      (by
        have h1 := (abs_le.mp hWAbs).2
        have h2 := (abs_le.mp (le_of_lt hExLt)).2
        unfold ulpHalf; norm_num; linarith [hDomBds.2])
    exact hApprox.2.2.2.2.2
  · rw [(hPw.2.2.2 row).2.2.1 idx hEl]
    have hSupp := row_supported c row idx hEl
    have hZ0 : (st.transient.z.get idx).value = .zero := by
      have h0 := congrArg (·[0]) hSupp; simpa [registers] using h0
    have hZD0 : (st.transient.zDelta.get idx).value = .zero := by
      have h1 := congrArg (·[1]) hSupp; simpa [registers] using h1
    rw [hZ0, hZD0]
    simp only [exactWeightDelta, zero_value, mul_zero, zero_mul, sub_self, add_zero]
    change |numerical32 (st.weights.get idx).value - numerical32 (st.weights.get idx).value| ≤ _
    rw [sub_self, abs_zero]
    linarith [ulpHalf_nonneg 0]

private theorem list_sum_ge_countP {α : Type} (xs : List α) (f : α → ℚ) (p : α → Bool)
    (a b : ℚ) (hTrue : ∀ x ∈ xs, p x = true → a ≤ f x) (hAll : ∀ x ∈ xs, b ≤ f x) :
    (xs.countP p : ℚ) * a + ((xs.length - xs.countP p : ℕ) : ℚ) * b ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hRec := ih (fun y hy hp => hTrue y (List.mem_cons_of_mem _ hy) hp)
      (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    have hLe : rest.countP p ≤ rest.length := List.countP_le_length
    cases hp : p x with
    | true =>
      have hFx := hTrue x List.mem_cons_self hp
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, hp, ↓reduceIte]
      have hSub : rest.length + 1 - (rest.countP p + 1) = rest.length - rest.countP p := by omega
      rw [hSub]
      push_cast
      linarith
    | false =>
      have hFx := hAll x List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, hp,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hSub : rest.length + 1 - rest.countP p = (rest.length - rest.countP p) + 1 := by omega
      rw [hSub]
      push_cast
      linarith

private theorem list_sum_le_const {α : Type} (xs : List α) (f : α → ℚ) (u : ℚ)
    (hAll : ∀ x ∈ xs, f x ≤ u) :
    (xs.map f).sum ≤ (xs.length : ℚ) * u := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hFx := hAll x List.mem_cons_self
    have hRec := ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith

private theorem linearPrediction_lower_of_counts {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim)
    (p : FeatIdx dim → Bool) (a b wCap : ℚ) (hCapNN : 0 ≤ wCap)
    (hAbs : ∀ idx ∈ features.indices, |numerical32 (st.weights.get idx).value| ≤ wCap)
    (hTrue : ∀ idx ∈ features.indices, p idx = true →
      a ≤ numerical32 (st.weights.get idx).value)
    (hAll : ∀ idx ∈ features.indices, b ≤ numerical32 (st.weights.get idx).value)
    (limit : Int) (hLim : limit ≤ 33)
    (hFit : (features.indices.length : ℚ) * (wCap + ulpHalf limit) < (2 : ℚ) ^ limit) :
    (features.indices.countP p : ℚ) * a +
        ((features.indices.length - features.indices.countP p : ℕ) : ℚ) * b -
        (features.indices.length : ℚ) * ulpHalf limit ≤
      numerical32 (st.linearPrediction features) := by
  have hApprox := linearPrediction_approx st features wCap hCapNN hAbs limit hLim hFit
  have hLo := (abs_le.mp hApprox.2.1).1
  have hSum := list_sum_ge_countP features.indices
    (fun idx => numerical32 (st.weights.get idx).value) p a b hTrue hAll
  linarith

private theorem linearPrediction_upper_of_bound {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim)
    (u wCap : ℚ) (hCapNN : 0 ≤ wCap)
    (hAbs : ∀ idx ∈ features.indices, |numerical32 (st.weights.get idx).value| ≤ wCap)
    (hAll : ∀ idx ∈ features.indices, numerical32 (st.weights.get idx).value ≤ u)
    (limit : Int) (hLim : limit ≤ 33)
    (hFit : (features.indices.length : ℚ) * (wCap + ulpHalf limit) < (2 : ℚ) ^ limit) :
    numerical32 (st.linearPrediction features) ≤
      (features.indices.length : ℚ) * (u + ulpHalf limit) := by
  have hApprox := linearPrediction_approx st features wCap hCapNN hAbs limit hLim hFit
  have hHi := (abs_le.mp hApprox.2.1).2
  have hSum := list_sum_le_const features.indices
    (fun idx => numerical32 (st.weights.get idx).value) u hAll
  linarith

private theorem countP_ge_of_nodup_subset {α : Type}
    (sub xs : List α) (p : α → Bool) (hNodup : sub.Nodup)
    (hSub : ∀ x ∈ sub, x ∈ xs ∧ p x = true) :
    sub.length ≤ xs.countP p := by
  classical
  rw [List.countP_eq_length_filter]
  have hFilt : ∀ x ∈ sub, x ∈ xs.filter p := fun x hx =>
    List.mem_filter.mpr (hSub x hx)
  have hFin : sub.toFinset ⊆ (xs.filter p).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hFilt x (List.mem_toFinset.mp hx))
  have hCard := Finset.card_le_card hFin
  rw [List.toFinset_card_of_nodup hNodup] at hCard
  exact le_trans hCard (List.toFinset_card_le (xs.filter p))

end MultiStepComposition

section GridFrameAcquisition

open AcornVerif.CurrentConcealedTarget

private theorem postReward_admissible_step0_grid (L : ℕ) (hL : L ≤ 1760) :
    PostRewardEnv.ofQuiet.Admissible BetaBand.grid L 1 := by
  have hLQ : (L : ℚ) ≤ 1760 := by exact_mod_cast hL
  have hLNN : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
  refine ⟨by simp [PostRewardEnv.ofQuiet], by simp [PostRewardEnv.ofQuiet],
    by simp [PostRewardEnv.ofQuiet], by simp [PostRewardEnv.ofQuiet],
    by simp [PostRewardEnv.ofQuiet], by simp [PostRewardEnv.ofQuiet],
    by simp [PostRewardEnv.ofQuiet], by norm_num, hL,
    by simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
        PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_,
    by simp only [PostRewardEnv.ofQuiet, PostRewardEnv.vBound,
        PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]; norm_num,
    ?_, ?_⟩
  all_goals
    simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
      PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
    norm_num
    nlinarith only [hLQ, hLNN]

theorem grid_1712_admissible_twoStep :
    PostRewardEnv.ofQuiet.AllAdmissible BetaBand.grid 1712 [1, 0] := by
  refine ⟨postReward_admissible_step0_grid 1712 (by omega), ?_, trivial⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
      PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
    norm_num

theorem unpopulated_grid_postReward_env {worldCfg : Host.WorldConfig}
    (bare : Unpopulated worldCfg) (mode : TaskFeatureMode)
    (seed : UInt64) (selection : Host.AgentSelection) (planning : PlanningSelection)
    (order : StepOrder) (profile : FeatureProfile) (dimension : Dimension)
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (start : Option (Live worldCfg)) (paid : ℕ) (rs : List ℚ)
    (letCfg : Features.Config := (AgentConstruction.standard seed selection planning order).config)
    (hCfg : letCfg = (AgentConstruction.standard seed selection planning order).config)
    (young : paid + rs.length ≤ letCfg.tester.maturity)
    (silent : ∀ earlier, earlier < paid →
      (Kernel.perceptAt (gridWorld worldCfg mode)
        (executedAgent (Agent.initial Grid.interface profile letCfg .discounted dimension
          planning)) start earlier).reward = .zero)
    (hAdm : PostRewardEnv.ofQuiet.AllAdmissible BetaBand.grid 1712 rs)
    (hRewards : ∀ (i : ℕ) (hi : i < rs.length),
      (Kernel.perceptAt (gridWorld worldCfg mode)
        (executedAgent (Agent.initial Grid.interface profile letCfg .discounted dimension
          planning)) start (paid + i)).reward.Finite ∧
      |numerical32 (Kernel.perceptAt (gridWorld worldCfg mode)
        (executedAgent (Agent.initial Grid.interface profile letCfg .discounted dimension
          planning)) start (paid + i)).reward| ≤ rs[i]) :
    let agent := Agent.initial Grid.interface profile letCfg .discounted dimension planning
    CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.fold BetaBand.grid 1712 rs)
        (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start
          (paid + rs.length))) ∧
      ∀ row idx, ∃ totalDelta activeSteps,
        activeSteps ≤ rs.length ∧
        MultiStepWeightTrace 6 row idx
          (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start paid))
          (agentSteps agent (gridWorld worldCfg mode) start paid rs.length)
          (totalDelta, activeSteps) ∧
        |numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
            start (paid + rs.length))).learners.get row).state.weights.get idx).value -
          (numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
            start paid)).learners.get row).state.weights.get idx).value + totalDelta)| ≤
          4 * (activeSteps : ℚ) * ulpHalf 6 := by
  dsimp only
  let agent := Agent.initial Grid.interface profile letCfg .discounted dimension planning
  have hBare1712 : bareSlots letCfg = 1712 := by
    rw [hCfg]; exact standard_slots seed selection planning order
  have hFitsAll : ∀ t, (laidAt agent (gridWorld worldCfg mode) start t).features.indices.length ≤
      1712 := fun t => by
    have hF := unpopulated_frame bare mode .learnThenAct
      (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start t)
      (Kernel.stateAt (gridWorld worldCfg mode) (executedAgent agent) start t)
    rw [hBare1712] at hF
    exact hF
  have hColdClock : agent.clock.toNat = 0 := rfl
  exact agent_postReward_env primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    ctrlQuietTight_initial (gridWorld worldCfg mode) start paid BetaBand.grid 1712 rs
    (by rw [hColdClock]; omega) silent
    (fun earlier _ => le_trans (hFitsAll earlier) (by omega))
    hAdm
    (fun i hi => ⟨hFitsAll (paid + i), (hRewards i hi).1, (hRewards i hi).2⟩)

theorem unpopulated_grid_postReward_second_decision {worldCfg : Host.WorldConfig}
    (bare : Unpopulated worldCfg) (mode : TaskFeatureMode)
    (seed : UInt64) (selection : Host.AgentSelection) (planning : PlanningSelection)
    (order : StepOrder) (profile : FeatureProfile) (dimension : Dimension)
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (declared : profile.rate = .declared)
    (start : Option (Live worldCfg))
    (young : 3 ≤
      (AgentConstruction.standard seed selection planning order).config.tester.maturity)
    (silent0 : (Kernel.perceptAt (gridWorld worldCfg mode)
      (executedAgent (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning)) start 0).reward = .zero)
    (pays1 : (Kernel.perceptAt (gridWorld worldCfg mode)
      (executedAgent (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning)) start 1).reward = .one)
    (postSilent2 : (Kernel.perceptAt (gridWorld worldCfg mode)
      (executedAgent (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning)) start 2).reward = .zero)
    (hPaidOther : Kernel.actionAt (gridWorld worldCfg mode)
      (executedAgent (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning)) start 1 ≠
      Kernel.actionAt (gridWorld worldCfg mode)
        (executedAgent (Agent.initial Grid.interface profile
          (AgentConstruction.standard seed selection planning order).config .discounted
          dimension planning)) start 0)
    (hOverlap3 : (laidAt (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning) (gridWorld worldCfg mode) start 3).features.indices.length + 1 <
      9 * ((laidAt (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning) (gridWorld worldCfg mode) start 3).features.indices.countP
          fun idx => decide (idx ∈ (laidAt (Agent.initial Grid.interface profile
            (AgentConstruction.standard seed selection planning order).config .discounted
            dimension planning) (gridWorld worldCfg mode) start 0).features.indices)))
    (hUnserved3 : (explorerOf (Kernel.memoryAt (gridWorld worldCfg mode)
      (executedAgent (Agent.initial Grid.interface profile
        (AgentConstruction.standard seed selection planning order).config .discounted
        dimension planning)) start 3).control).run.bind ExploratoryRun.serve = none)
    (hCalm3 : (beginExploration Grid.interface.actions declaredRate
      (explorerOf (Kernel.memoryAt (gridWorld worldCfg mode)
        (executedAgent (Agent.initial Grid.interface profile
          (AgentConstruction.standard seed selection planning order).config .discounted
          dimension planning)) start 3).control).rng).1 = none) :
    let agent := Agent.initial Grid.interface profile
      (AgentConstruction.standard seed selection planning order).config .discounted
      dimension planning
    let winner := Kernel.actionAt (gridWorld worldCfg mode) (executedAgent agent) start 0
    CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.fold BetaBand.grid 1712 [1, 0])
        (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 3)) ∧
      (∀ slot ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices,
        numerical32 stepWord ≤
          numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
            start 3)).learners.get winner).state.weights.get slot).value) ∧
      Kernel.actionAt (gridWorld worldCfg mode) (executedAgent agent) start 3 = winner := by
  dsimp only
  set cfg := (AgentConstruction.standard seed selection planning order).config
  set agent := Agent.initial Grid.interface profile cfg .discounted dimension planning
  set winner := Kernel.actionAt (gridWorld worldCfg mode) (executedAgent agent) start 0
  set rival := Kernel.actionAt (gridWorld worldCfg mode) (executedAgent agent) start 1
  have hColdClock : agent.clock.toNat = 0 := rfl
  have hBare1712 : bareSlots cfg = 1712 := standard_slots seed selection planning order
  have hFitsAll : ∀ t, (laidAt agent (gridWorld worldCfg mode) start t).features.indices.length ≤
      1712 := fun t => by
    have hF := unpopulated_frame bare mode .learnThenAct
      (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start t)
      (Kernel.stateAt (gridWorld worldCfg mode) (executedAgent agent) start t)
    rw [hBare1712] at hF
    exact hF
  have hSilentBefore1 : ∀ earlier, earlier < 1 →
      (Kernel.perceptAt (gridWorld worldCfg mode) (executedAgent agent) start earlier).reward =
        .zero := fun e he => by
    obtain rfl : e = 0 := by omega
    exact silent0
  have hEnv3 : CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.fold BetaBand.grid 1712 [1, 0])
      (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 3)) := by
    have hRun := unpopulated_grid_postReward_env bare mode seed selection planning order profile
      dimension primitive perStep start 1 [1, 0] cfg rfl (by omega) hSilentBefore1
      grid_1712_admissible_twoStep (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
        · simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [pays1]
          exact ⟨by decide, by rw [one_value]; norm_num⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [postSilent2]
          exact ⟨by decide, by rw [zero_value]; norm_num⟩)
    exact hRun.1
  obtain ⟨_, hQ1⟩ := loop_quiet primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    (gridWorld worldCfg mode) start 1 (by rw [hColdClock]; omega) hSilentBefore1
    (fun e _ => le_trans (hFitsAll e) (by omega))
  have hT1 := loop_quietTight primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    ctrlQuietTight_initial (gridWorld worldCfg mode) start 1 (by rw [hColdClock]; omega)
    hSilentBefore1 (fun e _ => le_trans (hFitsAll e) (by omega))
  have hEnv1 := ctrlInEnv_of_ctrlQuiet BetaBand.grid hQ1 hT1
  have hCtrl1 : controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
      start 1) =
      ((controlOf agent).step (laidAt agent (gridWorld worldCfg mode) start 0).features
        (laidAt agent (gridWorld worldCfg mode) start 0).row .zero).1 := by
    have hEq := agent_young_step primitive perStep agent (gridWorld worldCfg mode) start 0
      (by rw [hColdClock]; omega)
    rw [silent0] at hEq
    exact hEq
  have hRow0 : (laidAt agent (gridWorld worldCfg mode) start 0).row = winner :=
    laidAt_row agent (gridWorld worldCfg mode) start 0
  have hRow1 : (laidAt agent (gridWorld worldCfg mode) start 1).row = rival :=
    laidAt_row agent (gridWorld worldCfg mode) start 1
  have hStep0Ex := cold_step0_exact (interface := Grid.interface) (profile := profile)
    (config := cfg) (dimension := dimension) (planning := planning)
    (laidAt agent (gridWorld worldCfg mode) start 0).features
    (laidAt agent (gridWorld worldCfg mode) start 0).row
    (le_trans (hFitsAll 0) (by omega))
  have hCtrl2 : controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
      start 2) =
      ((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 1)).step
        (laidAt agent (gridWorld worldCfg mode) start 1).features
        (laidAt agent (gridWorld worldCfg mode) start 1).row .one).1 := by
    have hEq := agent_young_step primitive perStep agent (gridWorld worldCfg mode) start 1
      (by rw [hColdClock]; omega)
    rw [pays1] at hEq
    exact hEq
  have hStep1 := ctrlInEnv_step BetaBand.grid 1712 1 PostRewardEnv.ofQuiet
    (postReward_admissible_step0_grid 1712 (by omega))
    (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 1)) hEnv1
    (laidAt agent (gridWorld worldCfg mode) start 1).features (hFitsAll 1)
    (laidAt agent (gridWorld worldCfg mode) start 1).row .one (by decide)
    (by rw [one_value]; norm_num)
  have hEnv2 : CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.next BetaBand.grid 1712 1)
      (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 2)) :=
    hCtrl2 ▸ hStep1.1
  have hW2Eq : ∀ row idx,
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 2)).learners.get row).state.weights.get idx).value =
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 1)).learners.get row).state.transient.z.get idx).value := fun row idx =>
    first_reward_weights primitive perStep agent [] Quiet.initial ctrlQuiet_initial
      (gridWorld worldCfg mode) start 1 (by rw [hColdClock]; omega) hSilentBefore1 pays1
      (fun e _ => le_trans (hFitsAll e) (by omega)) row idx
  have hW2NN : ∀ row idx,
      0 ≤ numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 2)).learners.get row).state.weights.get idx).value := fun row idx => by
    rw [hW2Eq row idx]
    exact ((hQ1.rows row).slots idx).zLow
  have hW2WinOn0 : ∀ slot ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices,
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 2)).learners.get winner).state.weights.get slot).value = numerical32 stepWord := by
    intro slot hSlot
    rw [hW2Eq winner slot, hCtrl1, ← hRow0, hStep0Ex.2.1 slot hSlot]
  have hW2LeStep : ∀ row idx,
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 2)).learners.get row).state.weights.get idx).value ≤ numerical32 stepWord := by
    intro row idx
    rw [hW2Eq row idx, hCtrl1]
    by_cases hIn : row = (laidAt agent (gridWorld worldCfg mode) start 0).row ∧
        idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices
    · rw [hIn.1, hStep0Ex.2.1 idx hIn.2]
    · rw [(hStep0Ex.2.2 row idx hIn).1, zero_value]
      exact step_nonneg
  have hDorm1 : ∀ other, other ≠ winner → ∀ idx,
      idx ∉ ((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 1)).learners.get other).state.transient.eligible ∧
      (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 1)).learners.get other).state.weights.get idx).value.isZero = true := by
    intro other hNe idx
    rw [hCtrl1]
    have hNot : ¬(other = (laidAt agent (gridWorld worldCfg mode) start 0).row ∧
        idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices) := fun h =>
      hNe (h.1.trans hRow0)
    refine ⟨(hStep0Ex.2.2 other idx hNot).2, hStep0Ex.1 other idx⟩
  have hRivalStep1 := controllerStep_dormant_row BetaBand.grid 1712 1 PostRewardEnv.ofQuiet
    (postReward_admissible_step0_grid 1712 (by omega))
    (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 1)) hEnv1
    (laidAt agent (gridWorld worldCfg mode) start 1).features (hFitsAll 1)
    (laidAt agent (gridWorld worldCfg mode) start 1).row rival .one (hDorm1 rival hPaidOther)
  have hVD2Zero : (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
      start 2)).vDelta.isZero = true := by
    rw [hCtrl2]; exact hRivalStep1.2.1 hRow1
  have hVOld2Zero : (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
      start 2)).vOld.isZero = true := by
    rw [hCtrl2, (controllerStep_pointwise _ hQ1.restart _ _ _).1]
    exact ctrlQuiet_predict hQ1 _ _
  have hCtrl3 : controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
      start 3) =
      ((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 2)).step
        (laidAt agent (gridWorld worldCfg mode) start 2).features
        (laidAt agent (gridWorld worldCfg mode) start 2).row .zero).1 := by
    have hEq := agent_young_step primitive perStep agent (gridWorld worldCfg mode) start 2
      (by rw [hColdClock]; omega)
    rw [postSilent2] at hEq
    exact hEq
  have hEnv2WCap : (PostRewardEnv.ofQuiet.next BetaBand.grid 1712 1).wMax ≤ 6 / 10000 := by
    simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
      PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
    norm_num
  have hW3GeW2Win : ∀ idx,
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 2)).learners.get winner).state.weights.get idx).value ≤
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 3)).learners.get winner).state.weights.get idx).value := by
    intro idx
    have hZD2 : (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 2)).learners.get winner).state.transient.zDelta.get idx).value = .zero := by
      rw [hCtrl2]
      exact controllerStep_zDelta_zero_of_unlaid _ hQ1.restart _ _ .one winner idx
        (fun h => hPaidOther (hRow1.symm.trans h.1))
    rw [hCtrl3]
    exact postReward_silent_weight_nondecreasing _ hEnv2 hEnv2WCap hVOld2Zero hW2NN
      (laidAt agent (gridWorld worldCfg mode) start 2).features (hFitsAll 2)
      (laidAt agent (gridWorld worldCfg mode) start 2).row winner idx hZD2
  have hW3WinOn0 : ∀ slot ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices,
      numerical32 stepWord ≤
        numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
          start 3)).learners.get winner).state.weights.get slot).value := fun slot hSlot => by
    rw [← hW2WinOn0 slot hSlot]
    exact hW3GeW2Win slot
  have hW3WinNN : ∀ idx,
      0 ≤ numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 3)).learners.get winner).state.weights.get idx).value := fun idx =>
    le_trans (hW2NN winner idx) (hW3GeW2Win idx)
  set c2 := controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 2)
  set feat2 := (laidAt agent (gridWorld worldCfg mode) start 2).features
  set act2 := (laidAt agent (gridWorld worldCfg mode) start 2).row
  set v2 := (c2.predictAll feat2).get act2
  set delta2 := (Binary32.zero.add (ctrlCfg.rule.gamma.mul v2)).sub c2.vOld
  have hStepBds : 5 / 100000 ≤ numerical32 stepWord ∧
      numerical32 stepWord ≤ 50001 / 1000000000 := by
    rw [step_value]; constructor <;> norm_num
  have hV2Bounds : Small v2 ∧ 0 ≤ numerical32 v2 ∧ numerical32 v2 ≤ 857 / 10000 := by
    change Small ((c2.predictAll feat2).get act2) ∧
      0 ≤ numerical32 ((c2.predictAll feat2).get act2) ∧
      numerical32 ((c2.predictAll feat2).get act2) ≤ 857 / 10000
    rw [Controller.predictAll_def, get_map_vec]
    have hL2 : (feat2.indices.length : ℚ) ≤ 1712 := by exact_mod_cast hFitsAll 2
    have hL2NN : (0 : ℚ) ≤ (feat2.indices.length : ℚ) := Nat.cast_nonneg _
    have hP := linearPrediction_ge_of_nonneg (c2.learners.get act2).state feat2
      (numerical32 stepWord) step_nonneg (fun i _ => hW2NN act2 i)
      (fun i _ => hW2LeStep act2 i)
      (by unfold ulpHalf; norm_num; nlinarith only [hL2, hL2NN, hStepBds.2])
    have hU := linearPrediction_upper_of_bound (c2.learners.get act2).state feat2
      (numerical32 stepWord) (numerical32 stepWord) step_nonneg
      (fun i _ => by rw [abs_of_nonneg (hW2NN act2 i)]; exact hW2LeStep act2 i)
      (fun i _ => hW2LeStep act2 i) 0 (by omega)
      (by unfold ulpHalf; norm_num; nlinarith only [hL2, hL2NN, hStepBds.2])
    have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
    refine ⟨hP.1, hP.2.1, ?_⟩
    nlinarith only [hU, hL2, hL2NN, hStepBds.2, hU0]
  have hGammaSm : Small ctrlCfg.rule.gamma := ⟨ctrlCfg_gamma_bounds.1, by
    rw [abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1])]
    linarith [ctrlCfg_gamma_bounds.2.2]⟩
  have hGV2 := binary32_mul_strict_error ctrlCfg.rule.gamma v2 ctrlCfg_gamma_bounds.1 hV2Bounds.1.1
    0 (by omega) (by
      rw [abs_mul, abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1]),
        abs_of_nonneg hV2Bounds.2.1]
      nlinarith only [ctrlCfg_gamma_bounds.2.2, hV2Bounds.2.1, hV2Bounds.2.2])
  have hGV2NN : 0 ≤ numerical32 (ctrlCfg.rule.gamma.mul v2) :=
    mul_nonneg' hGammaSm hV2Bounds.1 (by linarith [ctrlCfg_gamma_bounds.2.1]) hV2Bounds.2.1
  have hGV2Hi : numerical32 (ctrlCfg.rule.gamma.mul v2) ≤ 86 / 1000 := by
    have hHi := (abs_le.mp hGV2.2).2
    have hErr : (2 : ℚ) ^ (max ((0 : Int) - 24) (-149)) / 2 ≤ 3 / 100000000 := by norm_num
    have hG1 : 0 ≤ numerical32 ctrlCfg.rule.gamma := by linarith only [ctrlCfg_gamma_bounds.2.1]
    have hG2 := ctrlCfg_gamma_bounds.2.2
    nlinarith only [hHi, hErr, hG1, hG2, hV2Bounds.2.1, hV2Bounds.2.2]
  have hGV2Sm : Small (ctrlCfg.rule.gamma.mul v2) :=
    ⟨hGV2.1, by rw [abs_of_nonneg hGV2NN]; linarith only [hGV2Hi]⟩
  have hAdd2 := zero_add_small_eq _ hGV2Sm
  have hDelta2 := sub_zero_small_eq _ _ hAdd2.1 (zero_finite hVOld2Zero) (zero_reads hVOld2Zero)
  have hDelta2NN : 0 ≤ numerical32 delta2 := by
    change 0 ≤ numerical32 ((Binary32.zero.add (ctrlCfg.rule.gamma.mul v2)).sub c2.vOld)
    rw [hDelta2.2, hAdd2.2]; exact hGV2NN
  have hDelta2Hi : numerical32 delta2 ≤ 86 / 1000 := by
    change numerical32 ((Binary32.zero.add (ctrlCfg.rule.gamma.mul v2)).sub c2.vOld) ≤ 86 / 1000
    rw [hDelta2.2, hAdd2.2]; exact hGV2Hi
  have hW3RivalHi : ∀ idx,
      numerical32 (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 3)).learners.get rival).state.weights.get idx).value ≤ 5 / 1000000 := by
    intro idx
    have hW2R0 : numerical32 ((c2.learners.get rival).state.weights.get idx).value = 0 :=
      zero_reads (hCtrl2 ▸ hRivalStep1.1 idx)
    have hZ2RHi : numerical32 ((c2.learners.get rival).state.transient.z.get idx).value ≤
        BetaBand.grid.alphaHi := hCtrl2 ▸ hRivalStep1.2.2.1 idx
    have hS2R := hEnv2.slots rival idx
    have hZ2RLo : 0 ≤ numerical32 ((c2.learners.get rival).state.transient.z.get idx).value :=
      hS2R.zLo
    have hVD0 : numerical32 c2.vDelta = 0 := zero_reads hVD2Zero
    have hP1 : |numerical32 delta2 *
        numerical32 ((c2.learners.get rival).state.transient.z.get idx).value| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hDelta2NN hZ2RLo)]
      have hA : BetaBand.grid.alphaHi = 565 / 10000000 := rfl
      nlinarith only [hDelta2NN, hDelta2Hi, hZ2RLo, hZ2RHi, hA]
    have hP2 : |numerical32 ((c2.learners.get rival).state.transient.zDelta.get idx).value *
        numerical32 c2.vDelta| < 1 := by
      rw [hVD0, mul_zero, abs_zero]; norm_num
    have hEx : |exactWeightDelta (numerical32 delta2)
          (numerical32 ((c2.learners.get rival).state.transient.z.get idx).value)
          (numerical32 ((c2.learners.get rival).state.transient.zDelta.get idx).value)
          (numerical32 c2.vDelta)| + 4 * ulpHalf 0 < 1 / 2 := by
      unfold exactWeightDelta
      rw [hVD0, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hDelta2NN hZ2RLo)]
      have hA : BetaBand.grid.alphaHi = 565 / 10000000 := rfl
      have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
      nlinarith only [hDelta2NN, hDelta2Hi, hZ2RLo, hZ2RHi, hA, hU0]
    have hApp := controllerStep_weight_approx_0 c2 hEnv2.restart feat2 act2 rival .zero idx
      hDelta2.1.1 hEnv2.vDeltaFin (by rw [hW2R0, abs_zero]; norm_num) hS2R.zFin
      hS2R.zDeltaFin hP1 hP2 hEx
    have hHi := (abs_le.mp hApp).2
    rw [hCtrl3]
    unfold exactWeightDelta at hHi
    rw [hW2R0, hVD0, mul_zero, sub_zero, zero_add] at hHi
    have hA : BetaBand.grid.alphaHi = 565 / 10000000 := rfl
    have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
    nlinarith only [hHi, hDelta2NN, hDelta2Hi, hZ2RLo, hZ2RHi, hA, hU0]
  have hW3OtherZero : ∀ other, other ≠ winner → other ≠ rival → ∀ idx,
      (((controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent)
        start 3)).learners.get other).state.weights.get idx).value.isZero = true := by
    intro other hNeW hNeR idx
    have hStep1O := controllerStep_dormant_row BetaBand.grid 1712 1 PostRewardEnv.ofQuiet
      (postReward_admissible_step0_grid 1712 (by omega))
      (controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 1)) hEnv1
      (laidAt agent (gridWorld worldCfg mode) start 1).features (hFitsAll 1)
      (laidAt agent (gridWorld worldCfg mode) start 1).row other .one (hDorm1 other hNeW)
    have hDorm2O : ∀ i, i ∉ (c2.learners.get other).state.transient.eligible ∧
        ((c2.learners.get other).state.weights.get i).value.isZero = true := fun i => by
      refine ⟨?_, hCtrl2 ▸ hStep1O.1 i⟩
      have hNeRow : (laidAt agent (gridWorld worldCfg mode) start 1).row ≠ other := fun h =>
        hNeR (h.symm.trans hRow1)
      exact hCtrl2 ▸ (hStep1O.2.2.2 hNeRow i).1
    have hAdm1 := grid_1712_admissible_twoStep.2.1
    have hStep2O := controllerStep_dormant_row BetaBand.grid 1712 0
      (PostRewardEnv.ofQuiet.next BetaBand.grid 1712 1) hAdm1 c2 hEnv2 feat2 (hFitsAll 2)
      act2 other .zero hDorm2O
    rw [hCtrl3]
    exact hStep2O.1 idx
  have hEnv3WCap : (PostRewardEnv.ofQuiet.fold BetaBand.grid 1712 [1, 0]).wMax ≤ 12 / 10000 := by
    simp only [PostRewardEnv.fold, PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
      PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
    norm_num
  refine ⟨hEnv3, hW3WinOn0, ?_⟩
  set c3 := controlOf (Kernel.memoryAt (gridWorld worldCfg mode) (executedAgent agent) start 3)
  set feat3 := (laidAt agent (gridWorld worldCfg mode) start 3).features
  have hL3 : (feat3.indices.length : ℚ) ≤ 1712 := by exact_mod_cast hFitsAll 3
  have hFit2 : (feat3.indices.length : ℚ) * ((12 / 10000 : ℚ) + ulpHalf 2) <
      (2 : ℚ) ^ (2 : Int) := by
    unfold ulpHalf; norm_num; linarith only [hL3]
  have hPredWinCap : |numerical32 ((c3.predictAll feat3).get winner)| ≤ 21 / 10 := by
    rw [Controller.predictAll_def, get_map_vec]
    have hA := linearPrediction_approx (c3.learners.get winner).state feat3 (12 / 10000)
      (by norm_num) (fun i _ => le_trans (hEnv3.slots winner i).wBd hEnv3WCap) 2 (by omega) hFit2
    have hU2 : ulpHalf 2 ≤ 12 / 100000000 := by unfold ulpHalf; norm_num
    have hLNN : (0 : ℚ) ≤ (feat3.indices.length : ℚ) := Nat.cast_nonneg _
    nlinarith only [hA.2.2, hL3, hLNN, hU2]
  have hPredWinLo :
      ((feat3.indices.countP fun idx =>
          decide (idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices) : ℕ) :
        ℚ) * numerical32 stepWord - (feat3.indices.length : ℚ) * ulpHalf 2 ≤
      numerical32 ((c3.predictAll feat3).get winner) := by
    rw [Controller.predictAll_def, get_map_vec]
    have hLo := linearPrediction_lower_of_counts (c3.learners.get winner).state feat3
      (fun idx => decide (idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices))
      (numerical32 stepWord) 0 (12 / 10000) (by norm_num)
      (fun i _ => le_trans (hEnv3.slots winner i).wBd hEnv3WCap)
      (fun i _ hp => hW3WinOn0 i (of_decide_eq_true hp))
      (fun i _ => hW3WinNN i) 2 (by omega) hFit2
    simpa only [mul_zero, add_zero] using hLo
  have hPredOtherHi : ∀ other, other ≠ winner →
      numerical32 ((c3.predictAll feat3).get other) ≤
        (feat3.indices.length : ℚ) * (5 / 1000000 + ulpHalf 2) := by
    intro other hNeW
    by_cases hEqR : other = rival
    · subst hEqR
      rw [Controller.predictAll_def, get_map_vec]
      exact linearPrediction_upper_of_bound (c3.learners.get rival).state feat3
        (5 / 1000000) (12 / 10000) (by norm_num)
        (fun i _ => le_trans (hEnv3.slots rival i).wBd hEnv3WCap)
        (fun i _ => hW3RivalHi i) 2 (by omega) hFit2
    · rw [Controller.predictAll_def, get_map_vec]
      have hZ := linearPrediction_isZero_of_weights_zero (c3.learners.get other).state feat3
        (fun i _ => hW3OtherZero other hNeW hEqR i)
      rw [zero_reads hZ]
      have hU2 := ulpHalf_nonneg 2
      have hNN : (0 : ℚ) ≤ (feat3.indices.length : ℚ) := Nat.cast_nonneg _
      nlinarith only [hU2, hNN]
  apply agent_action_of_margin primitive declared agent (gridWorld worldCfg mode) start 3 winner 2
    (by omega) hUnserved3 hCalm3
  · have hS := abs_le.mp hPredWinCap
    have hTieLo : 0 ≤ numerical32 tieWindow := by
      change 0 ≤ (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int); norm_num
    have hTieHi := tieWindow_le
    rw [abs_lt]
    norm_num
    constructor <;> linarith only [hS.1, hS.2, hTieLo, hTieHi]
  · intro other hNeW
    have hO := hPredOtherHi other hNeW
    have hTie := tieWindow_le
    have hU2 : ulpHalf 2 ≤ 12 / 100000000 := by unfold ulpHalf; norm_num
    have hU2NN := ulpHalf_nonneg 2
    have hOvQ : (feat3.indices.length : ℚ) + 2 ≤
        9 * ((feat3.indices.countP fun idx =>
          decide (idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices) : ℕ) :
        ℚ) := by
      have hNat : feat3.indices.length + 2 ≤
          9 * (feat3.indices.countP fun idx =>
            decide (idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices)) := by
        omega
      exact_mod_cast hNat
    have hLNN : (0 : ℚ) ≤ (feat3.indices.length : ℚ) := Nat.cast_nonneg _
    have hCntNN : (0 : ℚ) ≤ ((feat3.indices.countP fun idx =>
        decide (idx ∈ (laidAt agent (gridWorld worldCfg mode) start 0).features.indices) : ℕ) :
      ℚ) := Nat.cast_nonneg _
    nlinarith only [hPredWinLo, hO, hTie, hStepBds.1, hU2, hU2NN, hOvQ, hLNN, hCntNN]

private def gridWitnessSeed : UInt64 := 64

private def gridWitnessExplorer : Explorer Grid.interface.actions :=
  Explorer.cold Grid.interface.actions gridWitnessSeed

private def gridWitnessAfterByWord (explorer : Explorer Grid.interface.actions) :
    ℕ → Explorer Grid.interface.actions
  | 0 => explorer
  | time + 1 => (gridWitnessAfterByWord explorer time).byWord.2

private theorem gridWitness_after_eq_byWord (explorer : Explorer Grid.interface.actions)
    (time : ℕ) : explorer.after time = gridWitnessAfterByWord explorer time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [Explorer.after, gridWitnessAfterByWord, ih, Explorer.step_eq]

private theorem gridWitness_explorer_facts :
    gridWitnessExplorer.actionAt 0 = code .south ∧
      gridWitnessExplorer.actionAt 1 = code .north ∧
      (gridWitnessExplorer.after 2).run.bind ExploratoryRun.serve = none ∧
      (beginExploration Grid.interface.actions declaredRate
        (gridWitnessExplorer.after 2).rng).1 = none ∧
      (beginExploration Grid.interface.actions declaredRate
        (beginExploration Grid.interface.actions declaredRate
          (gridWitnessExplorer.after 2).rng).2.next.2).1 = none := by
  have hA0 : gridWitnessExplorer.actionAt 0 = gridWitnessExplorer.byWord.1 := by
    simp only [Explorer.actionAt, Explorer.after, Explorer.step_eq]
  have hA1 : gridWitnessExplorer.actionAt 1 =
      (gridWitnessAfterByWord gridWitnessExplorer 1).byWord.1 := by
    simp only [Explorer.actionAt, gridWitness_after_eq_byWord, Explorer.step_eq]
  rw [hA0, hA1, gridWitness_after_eq_byWord]
  decide +kernel

def gridWitnessTarget : Host.Position := ⟨⟨32, by decide⟩, ⟨36, by decide⟩⟩

private theorem witness_fastWalkable_7_8 : fastWalkable ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by
  decide +kernel

private theorem witness_fastWalkable_7_7 : fastWalkable ⟨7, by decide⟩ ⟨7, by decide⟩ = true := by
  decide +kernel

private theorem vector_ofFnM_ok {ε α : Type} :
    ∀ {n : Nat} (f : Fin n → Except ε α),
      (∀ i, ∃ v, f i = .ok v) →
      ∃ vs : Vector α n, Vector.ofFnM f = .ok vs ∧ ∀ i, f i = .ok (vs.get i)
  | 0, _, _ => ⟨#v[], by rw [Vector.ofFnM_zero]; rfl, fun i => Fin.elim0 i⟩
  | n + 1, f, hOk => by
    obtain ⟨head, hHead, hGetHead⟩ := vector_ofFnM_ok (fun i : Fin n => f i.castSucc)
      (fun i => hOk i.castSucc)
    obtain ⟨last, hLast⟩ := hOk (Fin.last n)
    refine ⟨head.push last, ?_, fun i => ?_⟩
    · rw [Vector.ofFnM_succ, hHead, hLast]
      rfl
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hLast]
        change Except.ok last = Except.ok (head.push last)[n]
        rw [Vector.getElem_push_eq]
      · rw [hGetHead j]
        change Except.ok head[j.val] = Except.ok (head.push last)[j.val]
        rw [Vector.getElem_push_lt j.isLt]

private theorem witness_step_dir (live : Live witnessConfig) (action : Host.Action)
    (dir : Host.Direction) (hDir : action.direction = some dir)
    (hEnergy : 4 ≤ live.world.body.energy.val)
    (hUnharv : live.world.harvested.isEmpty = true)
    (cx cy : Int) (hPos : tile live.world.body.position.position = (cx, cy))
    (hInWin : 25 ≤ cx ∧ cx ≤ 39 ∧ 25 ≤ cy ∧ cy ≤ 39)
    (fx fy : Fin 15) (hFx : cx + dir.delta.1 = 25 + fx.val) (hFy : cy + dir.delta.2 = 25 + fy.val)
    (hWalk : fastWalkable fx fy = true) :
    ∃ next : Live witnessConfig,
      advance live (code action) = some next ∧
        tile next.world.body.position.position = (cx + dir.delta.1, cy + dir.delta.2) ∧
        live.world.body.energy.val - 4 ≤ next.world.body.energy.val ∧
        next.world.goal = live.world.goal ∧
        next.world.time = live.world.time + 1 ∧
        next.world.harvested.isEmpty = true ∧
        next.carried.events.done = next.world.goalSatisfied ∧
        next.carried.reward = next.carried.events.reward := by
  have hPhysPos : tile (physical live.world).body.position.position = (cx, cy) := hPos
  have hPX : (tile (physical live.world).body.position.position).1 = cx :=
    congrArg Prod.fst hPhysPos
  have hPY : (tile (physical live.world).body.position.position).2 = cy :=
    congrArg Prod.snd hPhysPos
  have hPhys := witness_physicalStep_fast (physical live.world) action hEnergy
    (by rw [hPX, hPY]; exact hInWin)
    (by
      rw [hDir]
      refine ⟨by rw [hPX]; omega, by rw [hPY]; omega, ?_⟩
      have hEqX : (⟨((tile (physical live.world).body.position.position).1 +
          dir.delta.1 - 25).toNat, by rw [hPX]; omega⟩ : Fin 15) = fx := by
        apply Fin.ext; dsimp only; rw [hPX]; omega
      have hEqY : (⟨((tile (physical live.world).body.position.position).2 +
          dir.delta.2 - 25).toNat, by rw [hPY]; omega⟩ : Fin 15) = fy := by
        apply Fin.ext; dsimp only; rw [hPY]; omega
      rw [hEqX, hEqY]
      exact hWalk)
  obtain ⟨nextPhys, hP, hPosNext, hEn⟩ := hPhys
  have hAdvP := advance_physical live (code action)
  rw [hP] at hAdvP
  cases hAdv : advance live (code action) with
  | none => rw [hAdv] at hAdvP; cases hAdvP
  | some next =>
    rw [hAdv] at hAdvP
    have hEqP : physical next.world = nextPhys := Option.some.inj hAdvP
    obtain ⟨events, hStep, hCar⟩ := advance_some live next (code action) hAdv
    have hFrom : Host.Action.fromIndex (code action).val = action :=
      Host.Action.index_roundtrip action
    rw [hFrom] at hStep
    have hGoal := (Host.World.step_goal _ _ _ _ hStep).1
    have hTime := Host.World.step_clock _ _ _ _ hStep
    have hComp := Host.World.step_completion _ _ _ _ hStep
    have hHarv : next.world.harvested = live.world.harvested := by
      unfold Host.World.step at hStep
      cases hPay : Host.payAndAct live.world action with
      | error e => simp [hPay, bind, Except.bind] at hStep
      | ok active =>
        simp only [hPay, bind, Except.bind] at hStep
        cases hPass : Host.passiveChange
            { live.world.applyActive active with time := (live.world.applyActive active).time + 1 }
            with
        | error e => simp [hPass] at hStep
        | ok passive =>
          simp only [hPass, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hStep
          rw [← hStep.1]
          change active.harvested = live.world.harvested
          unfold Host.payAndAct at hPay
          cases hSp : live.world.body.energy.spend
              (action.energyCost (decide (live.world.dayPhase.val ≥ 4))) with
          | none =>
            simp only [hSp, Except.ok.injEq] at hPay
            rw [← hPay]; rfl
          | some en =>
            simp only [hSp] at hPay
            unfold Host.performAction at hPay
            rw [hDir] at hPay
            dsimp only at hPay
            cases hTr : live.world.body.position.position.translate dir.delta.1 dir.delta.2 with
            | none => simp [hTr] at hPay
            | some cand =>
              simp only [hTr] at hPay
              cases hBox : Host.BoxPosition.checked witnessConfig cand.x.val cand.y.val with
              | none =>
                simp only [hBox, pure, Except.pure, Except.ok.injEq] at hPay
                rw [← hPay]; rfl
              | some bpos =>
                simp only [hBox] at hPay
                cases hEnt : ({ live.world with body := { live.world.body with energy := en } } :
                    Host.World witnessConfig).enterable cand with
                | error e => simp [hEnt, bind, Except.bind] at hPay
                | ok b =>
                  simp only [hEnt, bind, Except.bind] at hPay
                  cases b with
                  | false =>
                    simp only [Bool.not_false, ↓reduceIte, pure, Except.pure,
                      Except.ok.injEq] at hPay
                    rw [← hPay]; rfl
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                      Except.ok.injEq] at hPay
                    rw [← hPay]; rfl
    refine ⟨next, rfl, ?_, ?_, hGoal, hTime, by rw [hHarv]; exact hUnharv, ?_, ?_⟩
    · rw [← hEqP] at hPosNext
      change tile next.world.body.position.position = _ at hPosNext
      rw [hDir] at hPosNext
      dsimp only at hPosNext
      rw [hPX, hPY] at hPosNext
      exact hPosNext
    · rw [← hEqP] at hEn; exact hEn
    · rw [hCar]; exact hComp
    · rw [hCar]; rfl

private def witnessGrassBand (x y : Fin 15) : Bool :=
  !decide ((AcornVerif.CurrentConcealedTarget.fastFbm x y).Less ⟨Acorn.Constants.band0335Bits⟩) &&
    decide ((AcornVerif.CurrentConcealedTarget.fastFbm x y).Less ⟨Acorn.Constants.band060Bits⟩)

private def witnessGrassPairs : List (Fin Host.patchSide × Fin Host.patchSide) :=
  (List.finRange 5).flatMap fun r => (List.finRange 6).map fun c =>
    (⟨r.val, by have := r.isLt; change r.val < 11; omega⟩,
      ⟨c.val + 3, by have := c.isLt; change c.val + 3 < 11; omega⟩)

private def witnessGrassWords : List SensorWord :=
  witnessGrassPairs.map fun p =>
    ⟨0x10, (positionWord p.1 p.2 <<< 8) ||| Host.TileKind.grass.code.toUInt64⟩

private def witnessDim : Dimension :=
  (AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ .none .learnThenAct).dimension

private def witnessGrassHashes : List (FeatIdx witnessDim) :=
  ((List.range 8).flatMap fun t => witnessGrassWords.map fun w =>
    FeatIdx.fromHash witnessDim
      (Rng.hash3 (gridWitnessSeed ^^^ t.toUInt64) w.channel w.value)).eraseDups

private theorem witnessGrassHashes_mem (slot : FeatIdx witnessDim)
    (hSlot : slot ∈ witnessGrassHashes) :
    slot ∈ (List.range 8).flatMap fun t => witnessGrassWords.map fun w =>
      FeatIdx.fromHash witnessDim
        (Rng.hash3 (gridWitnessSeed ^^^ t.toUInt64) w.channel w.value) :=
  List.mem_eraseDups.mp hSlot

private theorem witness_grass_block_ok :
    (witnessGrassPairs.all fun p =>
      witnessGrassBand
        ⟨p.2.val + 2, by have := p.2.isLt; change p.2.val < 11 at this; omega⟩
        ⟨p.1.val + 2, by have := p.1.isLt; change p.1.val < 11 at this; omega⟩ &&
      witnessGrassBand
        ⟨p.2.val + 2, by have := p.2.isLt; change p.2.val < 11 at this; omega⟩
        ⟨p.1.val + 3, by have := p.1.isLt; change p.1.val < 11 at this; omega⟩) = true ∧
      witnessGrassHashes.Nodup ∧
      191 ≤ witnessGrassHashes.length := by
  decide +kernel

private theorem witness_terrain_grass (x y : Fin 15) (hG : witnessGrassBand x y = true) :
    Host.terrain ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
        AcornVerif.CurrentConcealedTarget.windowCoord y⟩
      witnessConfig.raw.seed witnessConfig.raw.baseScale = .ok .grass := by
  unfold witnessGrassBand at hG
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hG
  obtain ⟨hNotSand, hLtGrass⟩ := hG
  have hElev := AcornVerif.CurrentConcealedTarget.fbm_eq_fastFbm x y
  have hAdmits : AcornVerif.CurrentTerrain.LatticeAdmits
      ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
        AcornVerif.CurrentConcealedTarget.windowCoord y⟩ ⟨0x41000000⟩ := by
    rw [← AcornVerif.CurrentTerrain.fbm_isOk _ AcornVerif.CurrentConcealedTarget.witnessElevSeed,
      hElev]
    rfl
  have hMoistOk : (Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
      AcornVerif.CurrentConcealedTarget.windowCoord y⟩
      (1 ^^^ 0xe1e0e1e000000002) ⟨0x41000000⟩).isOk = true :=
    (AcornVerif.CurrentTerrain.fbm_isOk _ _ _).mpr hAdmits
  cases hMoist : Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
      AcornVerif.CurrentConcealedTarget.windowCoord y⟩
      (1 ^^^ 0xe1e0e1e000000002) ⟨0x41000000⟩ with
  | error e => rw [hMoist] at hMoistOk; simp [Except.isOk, Except.toBool] at hMoistOk
  | ok moist =>
    have hNotWater : ¬(AcornVerif.CurrentConcealedTarget.fastFbm x y).Less
        ⟨Acorn.Constants.band030Bits⟩ := by
      intro hW
      have h030 : (⟨Acorn.Constants.band030Bits⟩ : Binary32).Less
          ⟨Acorn.Constants.band0335Bits⟩ := by decide
      exact hNotSand ⟨hW.1, h030.2.1, lt_trans hW.2.2 h030.2.2⟩
    unfold Host.terrain
    change (do
      let elevation ← Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
        AcornVerif.CurrentConcealedTarget.windowCoord y⟩
        AcornVerif.CurrentConcealedTarget.witnessElevSeed ⟨0x41000000⟩
      let moisture ← Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
        AcornVerif.CurrentConcealedTarget.windowCoord y⟩
        (1 ^^^ 0xe1e0e1e000000002) ⟨0x41000000⟩
      return Host.classifyTerrain ⟨AcornVerif.CurrentConcealedTarget.windowCoord x,
        AcornVerif.CurrentConcealedTarget.windowCoord y⟩ 1 elevation moisture) = .ok .grass
    rw [hElev, hMoist]
    simp only [bind, Except.bind, pure, Except.pure, Host.classifyTerrain,
      hNotWater, hNotSand, hLtGrass, ↓reduceIte]

private theorem witness_observe_grass_words (w : Host.World witnessConfig)
    (mode : TaskFeatureMode) (hUnharv : w.harvested.isEmpty = true)
    (dy : Nat) (hDy : dy ≤ 1)
    (hPos : tile w.body.position.position = (32, 32 + (dy : Int))) :
    ∀ word ∈ witnessGrassWords,
      word ∈ sensorWords (sensed w) mode := by
  have hTileOk : ∀ (row col : Fin Host.patchSide),
      ∃ t, w.observeTile ∅ row col = .ok t ∧
        (witnessGrassBand
          ⟨col.val + 2, by have := col.isLt; change col.val < 11 at this; omega⟩
          ⟨row.val + 2 + dy, by have := row.isLt; change row.val < 11 at this; omega⟩ = true →
          t = ⟨Host.TileKind.grass.code, 0, 0⟩) := by
    intro row col
    let fx : Fin 15 := ⟨col.val + 2, by have := col.isLt; change col.val < 11 at this; omega⟩
    let fy : Fin 15 := ⟨row.val + 2 + dy, by have := row.isLt; change row.val < 11 at this; omega⟩
    have hTrans : w.body.position.position.translate
        ((col.val : Int) - (Host.patchSide / 2 : Nat))
        ((row.val : Int) - (Host.patchSide / 2 : Nat)) =
        some ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
          AcornVerif.CurrentConcealedTarget.windowCoord fy⟩ := by
      have hX : w.body.position.position.x.val = 32 := congrArg Prod.fst hPos
      have hY : w.body.position.position.y.val = 32 + (dy : Int) := congrArg Prod.snd hPos
      unfold Host.Position.translate Host.Coordinate.checked
      have hDiv5 : (Host.patchSide / 2 : Nat) = 5 := rfl
      have hRx : -(2 ^ 63 : Int) ≤ w.body.position.position.x.val +
          ((col.val : Int) - (Host.patchSide / 2 : Nat)) ∧
          w.body.position.position.x.val +
          ((col.val : Int) - (Host.patchSide / 2 : Nat)) < 2 ^ 63 := by
        have hC : col.val < 11 := col.isLt
        rw [hX, hDiv5]; omega
      have hRy : -(2 ^ 63 : Int) ≤ w.body.position.position.y.val +
          ((row.val : Int) - (Host.patchSide / 2 : Nat)) ∧
          w.body.position.position.y.val +
          ((row.val : Int) - (Host.patchSide / 2 : Nat)) < 2 ^ 63 := by
        have hR : row.val < 11 := row.isLt
        rw [hY, hDiv5]; omega
      simp only [hRx, hRy, and_self, ↓reduceDIte]
      apply congrArg some
      apply congrArg₂ Host.Position.mk <;> apply Subtype.ext
      · change w.body.position.position.x.val + ((col.val : Int) - 5) = 25 + (col.val + 2 : Nat)
        omega
      · change w.body.position.position.y.val + ((row.val : Int) - 5) =
          25 + (row.val + 2 + dy : Nat)
        omega
    have hElev := AcornVerif.CurrentConcealedTarget.fbm_eq_fastFbm fx fy
    have hAdmits : AcornVerif.CurrentTerrain.LatticeAdmits
        ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
          AcornVerif.CurrentConcealedTarget.windowCoord fy⟩ ⟨0x41000000⟩ := by
      rw [← AcornVerif.CurrentTerrain.fbm_isOk _ AcornVerif.CurrentConcealedTarget.witnessElevSeed,
        hElev]
      rfl
    have hMoistOk : (Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
        AcornVerif.CurrentConcealedTarget.windowCoord fy⟩
        (1 ^^^ 0xe1e0e1e000000002) ⟨0x41000000⟩).isOk = true :=
      (AcornVerif.CurrentTerrain.fbm_isOk _ _ _).mpr hAdmits
    cases hTer : Host.terrain ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
        AcornVerif.CurrentConcealedTarget.windowCoord fy⟩
        witnessConfig.raw.seed witnessConfig.raw.baseScale with
    | error e =>
      exfalso
      unfold Host.terrain at hTer
      change (do
        let elevation ← Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
          AcornVerif.CurrentConcealedTarget.windowCoord fy⟩
          AcornVerif.CurrentConcealedTarget.witnessElevSeed ⟨0x41000000⟩
        let moisture ← Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
          AcornVerif.CurrentConcealedTarget.windowCoord fy⟩
          (1 ^^^ 0xe1e0e1e000000002) ⟨0x41000000⟩
        return Host.classifyTerrain _ 1 elevation moisture) = .error e at hTer
      rw [hElev] at hTer
      cases hM : Host.fbm ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
          AcornVerif.CurrentConcealedTarget.windowCoord fy⟩
          (1 ^^^ 0xe1e0e1e000000002) ⟨0x41000000⟩ with
      | error e' => rw [hM] at hMoistOk; simp [Except.isOk, Except.toBool] at hMoistOk
      | ok m => rw [hM] at hTer; simp [bind, Except.bind, pure, Except.pure] at hTer
    | ok kind =>
      have hTk : w.tileKind ⟨AcornVerif.CurrentConcealedTarget.windowCoord fx,
          AcornVerif.CurrentConcealedTarget.windowCoord fy⟩ = .ok kind := by
        rw [AcornVerif.CurrentFrameSlots.tileKind_unharvested w hUnharv, hTer]
      refine ⟨⟨kind.code, 0, 0⟩, ?_, ?_⟩
      · unfold Host.World.observeTile
        dsimp only
        rw [hTrans]
        dsimp only
        rw [hTk]
        simp [bind, Except.bind, pure, Except.pure]
      · intro hG
        have hGr := witness_terrain_grass fx fy hG
        rw [hTer] at hGr
        cases Except.ok.inj hGr
        rfl
  have hRows : ∀ row : Fin Host.patchSide,
      ∃ rvec : Vector Host.TileObservation Host.patchSide,
        Vector.ofFnM (w.observeTile ∅ row) = .ok rvec ∧
        ∀ col, w.observeTile ∅ row col = .ok (rvec.get col) := fun row =>
    vector_ofFnM_ok (w.observeTile ∅ row)
      (fun col => ⟨(hTileOk row col).choose, (hTileOk row col).choose_spec.1⟩)
  obtain ⟨tiles, hTiles, hGetRow⟩ := vector_ofFnM_ok
    (fun row => Vector.ofFnM (w.observeTile ∅ row))
    (fun row => ⟨(hRows row).choose, (hRows row).choose_spec.1⟩)
  have hObs : w.observe = .ok ⟨tiles, (min (w.body.energy.val / 100) 10).toUInt8,
      w.dayPhase.val.toUInt8, w.taskObservation, w.body.inventory⟩ := by
    unfold Host.World.observe
    rw [occupancy_empty AcornVerif.CurrentConcealedTargetRung.witness_unpopulated w]
    dsimp only
    rw [hTiles]
    rfl
  rw [sensed_ok w _ hObs]
  intro word hW
  obtain ⟨p, hP, rfl⟩ := List.mem_map.mp hW
  have hBand : witnessGrassBand
      ⟨p.2.val + 2, by have := p.2.isLt; change p.2.val < 11 at this; omega⟩
      ⟨p.1.val + 2 + dy, by have := p.1.isLt; change p.1.val < 11 at this; omega⟩ = true := by
    have hAll := List.all_eq_true.mp witness_grass_block_ok.1 p hP
    simp only [Bool.and_eq_true] at hAll
    obtain rfl | rfl : dy = 0 ∨ dy = 1 := by omega
    · exact hAll.1
    · exact hAll.2
  have hRowEq : Vector.ofFnM (w.observeTile ∅ p.1) = .ok (tiles.get p.1) := hGetRow p.1
  have hRowSpec := (hRows p.1).choose_spec
  rw [hRowSpec.1] at hRowEq
  have hVecEq : (hRows p.1).choose = tiles.get p.1 := Except.ok.inj hRowEq
  have hCellOk := hRowSpec.2 p.2
  rw [hVecEq] at hCellOk
  have hT := (hTileOk p.1 p.2).choose_spec
  rw [hT.1] at hCellOk
  have hCell : (tiles.get p.1).get p.2 = ⟨Host.TileKind.grass.code, 0, 0⟩ :=
    (Except.ok.inj hCellOk).symm.trans (hT.2 hBand)
  unfold sensorWords
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  refine List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1,
    List.mem_flatMap.mpr ⟨p.2, List.mem_finRange p.2, ?_⟩⟩
  change _ ∈ tileWords p.1 p.2 ((tiles.get p.1).get p.2)
  rw [hCell]
  simp [tileWords]

private theorem cold_postReward1_step2_choice {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (declared : profile.rate = .declared)
    (world : Kernel.World interface) (start : world.State)
    (young : 2 ≤ config.tester.maturity)
    (silent0 : (Kernel.perceptAt world
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      start 0).reward = .zero)
    (pays1 : (Kernel.perceptAt world
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      start 1).reward = .one)
    (hFit0 : (laidAt (Agent.initial interface profile config .discounted dimension planning)
      world start 0).features.indices.length ≤ 1712)
    (hFit1 : (laidAt (Agent.initial interface profile config .discounted dimension planning)
      world start 1).features.indices.length ≤ 1712)
    (hFit2 : (laidAt (Agent.initial interface profile config .discounted dimension planning)
      world start 2).features.indices.length ≤ 1712)
    (hShared : ∃ slot,
      slot ∈ (laidAt (Agent.initial interface profile config .discounted dimension planning)
        world start 0).features.indices ∧
      slot ∈ (laidAt (Agent.initial interface profile config .discounted dimension planning)
        world start 2).features.indices)
    (hUnserv2 : (explorerOf (Kernel.memoryAt world
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      start 2).control).run.bind ExploratoryRun.serve = none)
    (hCalm2 : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt world
        (executedAgent (Agent.initial interface profile config .discounted dimension planning))
        start 2).control).rng).1 = none) :
    let agent := Agent.initial interface profile config .discounted dimension planning
    let winner := Kernel.actionAt world (executedAgent agent) start 0
    Kernel.actionAt world (executedAgent agent) start 2 = winner ∧
      explorerOf (Kernel.memoryAt world (executedAgent agent) start 3).control =
        ⟨none, (beginExploration interface.actions declaredRate
          (explorerOf (Kernel.memoryAt world (executedAgent agent) start
            2).control).rng).2.next.2⟩ := by
  dsimp only
  set agent := Agent.initial interface profile config .discounted dimension planning
  set winner := Kernel.actionAt world (executedAgent agent) start 0
  have hColdClock : agent.clock.toNat = 0 := rfl
  have hSilentBefore1 : ∀ e, e < 1 →
      (Kernel.perceptAt world (executedAgent agent) start e).reward = .zero := fun e he => by
    obtain rfl : e = 0 := by omega
    exact silent0
  have hFitsBefore1 : ∀ e, e < 1 →
      (laidAt agent world start e).features.indices.length ≤ 1999 := fun e he => by
    obtain rfl : e = 0 := by omega
    exact le_trans hFit0 (by omega)
  have hCtrl1 : controlOf (Kernel.memoryAt world (executedAgent agent) start 1) =
      ((controlOf agent).step (laidAt agent world start 0).features
        (laidAt agent world start 0).row .zero).1 := by
    have hEq := agent_young_step primitive perStep agent world start 0 (by rw [hColdClock]; omega)
    rw [silent0] at hEq; exact hEq
  have hCtrl2 : controlOf (Kernel.memoryAt world (executedAgent agent) start 2) =
      ((controlOf (Kernel.memoryAt world (executedAgent agent) start 1)).step
        (laidAt agent world start 1).features
        (laidAt agent world start 1).row .one).1 := by
    have hEq := agent_young_step primitive perStep agent world start 1 (by rw [hColdClock]; omega)
    rw [pays1] at hEq; exact hEq
  have hStep0Ex := cold_step0_exact (interface := interface) (profile := profile)
    (config := config) (dimension := dimension) (planning := planning)
    (laidAt agent world start 0).features (laidAt agent world start 0).row
    (le_trans hFit0 (by omega))
  have hRow0 : (laidAt agent world start 0).row = winner := laidAt_row agent world start 0
  obtain ⟨_, hQ1⟩ := loop_quiet primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    world start 1 (by rw [hColdClock]; omega) hSilentBefore1 hFitsBefore1
  have hT1 := loop_quietTight primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    ctrlQuietTight_initial world start 1 (by rw [hColdClock]; omega) hSilentBefore1 hFitsBefore1
  have hEnv1 := ctrlInEnv_of_ctrlQuiet BetaBand.grid hQ1 hT1
  have hW2Eq : ∀ row idx,
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start 2)).learners.get
        row).state.weights.get idx).value =
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start 1)).learners.get
        row).state.transient.z.get idx).value := fun row idx =>
    first_reward_weights primitive perStep agent [] Quiet.initial ctrlQuiet_initial world start 1
      (by rw [hColdClock]; omega) hSilentBefore1 pays1 hFitsBefore1 row idx
  have hW2NN : ∀ idx,
      0 ≤ numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        2)).learners.get winner).state.weights.get idx).value := fun idx => by
    rw [hW2Eq winner idx]; exact ((hQ1.rows winner).slots idx).zLow
  have hW2LeStep : ∀ idx,
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start
        2)).learners.get winner).state.weights.get idx).value ≤ numerical32 stepWord := by
    intro idx
    rw [hW2Eq winner idx, hCtrl1]
    by_cases hIn : winner = (laidAt agent world start 0).row ∧
        idx ∈ (laidAt agent world start 0).features.indices
    · rw [hIn.1, hStep0Ex.2.1 idx hIn.2]
    · rw [(hStep0Ex.2.2 winner idx hIn).1, zero_value]; exact step_nonneg
  have hW2WinOn0 : ∀ slot ∈ (laidAt agent world start 0).features.indices,
      numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) start 2)).learners.get
        winner).state.weights.get slot).value = numerical32 stepWord := fun slot hSlot => by
    rw [hW2Eq winner slot, hCtrl1, ← hRow0, hStep0Ex.2.1 slot hSlot]
  have hW2OtherZero : ∀ other, other ≠ winner → ∀ idx,
      (((controlOf (Kernel.memoryAt world (executedAgent agent) start 2)).learners.get
        other).state.weights.get idx).value.isZero = true := fun other hNe idx => by
    have hDorm : ∀ i, i ∉ ((controlOf (Kernel.memoryAt world (executedAgent agent) start
        1)).learners.get other).state.transient.eligible ∧
        (((controlOf (Kernel.memoryAt world (executedAgent agent) start 1)).learners.get
          other).state.weights.get i).value.isZero = true := fun i => by
      rw [hCtrl1]
      have hNot : ¬(other = (laidAt agent world start 0).row ∧
          i ∈ (laidAt agent world start 0).features.indices) := fun h => hNe (h.1.trans hRow0)
      exact ⟨(hStep0Ex.2.2 other i hNot).2, hStep0Ex.1 other i⟩
    have hD := controllerStep_dormant_row BetaBand.grid 1712 1 PostRewardEnv.ofQuiet
      (postReward_admissible_step0_grid 1712 (by omega))
      (controlOf (Kernel.memoryAt world (executedAgent agent) start 1)) hEnv1
      (laidAt agent world start 1).features hFit1 (laidAt agent world start 1).row other .one hDorm
    rw [hCtrl2]; exact hD.1 idx
  obtain ⟨sharedSlot, hSh0, hSh2⟩ := hShared
  have hStepBds : 5 / 100000 ≤ numerical32 stepWord ∧
      numerical32 stepWord ≤ 50001 / 1000000000 := by
    rw [step_value]; constructor <;> norm_num
  set c2 := controlOf (Kernel.memoryAt world (executedAgent agent) start 2)
  set f2 := (laidAt agent world start 2).features
  have hL2 : (f2.indices.length : ℚ) ≤ 1712 := by exact_mod_cast hFit2
  have hL2NN : (0 : ℚ) ≤ (f2.indices.length : ℚ) := Nat.cast_nonneg _
  have hFit0 : (f2.indices.length : ℚ) * (numerical32 stepWord + ulpHalf 0) <
      (2 : ℚ) ^ (0 : Int) := by
    unfold ulpHalf; norm_num; nlinarith only [hL2, hL2NN, hStepBds.2]
  have hPredWin :
      numerical32 stepWord ≤ numerical32 ((c2.predictAll f2).get winner) ∧
      |numerical32 ((c2.predictAll f2).get winner)| ≤ 1 / 10 := by
    rw [Controller.predictAll_def, get_map_vec]
    have hA := linearPrediction_approx (c2.learners.get winner).state f2 (numerical32 stepWord)
      step_nonneg (fun i _ => by rw [abs_of_nonneg (hW2NN i)]; exact hW2LeStep i) 0 (by omega) hFit0
    have hGe := linearPrediction_ge_of_nonneg (c2.learners.get winner).state f2
      (numerical32 stepWord) step_nonneg (fun i _ => hW2NN i) (fun i _ => hW2LeStep i)
      (by unfold ulpHalf; norm_num; nlinarith only [hL2, hL2NN, hStepBds.2])
    have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
    refine ⟨?_, ?_⟩
    · rw [← hW2WinOn0 sharedSlot hSh0]
      exact hGe.2.2 sharedSlot hSh2
    · nlinarith only [hA.2.2, hL2, hL2NN, hStepBds.2, hU0]
  have hCap2 : |numerical32 ((c2.predictAll f2).get winner) - numerical32 tieWindow| <
      (2 : ℚ) ^ (0 : Int) := by
    have hS := abs_le.mp hPredWin.2
    have hTieLo : 0 ≤ numerical32 tieWindow := by
      change 0 ≤ (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int); norm_num
    have hTieHi := tieWindow_le
    rw [abs_lt]; norm_num
    constructor <;> linarith only [hS.1, hS.2, hTieLo, hTieHi]
  have hGap2 : ∀ other, other ≠ winner →
      numerical32 ((c2.predictAll f2).get other) + numerical32 tieWindow + ulpHalf 0 <
        numerical32 ((c2.predictAll f2).get winner) := by
    intro other hNe
    have hZ : ((c2.predictAll f2).get other).isZero = true := by
      rw [Controller.predictAll_def, get_map_vec]
      exact linearPrediction_isZero_of_weights_zero _ _ (fun i _ => hW2OtherZero other hNe i)
    rw [zero_reads hZ, zero_add]
    have hTie := tieWindow_le
    have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
    linarith only [hPredWin.1, hStepBds.1, hTie, hU0]
  exact ⟨agent_action_of_margin primitive declared agent world start 2 winner 0 (by omega)
      hUnserv2 hCalm2 hCap2 hGap2,
    agent_explorer_of_margin primitive declared agent world start 2 winner 0 (by omega)
      hUnserv2 hCalm2 hCap2 hGap2⟩

private theorem gridWitness_walk :
    let live0 : Live witnessConfig :=
      ⟨witnessLive.world.setGoal (.find gridWitnessTarget), witnessLive.carried⟩
    ∃ live1 live2 live3 : Live witnessConfig,
      advance live0 (code .south) = some live1 ∧
      advance live1 (code .north) = some live2 ∧
      advance live2 (code .south) = some live3 ∧
      tile live0.world.body.position.position = (32, 32) ∧
      tile live3.world.body.position.position = (32, 33) ∧
      live0.world.harvested.isEmpty = true ∧
      live3.world.harvested.isEmpty = true ∧
      live2.world.time = 2 ∧
      live1.carried.reward = .one ∧
      live2.carried.reward = .zero ∧
      live3.carried.reward = .one := by
  dsimp only
  set live0 : Live witnessConfig :=
    ⟨witnessLive.world.setGoal (.find gridWitnessTarget), witnessLive.carried⟩
  have hPos0 : tile live0.world.body.position.position = (32, 32) := witness_start
  have hEn0 : 12 ≤ live0.world.body.energy.val := by decide
  have hUnharv0 : live0.world.harvested.isEmpty = true := rfl
  obtain ⟨live1, hAdv1, hPos1, hEn1, hGoal1, hTime1, hUnharv1, hDone1, hRew1⟩ :=
    witness_step_dir live0 .south .south rfl (by omega) hUnharv0 32 32 hPos0 (by omega)
      ⟨7, by decide⟩ ⟨8, by decide⟩ rfl rfl witness_fastWalkable_7_8
  change tile live1.world.body.position.position = (32, 33) at hPos1
  have hSat1 : live1.world.goalSatisfied = true :=
    (AcornVerif.CurrentGoals.find_goal_iff live1.world gridWitnessTarget hGoal1).mpr (by
      unfold AcornVerif.CurrentGoals.InGoalBox
      have hX : live1.world.body.position.position.x.val = 32 := congrArg Prod.fst hPos1
      have hY : live1.world.body.position.position.y.val = 33 := congrArg Prod.snd hPos1
      change (32 - live1.world.body.position.position.x.val).natAbs ≤ 3 ∧
        (36 - live1.world.body.position.position.y.val).natAbs ≤ 3
      omega)
  have hCar1 : live1.carried.reward = .one := by
    rw [hRew1, Host.StepResult.reward, hDone1, hSat1]; rfl
  obtain ⟨live2, hAdv2, hPos2, hEn2, hGoal2, hTime2, hUnharv2, hDone2, hRew2⟩ :=
    witness_step_dir live1 .north .north rfl (by omega) hUnharv1 32 33 hPos1 (by omega)
      ⟨7, by decide⟩ ⟨7, by decide⟩ rfl rfl witness_fastWalkable_7_7
  change tile live2.world.body.position.position = (32, 32) at hPos2
  have hGoal2Eq : live2.world.goal = some (.find gridWitnessTarget) := hGoal2.trans hGoal1
  have hUnsat2 : live2.world.goalSatisfied = false := by
    apply Bool.eq_false_iff.mpr
    intro hS
    have hIn := (AcornVerif.CurrentGoals.find_goal_iff live2.world gridWitnessTarget hGoal2Eq).mp hS
    have hY : live2.world.body.position.position.y.val = 32 := congrArg Prod.snd hPos2
    have hInY : (36 - live2.world.body.position.position.y.val).natAbs ≤ 3 := hIn.2
    omega
  have hCar2 : live2.carried.reward = .zero := by
    rw [hRew2, Host.StepResult.reward, hDone2, hUnsat2]; rfl
  obtain ⟨live3, hAdv3, hPos3, _, hGoal3, _, hUnharv3, hDone3, hRew3⟩ :=
    witness_step_dir live2 .south .south rfl (by omega) hUnharv2 32 32 hPos2 (by omega)
      ⟨7, by decide⟩ ⟨8, by decide⟩ rfl rfl witness_fastWalkable_7_8
  change tile live3.world.body.position.position = (32, 33) at hPos3
  have hGoal3Eq : live3.world.goal = some (.find gridWitnessTarget) := hGoal3.trans hGoal2Eq
  have hSat3 : live3.world.goalSatisfied = true :=
    (AcornVerif.CurrentGoals.find_goal_iff live3.world gridWitnessTarget hGoal3Eq).mpr (by
      unfold AcornVerif.CurrentGoals.InGoalBox
      have hX : live3.world.body.position.position.x.val = 32 := congrArg Prod.fst hPos3
      have hY : live3.world.body.position.position.y.val = 33 := congrArg Prod.snd hPos3
      change (32 - live3.world.body.position.position.x.val).natAbs ≤ 3 ∧
        (36 - live3.world.body.position.position.y.val).natAbs ≤ 3
      omega)
  have hCar3 : live3.carried.reward = .one := by
    rw [hRew3, Host.StepResult.reward, hDone3, hSat3]; rfl
  have hT2 : live2.world.time = 2 := by rw [hTime2, hTime1]; rfl
  exact ⟨live1, live2, live3, hAdv1, hAdv2, hAdv3, hPos0, hPos3, hUnharv0, hUnharv3, hT2,
    hCar1, hCar2, hCar3⟩

private theorem gridWitness_overlap3 (planning : PlanningSelection)
    (live0 live3 : Live witnessConfig)
    (hUnharv0 : live0.world.harvested.isEmpty = true)
    (hUnharv3 : live3.world.harvested.isEmpty = true)
    (hPos0 : tile live0.world.body.position.position = (32, 32))
    (hPos3 : tile live3.world.body.position.position = (32, 33))
    (hSt3 : Kernel.stateAt
      (gridWorld witnessConfig
        (AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning
          .learnThenAct).profile.taskMode)
      (executedAgent (Agent.initial Grid.interface
        (AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning .learnThenAct).profile
        (AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning .learnThenAct).config
        .discounted
        (AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning .learnThenAct).dimension
        planning))
      (some live0) 3 = some live3) :
    let c := AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning .learnThenAct
    let agent := Agent.initial Grid.interface c.profile c.config .discounted c.dimension planning
    let world := gridWorld witnessConfig c.profile.taskMode
    (laidAt agent world (some live0) 3).features.indices.length + 1 <
      9 * ((laidAt agent world (some live0) 3).features.indices.countP
        fun idx => decide (idx ∈ (laidAt agent world (some live0) 0).features.indices)) := by
  dsimp only
  let c := AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning .learnThenAct
  let agent := Agent.initial Grid.interface c.profile c.config .discounted c.dimension planning
  have hWords0 : ∀ w ∈ witnessGrassWords,
      w ∈ (Kernel.perceptAt (gridWorld witnessConfig c.profile.taskMode)
        (executedAgent agent) (some live0) 0).frame.words :=
    witness_observe_grass_words live0.world c.profile.taskMode hUnharv0 0 (by omega)
      (by simpa using hPos0)
  have hWords3 : ∀ w ∈ witnessGrassWords,
      w ∈ (Kernel.perceptAt (gridWorld witnessConfig c.profile.taskMode)
        (executedAgent agent) (some live0) 3).frame.words := by
    intro w hw
    change w ∈ ((gridWorld witnessConfig c.profile.taskMode).percept
      (Kernel.stateAt _ _ _ 3)).frame.words
    rw [hSt3]
    exact witness_observe_grass_words live3.world c.profile.taskMode hUnharv3 1
      (by omega) (by simpa using hPos3) w hw
  let sub : List (FeatIdx c.dimension) := witnessGrassHashes
  have hHashes : ∀ slot ∈ sub,
      slot ∈ (laidAt agent (gridWorld witnessConfig c.profile.taskMode)
        (some live0) 3).features.indices ∧
      decide (slot ∈ (laidAt agent (gridWorld witnessConfig c.profile.taskMode)
        (some live0) 0).features.indices) = true := by
    intro slot hSlot
    have hMem := witnessGrassHashes_mem slot hSlot
    obtain ⟨t, ht, hMap⟩ := List.mem_flatMap.mp hMem
    obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hMap
    have hT : t < c.config.tilings.toNat := by
      have hLt := List.mem_range.mp ht
      change t < Acorn.FeatureConstants.defaultTilings.toUInt64.toNat
      have h8 : Acorn.FeatureConstants.defaultTilings.toUInt64.toNat = 8 := by decide
      omega
    have hIn0 : slot ∈ (laidAt agent (gridWorld witnessConfig c.profile.taskMode)
        (some live0) 0).features.indices := by
      have hW := AcornVerif.CurrentFrameSlots.word_slot
        (Kernel.memoryAt (gridWorld witnessConfig c.profile.taskMode)
          (executedAgent agent) (some live0) 0) .learnThenAct _ w (hWords0 w hw) t hT
      have hEq' : FeatIdx.fromHash c.dimension
          (Rng.hash3 (c.config.seed ^^^ t.toUInt64) w.channel w.value) = slot := hEq
      rwa [hEq'] at hW
    have hIn3 : slot ∈ (laidAt agent (gridWorld witnessConfig c.profile.taskMode)
        (some live0) 3).features.indices := by
      have hW := AcornVerif.CurrentFrameSlots.word_slot
        (Kernel.memoryAt (gridWorld witnessConfig c.profile.taskMode)
          (executedAgent agent) (some live0) 3) .learnThenAct _ w (hWords3 w hw) t hT
      have hEq' : FeatIdx.fromHash c.dimension
          (Rng.hash3 (c.config.seed ^^^ t.toUInt64) w.channel w.value) = slot := hEq
      rwa [hEq'] at hW
    exact ⟨hIn3, decide_eq_true hIn0⟩
  have hCnt3 : 191 ≤ (laidAt agent (gridWorld witnessConfig c.profile.taskMode)
      (some live0) 3).features.indices.countP
        (fun idx => decide (idx ∈ (laidAt agent (gridWorld witnessConfig
          c.profile.taskMode) (some live0) 0).features.indices)) :=
    le_trans witness_grass_block_ok.2.2
      (countP_ge_of_nodup_subset sub _ _ witness_grass_block_ok.2.1 hHashes)
  have hFits3 : (laidAt agent (gridWorld witnessConfig c.profile.taskMode)
      (some live0) 3).features.indices.length ≤ 1712 := by
    have hF := unpopulated_frame AcornVerif.CurrentConcealedTargetRung.witness_unpopulated
      c.profile.taskMode .learnThenAct
      (Kernel.memoryAt (gridWorld witnessConfig c.profile.taskMode)
        (executedAgent agent) (some live0) 3)
      (Kernel.stateAt (gridWorld witnessConfig c.profile.taskMode)
        (executedAgent agent) (some live0) 3)
    rw [standard_slots 64 ⟨.primitive, .discounted⟩ planning .learnThenAct] at hF
    exact hF
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hFits3 1)
    (Nat.lt_of_lt_of_le (by omega : 1712 + 1 < 9 * 191) (Nat.mul_le_mul_left 9 hCnt3))

private theorem gridWorld_stateAt_succ {config : Host.WorldConfig} {mode : TaskFeatureMode}
    (agent : Kernel.Agent Grid.interface) (start : Option (Live config)) (t : ℕ)
    {live : Live config} {act : Features.Action Grid.interface.actions.word.toNat}
    {next : Option (Live config)}
    (hSt : Kernel.stateAt (gridWorld config mode) agent start t = some live)
    (hAct : Kernel.actionAt (gridWorld config mode) agent start t = act)
    (hAdv : advance live act = next) :
    Kernel.stateAt (gridWorld config mode) agent start (t + 1) = next := by
  change (Kernel.stateAt (gridWorld config mode) agent start t).bind
    (advance · (Kernel.actionAt (gridWorld config mode) agent start t)) = next
  rw [hSt, hAct]
  exact hAdv

private theorem gridWorld_perceptAt_reward {config : Host.WorldConfig} {mode : TaskFeatureMode}
    (agent : Kernel.Agent Grid.interface) (start : Option (Live config)) (t : ℕ)
    {live : Live config} {r : Binary32}
    (hSt : Kernel.stateAt (gridWorld config mode) agent start t = some live)
    (hRew : live.carried.reward = r) :
    (Kernel.perceptAt (gridWorld config mode) agent start t).reward = r := by
  change ((gridWorld config mode).percept
    (Kernel.stateAt (gridWorld config mode) agent start t)).reward = r
  rw [hSt]
  exact hRew

private theorem gridWorld_perceptAt_words {config : Host.WorldConfig} {mode : TaskFeatureMode}
    (agent : Kernel.Agent Grid.interface) (start : Option (Live config)) (t : ℕ)
    {live : Live config}
    (hSt : Kernel.stateAt (gridWorld config mode) agent start t = some live) :
    (Kernel.perceptAt (gridWorld config mode) agent start t).frame.words =
      ((gridWorld config mode).percept (some live)).frame.words := by
  change ((gridWorld config mode).percept
    (Kernel.stateAt (gridWorld config mode) agent start t)).frame.words = _
  rw [hSt]

private theorem shared_slot_laidAt {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (agent : Agent interface profile config criterion dimension planning)
    (world : Kernel.World interface) (start : world.State) (t1 t2 : ℕ) (word : SensorWord)
    (h1 : word ∈ (Kernel.perceptAt world (executedAgent agent) start t1).frame.words)
    (h2 : word ∈ (Kernel.perceptAt world (executedAgent agent) start t2).frame.words)
    (hTiled : 0 < config.tilings.toNat) :
    ∃ slot, slot ∈ (laidAt agent world start t1).features.indices ∧
      slot ∈ (laidAt agent world start t2).features.indices :=
  AcornVerif.CurrentFrameSlots.shared_slot
    (Kernel.memoryAt world (executedAgent agent) start t1)
    (Kernel.memoryAt world (executedAgent agent) start t2) .learnThenAct .learnThenAct
    (Kernel.perceptAt world (executedAgent agent) start t1)
    (Kernel.perceptAt world (executedAgent agent) start t2) word h1 h2 hTiled

theorem unpopulated_grid_postReward_witness (planning : PlanningSelection) :
    let construction := AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning
      .learnThenAct
    let agent := Agent.initial Grid.interface construction.profile construction.config
      .discounted construction.dimension planning
    let start : Option (Live witnessConfig) :=
      some ⟨witnessLive.world.setGoal (.find gridWitnessTarget), witnessLive.carried⟩
    let world := gridWorld witnessConfig construction.profile.taskMode
    (Kernel.perceptAt world (executedAgent agent) start 0).reward = .zero ∧
      (Kernel.perceptAt world (executedAgent agent) start 1).reward = .one ∧
      (Kernel.perceptAt world (executedAgent agent) start 2).reward = .zero ∧
      Kernel.actionAt world (executedAgent agent) start 0 = code .south ∧
      Kernel.actionAt world (executedAgent agent) start 1 = code .north ∧
      Kernel.actionAt world (executedAgent agent) start 2 = code .south ∧
      (Kernel.perceptAt world (executedAgent agent) start 3).reward = .one ∧
      Kernel.actionAt world (executedAgent agent) start 3 = code .south ∧
      CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.fold BetaBand.grid 1712 [1, 0])
        (controlOf (Kernel.memoryAt world (executedAgent agent) start 3)) := by
  dsimp only
  let construction := AgentConstruction.standard 64 ⟨.primitive, .discounted⟩ planning
    .learnThenAct
  let agent := Agent.initial Grid.interface construction.profile construction.config
    .discounted construction.dimension planning
  let live0 : Live witnessConfig :=
    ⟨witnessLive.world.setGoal (.find gridWitnessTarget), witnessLive.carried⟩
  have hPrim : construction.profile.usesHierarchy = false := rfl
  have hPerStep : construction.profile.credit = .perStep := rfl
  have hDecl : construction.profile.rate = .declared := rfl
  have hExpInit : explorerOf agent.control = gridWitnessExplorer := rfl
  have hExpFacts := gridWitness_explorer_facts
  obtain ⟨live1, live2, live3, hAdv1, hAdv2, hAdv3, hPos0, hPos3, hUnharv0, hUnharv3, hT2,
    hCar1, hCar2, hCar3⟩ := gridWitness_walk
  have hP0Rew : (Kernel.perceptAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 0).reward = .zero := rfl
  have hQuiet1 := explorer_after_quiet hPrim hDecl agent Quiet.initial
    (gridWorld witnessConfig construction.profile.taskMode) (some live0) 1
    (fun e he => by
      obtain rfl : e = 0 := by omega
      exact hP0Rew)
  have hAct0 : Kernel.actionAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 0 = code .south := by
    have hA := hQuiet1.1 0 (by omega)
    rw [hExpInit] at hA; exact hA.trans hExpFacts.1
  have hSt1 : Kernel.stateAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 1 = some live1 :=
    gridWorld_stateAt_succ (executedAgent agent) (some live0) 0 rfl hAct0 hAdv1
  have hP1Rew : (Kernel.perceptAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 1).reward = .one :=
    gridWorld_perceptAt_reward (executedAgent agent) (some live0) 1 hSt1 hCar1
  have hAct1 : Kernel.actionAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 1 = code .north := by
    have hA := hQuiet1.1 1 (by omega)
    rw [hExpInit] at hA; exact hA.trans hExpFacts.2.1
  have hExp2 : explorerOf (Kernel.memoryAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 2).control = gridWitnessExplorer.after 2 := by
    rw [hQuiet1.2, hExpInit]
  have hSt2 : Kernel.stateAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 2 = some live2 :=
    gridWorld_stateAt_succ (executedAgent agent) (some live0) 1 hSt1 hAct1 hAdv2
  have hP2Rew : (Kernel.perceptAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 2).reward = .zero :=
    gridWorld_perceptAt_reward (executedAgent agent) (some live0) 2 hSt2 hCar2
  have hFitsAll : ∀ t, (laidAt agent (gridWorld witnessConfig construction.profile.taskMode)
      (some live0) t).features.indices.length ≤ 1712 := fun t => by
    have hF := unpopulated_frame AcornVerif.CurrentConcealedTargetRung.witness_unpopulated
      construction.profile.taskMode .learnThenAct
      (Kernel.memoryAt (gridWorld witnessConfig construction.profile.taskMode)
        (executedAgent agent) (some live0) t)
      (Kernel.stateAt (gridWorld witnessConfig construction.profile.taskMode)
        (executedAgent agent) (some live0) t)
    rw [standard_slots 64 ⟨.primitive, .discounted⟩ planning .learnThenAct] at hF
    exact hF
  have hDay0 : (⟨0x41, 0⟩ : SensorWord) ∈ (Kernel.perceptAt
      (gridWorld witnessConfig construction.profile.taskMode) (executedAgent agent)
      (some live0) 0).frame.words :=
    AcornVerif.CurrentFrameSlots.percept_day_word construction.profile.taskMode (some live0)
      (fun l hl => by cases Option.some.inj hl; decide)
  have hDay2 : (⟨0x41, 0⟩ : SensorWord) ∈ (Kernel.perceptAt
      (gridWorld witnessConfig construction.profile.taskMode) (executedAgent agent)
      (some live0) 2).frame.words := by
    rw [gridWorld_perceptAt_words (executedAgent agent) (some live0) 2 hSt2]
    exact AcornVerif.CurrentFrameSlots.percept_day_word construction.profile.taskMode (some live2)
      (fun l hl => by cases Option.some.inj hl; rw [hT2]; decide)
  have hShared02 := shared_slot_laidAt agent
    (gridWorld witnessConfig construction.profile.taskMode) (some live0) 0 2 ⟨0x41, 0⟩
    hDay0 hDay2 construction.config.tilingsPositive
  have hMat : construction.config.tester.maturity = 1000 := rfl
  have hStep2 := cold_postReward1_step2_choice hPrim hPerStep hDecl
    (gridWorld witnessConfig construction.profile.taskMode) (some live0)
    (by rw [hMat]; omega) hP0Rew hP1Rew (hFitsAll 0) (hFitsAll 1) (hFitsAll 2)
    hShared02 (by rw [hExp2]; exact hExpFacts.2.2.1) (by rw [hExp2]; exact hExpFacts.2.2.2.1)
  have hAct2 : Kernel.actionAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 2 = code .south := hStep2.1.trans hAct0
  have hExp3 : explorerOf (Kernel.memoryAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 3).control =
      ⟨none, (beginExploration Grid.interface.actions declaredRate
        (gridWitnessExplorer.after 2).rng).2.next.2⟩ := by
    have hE := hStep2.2; rw [hExp2] at hE; exact hE
  have hSt3 : Kernel.stateAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 3 = some live3 :=
    gridWorld_stateAt_succ (executedAgent agent) (some live0) 2 hSt2 hAct2 hAdv3
  have hP3Rew : (Kernel.perceptAt (gridWorld witnessConfig construction.profile.taskMode)
      (executedAgent agent) (some live0) 3).reward = .one :=
    gridWorld_perceptAt_reward (executedAgent agent) (some live0) 3 hSt3 hCar3
  have hOverlap3 := gridWitness_overlap3 planning live0 live3 hUnharv0 hUnharv3 hPos0 hPos3 hSt3
  have hMain := unpopulated_grid_postReward_second_decision
    AcornVerif.CurrentConcealedTargetRung.witness_unpopulated
    construction.profile.taskMode 64 ⟨.primitive, .discounted⟩ planning .learnThenAct
    construction.profile construction.dimension hPrim hPerStep hDecl (some live0)
    (by rw [hMat]; omega) hP0Rew hP1Rew hP2Rew
    (by rw [hAct1, hAct0]; decide) hOverlap3
    (by rw [hExp3]; rfl) (by rw [hExp3]; exact hExpFacts.2.2.2.2)
  exact ⟨hP0Rew, hP1Rew, hP2Rew, hAct0, hAct1, hAct2, hP3Rew,
    hMain.2.2.trans hAct0, hMain.1⟩

end GridFrameAcquisition

section DoorMultiVisit

private def BetaBand.door : BetaBand where
  betaRadCap := 9 / 100
  alphaLo := 42 / 1000000
  alphaHi := 565 / 10000000
  metaRatioCap := 25
  zCap := 53 / 100000
  zDecCap := 473 / 1000000
  oneSubTLo := 95 / 100
  freshZLo := 39 / 1000000
  frameCap := 100
  betaRadCap_nonneg := by norm_num
  alphaLo_pos := by norm_num
  alpha_ordered := by norm_num
  alphaHi_le_one := by norm_num
  metaRatio_ok := by unfold ulpHalf; norm_num
  metaRatio_lt := by norm_num
  zCap_nonneg := by norm_num
  zCap_le_one := by norm_num
  hScale_ok := by unfold ulpHalf; norm_num
  zDec_ok := by unfold ulpHalf; norm_num
  zDec_le_zCap := by norm_num
  zClose_ok := by unfold ulpHalf; norm_num
  rate_ok := by unfold ulpHalf; norm_num
  rate_cap := by unfold ulpHalf; norm_num
  t_ok := by unfold ulpHalf; norm_num
  t_cap := by unfold ulpHalf; norm_num
  oneSubTLo_pos := by norm_num
  zDec_le_oneSubT := by norm_num
  freshZ_ok := by unfold ulpHalf; norm_num
  step_in_band := BetaBand.grid.step_in_band
  trace_in_band := BetaBand.grid.trace_in_band
  beta_in_rails := BetaBand.grid.beta_in_rails
  exp_in_band := BetaBand.grid.exp_in_band

private theorem admissible_grid_to_door {env : PostRewardEnv} {R : ℚ}
    (h : env.Admissible BetaBand.grid 100 R) : env.Admissible BetaBand.door 100 R :=
  ⟨h.nonnegW, h.nonnegDW, h.nonnegH, h.nonnegP, h.nonnegVOld, h.nonnegVDelta, h.nonnegBeta,
    h.nonnegR, le_rfl, h.betaFits, h.wFits, h.vFits, h.deltaFits, h.vDeltaFits, h.diffFits,
    h.metaProdFits, h.metaDeltaFits, h.hFits, h.pFits⟩

private theorem ctrlInEnv_door_to_grid {dim : Dimension} {actions : Nat} {env : PostRewardEnv}
    {c : Features.Controller ctrlCfg dim actions} (h : CtrlInEnv BetaBand.door env c) :
    CtrlInEnv BetaBand.grid env c :=
  ⟨h.restart, h.vOldFin, h.vOldBd, h.vDeltaFin, h.vDeltaBd, h.rails, fun r i =>
    let s := h.slots r i
    ⟨s.wFin, s.wBd, s.betaFin, s.betaBd, s.zFin, s.zLo, s.zHi, s.zBarFin, s.zBarLo, s.zBarHi,
      s.zDeltaFin, s.zDeltaLo, s.zDeltaHi, s.lastAlphaFin, s.lastAlphaLo, s.lastAlphaHi,
      s.dwFin, s.dwBd, s.hFin, s.hBd, s.hOldFin, s.hOldBd, s.hTempFin, s.hTempBd, s.pFin, s.pBd⟩⟩

private theorem ctrlInEnv_grid_to_door {dim : Dimension} {actions : Nat} {env : PostRewardEnv}
    {c : Features.Controller ctrlCfg dim actions} (h : CtrlInEnv BetaBand.grid env c) :
    CtrlInEnv BetaBand.door env c :=
  ⟨h.restart, h.vOldFin, h.vOldBd, h.vDeltaFin, h.vDeltaBd, h.rails, fun r i =>
    let s := h.slots r i
    ⟨s.wFin, s.wBd, s.betaFin, s.betaBd, s.zFin, s.zLo, s.zHi, s.zBarFin, s.zBarLo, s.zBarHi,
      s.zDeltaFin, s.zDeltaLo, s.zDeltaHi, s.lastAlphaFin, s.lastAlphaLo, s.lastAlphaHi,
      s.dwFin, s.dwBd, s.hFin, s.hBd, s.hOldFin, s.hOldBd, s.hTempFin, s.hTempBd, s.pFin, s.pBd⟩⟩

private theorem postReward_admissible_door_100 :
    PostRewardEnv.ofQuiet.AllAdmissible BetaBand.grid 100 [1, 0, 1, 0] := by
  have h0 : PostRewardEnv.ofQuiet.Admissible BetaBand.grid 100 1 :=
    postReward_admissible_step0_grid 100 (by omega)
  have h1 : (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).Admissible BetaBand.grid 100 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by decide,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
        PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
      norm_num
  have h2 : ((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0).Admissible
      BetaBand.grid 100 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by decide,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
        PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
      norm_num
  have h3 : (((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0).next
      BetaBand.grid 100 1).Admissible BetaBand.grid 100 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by decide,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
        PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
      norm_num
  exact ⟨h0, h1, h2, h3, trivial⟩

private theorem door_env1_bounds :
    let env1 := PostRewardEnv.ofQuiet.next BetaBand.grid 100 1
    env1.wMax ≤ 6 / 10000 ∧ env1.vDeltaMax ≤ 54 / 1000 := by
  refine ⟨?_, ?_⟩
  all_goals
    simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
      PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
    norm_num

private theorem door_env2_bounds :
    let env2 := (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0
    env2.wMax ≤ 6 / 10000 ∧ env2.vBound 100 ≤ 6 / 100 ∧
      env2.vOldMax ≤ 6 / 100 ∧ env2.vDeltaMax ≤ 4 / 1000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
      PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
    norm_num

private theorem door_env3_wCap :
    (((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100
      0).next BetaBand.grid 100 1).wMax ≤ 13 / 10000 := by
  simp only [PostRewardEnv.ofQuiet, PostRewardEnv.next, PostRewardEnv.vBound,
    PostRewardEnv.deltaBound, BetaBand.grid, ulpHalf]
  norm_num

private theorem postRewardEnv_fold_four (band : BetaBand) (L : ℕ) (env : PostRewardEnv)
    (r0 r1 r2 r3 : ℚ) :
    env.fold band L [r0, r1, r2, r3] =
      (((env.next band L r0).next band L r1).next band L r2).next band L r3 := rfl

private theorem controllerStep_other_z_decay {dim : Dimension} {actions : Nat}
    (c : Features.Controller ctrlCfg dim actions) (hRestart : c.restartPending = false)
    (feat : SwiftTd.ActiveSet dim) (act other : Features.Action actions) (hNe : act ≠ other)
    (rew : Binary32) (idx : FeatIdx dim) (zCap : ℚ) (hCapNN : 0 ≤ zCap) (hCapLe : zCap ≤ 1 / 100)
    (hZFin : ((c.learners.get other).state.transient.z.get idx).value.Finite)
    (hZLo : 0 ≤ numerical32 ((c.learners.get other).state.transient.z.get idx).value)
    (hZHi : numerical32 ((c.learners.get other).state.transient.z.get idx).value ≤ zCap) :
    numerical32 (((c.step feat act rew).1.learners.get other).state.transient.z.get idx).value ≤
      zCap * (8911 / 10000 : ℚ) + ulpHalf 0 := by
  rw [controllerStep_row_other c hRestart feat act other hNe rew]
  set st := (c.learners.get other).state
  set delta := (rew.add (ctrlCfg.rule.gamma.mul ((c.predictAll feat).get act))).sub c.vOld
  set decay := ctrlCfg.rule.gamma.mul ctrlCfg.lambda
  have hDecEq : decay = decayOf .discounted := rfl
  have hFP := firstLoop_pointwise st (row_unique c other) delta c.vDelta decay
  have hU0 : 0 ≤ ulpHalf 0 := ulpHalf_nonneg 0
  by_cases hMem : idx ∈ st.transient.eligible
  · have hAt := hFP.2.2.2.2.2.2 idx hMem
    cases hPr : (st.firstLoopElement idx delta c.vDelta decay).2
    · have hReg := hAt.2.2
      simp only [hPr, Bool.false_eq_true, ite_false] at hReg
      have hZ0 := congrArg (·[0]) hReg
      have hZEq : (((st.learnFirstLoop ctrlCfg delta c.vDelta decay).transient.z.get idx).value) =
          (st.transient.z.get idx).value.mul (decayOf .discounted) := by
        simpa [registers, NumericState.firstLoopElement, vector_get, hDecEq] using hZ0
      rw [hZEq]
      have hDec := ctrlCfg_decay_bounds
      have hMul := binary32_mul_strict_error (st.transient.z.get idx).value (decayOf .discounted)
        hZFin hDec.1 0 (by omega) (by
          rw [abs_mul, abs_of_nonneg hZLo, abs_of_nonneg (by linarith [hDec.2.1])]
          norm_num; nlinarith only [hZLo, hZHi, hCapLe, hDec.2.1, hDec.2.2])
      have hHi := (abs_le.mp hMul.2).2
      have hProd : numerical32 (st.transient.z.get idx).value *
          numerical32 (decayOf .discounted) ≤ zCap * (8911 / 10000 : ℚ) := by
        nlinarith only [hZLo, hZHi, hCapNN, hDec.2.1, hDec.2.2]
      unfold ulpHalf
      linarith only [hHi, hProd]
    · have hReg := hAt.2.2
      simp only [hPr, ite_true] at hReg
      have hZ0 := congrArg (·[0]) hReg
      have hZEq : (((st.learnFirstLoop ctrlCfg delta c.vDelta decay).transient.z.get idx).value) =
          .zero := by
        simpa [registers] using hZ0
      rw [hZEq, zero_value]
      nlinarith only [hCapNN, hU0]
  · have hAt := hFP.2.2.2.2.2.1 idx hMem
    have hSupp := row_supported c other idx hMem
    have hZ0 := congrArg (·[0]) (hAt.2.2.trans hSupp)
    have hZEq : (((st.learnFirstLoop ctrlCfg delta c.vDelta decay).transient.z.get idx).value) =
        .zero := by
      simpa [registers] using hZ0
    rw [hZEq, zero_value]
    nlinarith only [hCapNN, hU0]

private theorem door_step3_slot_gain_door {dim : Dimension}
    (st : NumericState ctrlCfg dim) (idx : FeatIdx dim) (delta3 vDelta : Binary32)
    (hDeltaFin : delta3.Finite)
    (hDeltaLo : 87 / 100 ≤ numerical32 delta3) (hDeltaHi : numerical32 delta3 ≤ 113 / 100)
    (hVDFin : vDelta.Finite) (hVDBd : |numerical32 vDelta| ≤ 4 / 1000)
    (hW3Abs : |numerical32 (st.weights.get idx).value| ≤ 6 / 10000)
    (hZFin : (st.transient.z.get idx).value.Finite)
    (hZLo : 39 / 1000000 ≤ numerical32 (st.transient.z.get idx).value)
    (hZHi : numerical32 (st.transient.z.get idx).value ≤ 53 / 100000)
    (hZDFin : (st.transient.zDelta.get idx).value.Finite)
    (hZDLo : 0 ≤ numerical32 (st.transient.zDelta.get idx).value)
    (hZDHi : numerical32 (st.transient.zDelta.get idx).value ≤ 565 / 10000000) :
    numerical32 (st.weights.get idx).value + 335 / 10000000 ≤
      numerical32 ((st.firstLoopElement idx delta3 vDelta (decayOf .discounted)).1.weights.get
        idx).value := by
  set w := (st.weights.get idx).value
  set z := (st.transient.z.get idx).value
  set zd := (st.transient.zDelta.get idx).value
  have hProd2Bd : |numerical32 zd * numerical32 vDelta| ≤ 23 / 100000000 := by
    rw [abs_mul, abs_of_nonneg hZDLo]
    nlinarith [abs_nonneg (numerical32 vDelta)]
  have hProd1Bd : |numerical32 delta3 * numerical32 z| ≤ 6 / 10000 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
  have hExactLo : 3370 / 100000000 ≤
      exactWeightDelta (numerical32 delta3) (numerical32 z) (numerical32 zd)
        (numerical32 vDelta) := by
    unfold exactWeightDelta
    have hP2S := abs_le.mp hProd2Bd
    nlinarith
  have hExactAbs : |exactWeightDelta (numerical32 delta3) (numerical32 z) (numerical32 zd)
      (numerical32 vDelta)| ≤ 7 / 10000 := by
    unfold exactWeightDelta
    have hT := abs_sub (numerical32 delta3 * numerical32 z) (numerical32 zd * numerical32 vDelta)
    linarith
  have hDomBds : numerical32 ctrlCfg.rule.domain.range.lower ≤ -64 ∧
      64 ≤ numerical32 ctrlCfg.rule.domain.range.upper := by
    have hLo := (ctrlCfg_domain_contains ⟨0xc2800000⟩
      (by change |(-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)| ≤ 64; norm_num)).1
    have hHi := (ctrlCfg_domain_contains ⟨0x42800000⟩
      (by change |(1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)| ≤ 64; norm_num)).2
    have h1 : numerical32 ⟨0xc2800000⟩ = -64 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
    have h2 : numerical32 ⟨0x42800000⟩ = 64 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
    rw [h1] at hLo; rw [h2] at hHi; exact ⟨hLo, hHi⟩
  have hPow0 : (2 : ℚ) ^ (0 : Int) = 1 := by norm_num
  have hApprox := firstLoopElement_weight_approx st idx delta3 vDelta (decayOf .discounted)
    0 (by omega) hDeltaFin hVDFin hZFin hZDFin
    (by rw [hPow0]; exact lt_of_le_of_lt hProd1Bd (by norm_num))
    (by rw [hPow0]; exact lt_of_le_of_lt hProd2Bd (by norm_num))
    (by unfold ulpHalf; norm_num; linarith)
    (by
      have hT := abs_add_le (numerical32 w)
        (exactWeightDelta (numerical32 delta3) (numerical32 z) (numerical32 zd)
          (numerical32 vDelta))
      unfold ulpHalf; norm_num; linarith)
    (by
      have h1 := (abs_le.mp hW3Abs).1
      have h2 := (abs_le.mp hExactAbs).1
      unfold ulpHalf; norm_num; linarith [hDomBds.1])
    (by
      have h1 := (abs_le.mp hW3Abs).2
      have h2 := (abs_le.mp hExactAbs).2
      unfold ulpHalf; norm_num; linarith [hDomBds.2])
  have hLo := (abs_le.mp hApprox.2.2.2.2.2).1
  have hU0 : 4 * ulpHalf 0 ≤ 12 / 100000000 := by unfold ulpHalf; norm_num
  linarith

private theorem door_visits_0_to_3 {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (declared : profile.rate = .declared)
    (key : Kernel.Act interface) (shown paid : Percept interface)
    (silent : shown.reward = .zero) (pays : paid.reward = .one)
    (young : 5 ≤ config.tester.maturity)
    (opens : Kernel.actionAt (door key shown paid)
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      Door.start 0 = key)
    (fits : ∀ t, t ≤ 4 →
      (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start t).features.indices.length ≤ 100)
    (hWin02 : ∃ slot,
      slot ∈ (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start 0).features.indices ∧
      slot ∈ (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start 2).features.indices)
    (hUnserved2 : (explorerOf (Kernel.memoryAt (door key shown paid)
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      Door.start 2).control).run.bind ExploratoryRun.serve = none)
    (hCalm2 : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt (door key shown paid)
        (executedAgent (Agent.initial interface profile config .discounted dimension planning))
        Door.start 2).control).rng).1 = none) :
    let agent := Agent.initial interface profile config .discounted dimension planning
    let world := door key shown paid
    Kernel.perceptAt world (executedAgent agent) Door.start 0 = shown ∧
      Kernel.stateAt world (executedAgent agent) Door.start 4 = Door.start ∧
      Kernel.actionAt world (executedAgent agent) Door.start 2 = key ∧
      Kernel.perceptAt world (executedAgent agent) Door.start 3 = paid ∧
      explorerOf (Kernel.memoryAt world (executedAgent agent) Door.start 3).control =
        ⟨none, (beginExploration interface.actions declaredRate
          (explorerOf (Kernel.memoryAt world (executedAgent agent) Door.start
            2).control).rng).2.next.2⟩ ∧
      CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1)
        (controlOf (Kernel.memoryAt world (executedAgent agent) Door.start 2)) ∧
      CtrlInEnv BetaBand.grid
        ((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0)
        (controlOf (Kernel.memoryAt world (executedAgent agent) Door.start 3)) ∧
      (∀ idx ∈ (laidAt agent world Door.start 0).features.indices,
        numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
          2)).learners.get key).state.weights.get idx).value = numerical32 stepWord) ∧
      (∀ row idx, 0 ≤ numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent)
        Door.start 2)).learners.get row).state.weights.get idx).value) ∧
      (∀ idx,
        numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
            2)).learners.get key).state.weights.get idx).value - 318 / 100000000 ≤
          numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
            3)).learners.get key).state.weights.get idx).value) ∧
      (∀ other, other ≠ key → ∀ idx,
        numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
          3)).learners.get other).state.weights.get idx).value ≤ 4 / 1000000) ∧
      (∀ other, other ≠ key → ∀ idx,
        numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
          3)).learners.get other).state.transient.z.get idx).value ≤ 504 / 10000000) ∧
      (∀ other, other ≠ key → ∀ idx,
        (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
          3)).learners.get other).state.transient.zDelta.get idx).value = .zero) ∧
      (∀ idx ∈ (laidAt agent world Door.start 2).features.indices,
        39 / 1000000 ≤ numerical32 (((controlOf (Kernel.memoryAt world
          (executedAgent agent) Door.start 3)).learners.get key).state.transient.z.get
          idx).value ∧
        idx ∈ ((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
          3)).learners.get key).state.transient.eligible) := by
  dsimp only
  set agent := Agent.initial interface profile config .discounted dimension planning
  have hColdClock : agent.clock.toNat = 0 := rfl
  obtain ⟨hP0, hSt1, hSt2⟩ := door_visit key shown paid (executedAgent agent) 0 rfl
  have hP1 : Kernel.perceptAt (door key shown paid) (executedAgent agent) Door.start 1 = paid := by
    change (door key shown paid).percept
      (Kernel.stateAt (door key shown paid) (executedAgent agent) Door.start 1) = paid
    rw [hSt1, opens, decide_eq_true rfl]; rfl
  obtain ⟨hP2, hSt3, hSt4⟩ := door_visit key shown paid (executedAgent agent) 2 hSt2
  have hSilent0 : ∀ earlier, earlier < 1 →
      (Kernel.perceptAt (door key shown paid) (executedAgent agent) Door.start earlier).reward =
        .zero := by
    intro e he
    obtain rfl : e = 0 := by omega
    rw [hP0]; exact silent
  have hFitsBefore1 : ∀ earlier, earlier < 1 →
      (laidAt agent (door key shown paid) Door.start earlier).features.indices.length ≤ 1999 := by
    intro e he
    obtain rfl : e = 0 := by omega
    exact le_trans (fits 0 (by omega)) (by omega)
  obtain ⟨_, hQ1⟩ := loop_quiet primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    (door key shown paid) Door.start 1 (by rw [hColdClock]; omega) hSilent0 hFitsBefore1
  have hT1 := loop_quietTight primitive perStep agent [] Quiet.initial ctrlQuiet_initial
    ctrlQuietTight_initial (door key shown paid) Door.start 1 (by rw [hColdClock]; omega)
    hSilent0 hFitsBefore1
  have hEnv0 := ctrlInEnv_of_ctrlQuiet BetaBand.grid hQ1 hT1
  obtain ⟨hAdm0, hAdm1, _, _, _⟩ := postReward_admissible_door_100
  have hCtrl1 : controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
      Door.start 1) =
      ((controlOf agent).step (laidAt agent (door key shown paid) Door.start 0).features
        (laidAt agent (door key shown paid) Door.start 0).row .zero).1 := by
    have hEq := agent_young_step primitive perStep agent (door key shown paid) Door.start 0
      (by rw [hColdClock]; omega)
    rw [hP0, silent] at hEq; exact hEq
  have hCtrl2 : controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
      Door.start 2) =
      ((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 1)).step
        (laidAt agent (door key shown paid) Door.start 1).features
        (laidAt agent (door key shown paid) Door.start 1).row .one).1 := by
    have hEq := agent_young_step primitive perStep agent (door key shown paid) Door.start 1
      (by rw [hColdClock]; omega)
    rw [hP1, pays] at hEq; exact hEq
  have hStep0Ex := cold_step0_exact (interface := interface) (profile := profile)
    (config := config) (dimension := dimension) (planning := planning)
    (laidAt agent (door key shown paid) Door.start 0).features
    (laidAt agent (door key shown paid) Door.start 0).row
    (le_trans (fits 0 (by omega)) (by omega))
  have hRow0 : (laidAt agent (door key shown paid) Door.start 0).row = key :=
    (laidAt_row agent (door key shown paid) Door.start 0).trans opens
  have hStep1 := ctrlInEnv_step BetaBand.grid 100 1 PostRewardEnv.ofQuiet hAdm0
    (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 1)) hEnv0
    (laidAt agent (door key shown paid) Door.start 1).features (fits 1 (by omega))
    (laidAt agent (door key shown paid) Door.start 1).row .one (by decide)
    (by rw [one_value]; norm_num)
  have hEnv1 : CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1)
      (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 2)) :=
    hCtrl2 ▸ hStep1.1
  have hW2Eq : ∀ row idx,
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 2)).learners.get row).state.weights.get idx).value =
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 1)).learners.get row).state.transient.z.get idx).value := fun row idx =>
    first_reward_weights primitive perStep agent [] Quiet.initial ctrlQuiet_initial
      (door key shown paid) Door.start 1 (by rw [hColdClock]; omega) hSilent0
      (by rw [hP1]; exact pays) hFitsBefore1 row idx
  have hW2NN : ∀ row idx,
      0 ≤ numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 2)).learners.get row).state.weights.get idx).value := fun row idx => by
    rw [hW2Eq row idx]
    exact ((hQ1.rows row).slots idx).zLow
  have hW2KeyOn0 : ∀ idx ∈ (laidAt agent (door key shown paid) Door.start 0).features.indices,
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 2)).learners.get key).state.weights.get idx).value = numerical32 stepWord := by
    intro idx hIdx
    have hZ1 := hStep0Ex.2.1 idx hIdx
    rw [hRow0] at hZ1
    rw [hW2Eq key idx, hCtrl1, hRow0, hZ1]
  have hW2LeStep : ∀ row idx,
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 2)).learners.get row).state.weights.get idx).value ≤ numerical32 stepWord := by
    intro row idx
    rw [hW2Eq row idx, hCtrl1]
    by_cases hIn : row = (laidAt agent (door key shown paid) Door.start 0).row ∧
        idx ∈ (laidAt agent (door key shown paid) Door.start 0).features.indices
    · rw [hIn.1, hStep0Ex.2.1 idx hIn.2]
    · rw [(hStep0Ex.2.2 row idx hIn).1, zero_value]
      exact step_nonneg
  have hStep2Choice := cold_postReward1_step2_choice primitive perStep declared
    (door key shown paid) Door.start (by omega) (by rw [hP0]; exact silent)
    (by rw [hP1]; exact pays) (le_trans (fits 0 (by omega)) (by omega))
    (le_trans (fits 1 (by omega)) (by omega)) (le_trans (fits 2 (by omega)) (by omega))
    hWin02 hUnserved2 hCalm2
  have hAct2 : Kernel.actionAt (door key shown paid) (executedAgent agent) Door.start 2 = key :=
    hStep2Choice.1.trans opens
  have hExp3 := hStep2Choice.2
  have hP3 : Kernel.perceptAt (door key shown paid) (executedAgent agent) Door.start 3 = paid := by
    change (door key shown paid).percept
      (Kernel.stateAt (door key shown paid) (executedAgent agent) Door.start 3) = paid
    rw [hSt3, hAct2, decide_eq_true rfl]; rfl
  have hCtrl3 : controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
      Door.start 3) =
      ((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 2)).step
        (laidAt agent (door key shown paid) Door.start 2).features
        (laidAt agent (door key shown paid) Door.start 2).row .zero).1 := by
    have hEq := agent_young_step primitive perStep agent (door key shown paid) Door.start 2
      (by rw [hColdClock]; omega)
    rw [hP2, silent] at hEq; exact hEq
  have hStep2 := ctrlInEnv_step BetaBand.door 100 0
    (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1) (admissible_grid_to_door hAdm1)
    (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 2))
    (ctrlInEnv_grid_to_door hEnv1)
    (laidAt agent (door key shown paid) Door.start 2).features (fits 2 (by omega))
    (laidAt agent (door key shown paid) Door.start 2).row .zero (by decide)
    (by rw [zero_value]; norm_num)
  have hEnv2 : CtrlInEnv BetaBand.grid
      ((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0)
      (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 3)) :=
    hCtrl3 ▸ ctrlInEnv_door_to_grid hStep2.1
  have hRow2Eq : (laidAt agent (door key shown paid) Door.start 2).row = key :=
    (laidAt_row agent (door key shown paid) Door.start 2).trans hAct2
  have hVOld2Zero : (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
      Door.start 2)).vOld.isZero = true := by
    rw [hCtrl2, (controllerStep_pointwise _ hQ1.restart _ _ _).1]
    exact ctrlQuiet_predict hQ1 _ _
  set c2 := controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 2)
  set feat2 := (laidAt agent (door key shown paid) Door.start 2).features
  set act2 := (laidAt agent (door key shown paid) Door.start 2).row
  set v2 := (c2.predictAll feat2).get act2
  set delta2 := (Binary32.zero.add (ctrlCfg.rule.gamma.mul v2)).sub c2.vOld
  have hStepBds : 5 / 100000 ≤ numerical32 stepWord ∧
      numerical32 stepWord ≤ 50001 / 1000000000 := by
    rw [step_value]; constructor <;> norm_num
  have hV2Bounds : Small v2 ∧ 0 ≤ numerical32 v2 ∧ numerical32 v2 ≤ 51 / 10000 := by
    change Small ((c2.predictAll feat2).get act2) ∧
      0 ≤ numerical32 ((c2.predictAll feat2).get act2) ∧
      numerical32 ((c2.predictAll feat2).get act2) ≤ 51 / 10000
    rw [Controller.predictAll_def, get_map_vec]
    have hL2 : (feat2.indices.length : ℚ) ≤ 100 := by exact_mod_cast fits 2 (by omega)
    have hL2NN : (0 : ℚ) ≤ (feat2.indices.length : ℚ) := Nat.cast_nonneg _
    have hP := linearPrediction_ge_of_nonneg (c2.learners.get act2).state feat2
      (numerical32 stepWord) step_nonneg (fun i _ => hW2NN act2 i)
      (fun i _ => hW2LeStep act2 i)
      (by unfold ulpHalf; norm_num; nlinarith only [hL2, hL2NN, hStepBds.2])
    have hU := linearPrediction_upper_of_bound (c2.learners.get act2).state feat2
      (numerical32 stepWord) (numerical32 stepWord) step_nonneg
      (fun i _ => by rw [abs_of_nonneg (hW2NN act2 i)]; exact hW2LeStep act2 i)
      (fun i _ => hW2LeStep act2 i) 0 (by omega)
      (by unfold ulpHalf; norm_num; nlinarith only [hL2, hL2NN, hStepBds.2])
    have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
    refine ⟨hP.1, hP.2.1, ?_⟩
    nlinarith only [hU, hL2, hL2NN, hStepBds.2, hU0]
  have hGammaSm : Small ctrlCfg.rule.gamma := ⟨ctrlCfg_gamma_bounds.1, by
    rw [abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1])]
    linarith [ctrlCfg_gamma_bounds.2.2]⟩
  have hGV2 := binary32_mul_strict_error ctrlCfg.rule.gamma v2 ctrlCfg_gamma_bounds.1 hV2Bounds.1.1
    0 (by omega) (by
      rw [abs_mul, abs_of_nonneg (by linarith [ctrlCfg_gamma_bounds.2.1]),
        abs_of_nonneg hV2Bounds.2.1]
      nlinarith only [ctrlCfg_gamma_bounds.2.2, hV2Bounds.2.1, hV2Bounds.2.2])
  have hGV2NN : 0 ≤ numerical32 (ctrlCfg.rule.gamma.mul v2) :=
    mul_nonneg' hGammaSm hV2Bounds.1 (by linarith [ctrlCfg_gamma_bounds.2.1]) hV2Bounds.2.1
  have hGV2Hi : numerical32 (ctrlCfg.rule.gamma.mul v2) ≤ 6 / 1000 := by
    have hHi := (abs_le.mp hGV2.2).2
    have hErr : (2 : ℚ) ^ (max ((0 : Int) - 24) (-149)) / 2 ≤ 3 / 100000000 := by norm_num
    have hG1 : 0 ≤ numerical32 ctrlCfg.rule.gamma := by linarith only [ctrlCfg_gamma_bounds.2.1]
    have hG2 := ctrlCfg_gamma_bounds.2.2
    nlinarith only [hHi, hErr, hG1, hG2, hV2Bounds.2.1, hV2Bounds.2.2]
  have hGV2Sm : Small (ctrlCfg.rule.gamma.mul v2) :=
    ⟨hGV2.1, by rw [abs_of_nonneg hGV2NN]; linarith only [hGV2Hi]⟩
  have hAdd2 := zero_add_small_eq _ hGV2Sm
  have hDelta2 := sub_zero_small_eq _ _ hAdd2.1 (zero_finite hVOld2Zero) (zero_reads hVOld2Zero)
  have hDelta2NN : 0 ≤ numerical32 delta2 := by
    change 0 ≤ numerical32 ((Binary32.zero.add (ctrlCfg.rule.gamma.mul v2)).sub c2.vOld)
    rw [hDelta2.2, hAdd2.2]; exact hGV2NN
  have hDelta2Hi : numerical32 delta2 ≤ 6 / 1000 := by
    change numerical32 ((Binary32.zero.add (ctrlCfg.rule.gamma.mul v2)).sub c2.vOld) ≤ 6 / 1000
    rw [hDelta2.2, hAdd2.2]; exact hGV2Hi
  have hEnv1Bds := door_env1_bounds
  have hVD2Bd : |numerical32 c2.vDelta| ≤ 54 / 1000 := le_trans hEnv1.vDeltaBd hEnv1Bds.2
  have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
  have hW3KeyGe : ∀ idx,
      numerical32 ((c2.learners.get key).state.weights.get idx).value - 318 / 100000000 ≤
        numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
          Door.start 3)).learners.get key).state.weights.get idx).value := by
    intro idx
    have hS2 := hEnv1.slots key idx
    have hZ2Lo : 0 ≤ numerical32 ((c2.learners.get key).state.transient.z.get idx).value :=
      hS2.zLo
    have hZ2Hi : numerical32 ((c2.learners.get key).state.transient.z.get idx).value ≤
        53 / 100000 := hS2.zHi
    have hZD2Lo : 0 ≤ numerical32 ((c2.learners.get key).state.transient.zDelta.get idx).value :=
      hS2.zDeltaLo
    have hZD2Hi : numerical32 ((c2.learners.get key).state.transient.zDelta.get idx).value ≤
        565 / 10000000 := hS2.zDeltaHi
    have hP1 : |numerical32 delta2 *
        numerical32 ((c2.learners.get key).state.transient.z.get idx).value| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hDelta2NN hZ2Lo)]
      nlinarith only [hDelta2NN, hDelta2Hi, hZ2Lo, hZ2Hi]
    have hP2Bd : |numerical32 ((c2.learners.get key).state.transient.zDelta.get idx).value *
        numerical32 c2.vDelta| ≤ 306 / 100000000 := by
      rw [abs_mul, abs_of_nonneg hZD2Lo]
      nlinarith only [hZD2Lo, hZD2Hi, hVD2Bd, abs_nonneg (numerical32 c2.vDelta)]
    have hEx : |exactWeightDelta (numerical32 delta2)
          (numerical32 ((c2.learners.get key).state.transient.z.get idx).value)
          (numerical32 ((c2.learners.get key).state.transient.zDelta.get idx).value)
          (numerical32 c2.vDelta)| + 4 * ulpHalf 0 < 1 / 2 := by
      unfold exactWeightDelta
      have hT := abs_sub
        (numerical32 delta2 * numerical32 ((c2.learners.get key).state.transient.z.get idx).value)
        (numerical32 ((c2.learners.get key).state.transient.zDelta.get idx).value *
          numerical32 c2.vDelta)
      rw [abs_of_nonneg (mul_nonneg hDelta2NN hZ2Lo)] at hT
      nlinarith only [hT, hDelta2NN, hDelta2Hi, hZ2Lo, hZ2Hi, hP2Bd, hU0]
    have hW2Bd : |numerical32 ((c2.learners.get key).state.weights.get idx).value| ≤
        (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).wMax := hS2.wBd
    have hApp := controllerStep_weight_approx_0 c2 hEnv1.restart feat2 act2 key .zero idx
      hDelta2.1.1 hEnv1.vDeltaFin (by linarith only [hW2Bd, hEnv1Bds.1]) hS2.zFin
      hS2.zDeltaFin hP1 (by linarith only [hP2Bd]) hEx
    have hLo := (abs_le.mp hApp).1
    have hP2S := abs_le.mp hP2Bd
    rw [hCtrl3]
    unfold exactWeightDelta at hLo
    nlinarith only [hLo, hDelta2NN, hZ2Lo, hP2S.2, hU0]
  have hDorm1 : ∀ other, other ≠ key → ∀ idx,
      idx ∉ ((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 1)).learners.get other).state.transient.eligible ∧
      (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 1)).learners.get other).state.weights.get idx).value.isZero = true := by
    intro other hNe idx
    rw [hCtrl1]
    have hNot : ¬(other = (laidAt agent (door key shown paid) Door.start 0).row ∧
        idx ∈ (laidAt agent (door key shown paid) Door.start 0).features.indices) := fun h =>
      hNe (h.1.trans hRow0)
    exact ⟨(hStep0Ex.2.2 other idx hNot).2, hStep0Ex.1 other idx⟩
  have hOtherStep1 : ∀ other, other ≠ key →
      (∀ idx, ((c2.learners.get other).state.weights.get idx).value.isZero = true) ∧
      (∀ idx, numerical32 ((c2.learners.get other).state.transient.z.get idx).value ≤
        565 / 10000000) := by
    intro other hNe
    have hD := controllerStep_dormant_row BetaBand.grid 100 1 PostRewardEnv.ofQuiet hAdm0
      (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 1)) hEnv0
      (laidAt agent (door key shown paid) Door.start 1).features (fits 1 (by omega))
      (laidAt agent (door key shown paid) Door.start 1).row other .one (hDorm1 other hNe)
    exact ⟨fun i => hCtrl2 ▸ hD.1 i, fun i => hCtrl2 ▸ hD.2.2.1 i⟩
  have hW3OtherLe : ∀ other, other ≠ key → ∀ idx,
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 3)).learners.get other).state.weights.get idx).value ≤ 4 / 1000000 := by
    intro other hNe idx
    have hW2O0 : numerical32 ((c2.learners.get other).state.weights.get idx).value = 0 :=
      zero_reads ((hOtherStep1 other hNe).1 idx)
    have hS2 := hEnv1.slots other idx
    have hZ2Lo : 0 ≤ numerical32 ((c2.learners.get other).state.transient.z.get idx).value :=
      hS2.zLo
    have hZ2Hi : numerical32 ((c2.learners.get other).state.transient.z.get idx).value ≤
        565 / 10000000 := (hOtherStep1 other hNe).2 idx
    have hZD2Lo : 0 ≤ numerical32 ((c2.learners.get other).state.transient.zDelta.get idx).value :=
      hS2.zDeltaLo
    have hZD2Hi : numerical32 ((c2.learners.get other).state.transient.zDelta.get idx).value ≤
        565 / 10000000 := hS2.zDeltaHi
    have hP1 : |numerical32 delta2 *
        numerical32 ((c2.learners.get other).state.transient.z.get idx).value| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hDelta2NN hZ2Lo)]
      nlinarith only [hDelta2NN, hDelta2Hi, hZ2Lo, hZ2Hi]
    have hP2Bd : |numerical32 ((c2.learners.get other).state.transient.zDelta.get idx).value *
        numerical32 c2.vDelta| ≤ 306 / 100000000 := by
      rw [abs_mul, abs_of_nonneg hZD2Lo]
      nlinarith only [hZD2Lo, hZD2Hi, hVD2Bd, abs_nonneg (numerical32 c2.vDelta)]
    have hEx : |exactWeightDelta (numerical32 delta2)
          (numerical32 ((c2.learners.get other).state.transient.z.get idx).value)
          (numerical32 ((c2.learners.get other).state.transient.zDelta.get idx).value)
          (numerical32 c2.vDelta)| + 4 * ulpHalf 0 < 1 / 2 := by
      unfold exactWeightDelta
      have hT := abs_sub
        (numerical32 delta2 *
          numerical32 ((c2.learners.get other).state.transient.z.get idx).value)
        (numerical32 ((c2.learners.get other).state.transient.zDelta.get idx).value *
          numerical32 c2.vDelta)
      rw [abs_of_nonneg (mul_nonneg hDelta2NN hZ2Lo)] at hT
      nlinarith only [hT, hDelta2NN, hDelta2Hi, hZ2Lo, hZ2Hi, hP2Bd, hU0]
    have hApp := controllerStep_weight_approx_0 c2 hEnv1.restart feat2 act2 other .zero idx
      hDelta2.1.1 hEnv1.vDeltaFin (by rw [hW2O0, abs_zero]; norm_num) hS2.zFin
      hS2.zDeltaFin hP1 (by linarith only [hP2Bd]) hEx
    have hHi := (abs_le.mp hApp).2
    have hP2S := abs_le.mp hP2Bd
    rw [hCtrl3]
    unfold exactWeightDelta at hHi
    rw [hW2O0, zero_add] at hHi
    nlinarith only [hHi, hDelta2NN, hDelta2Hi, hZ2Lo, hZ2Hi, hP2S.1, hU0]
  have hZ3OtherLe : ∀ other, other ≠ key → ∀ idx,
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 3)).learners.get other).state.transient.z.get idx).value ≤ 504 / 10000000 := by
    intro other hNe idx
    have hS2 := hEnv1.slots other idx
    have hDec := controllerStep_other_z_decay c2 hEnv1.restart feat2 act2 other
      (fun h => hNe (h.symm.trans hRow2Eq)) .zero idx (565 / 10000000) (by norm_num)
      (by norm_num) hS2.zFin hS2.zLo ((hOtherStep1 other hNe).2 idx)
    rw [hCtrl3]
    linarith only [hDec, hU0]
  have hZD3Other : ∀ other, other ≠ key → ∀ idx,
      (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 3)).learners.get other).state.transient.zDelta.get idx).value = .zero := by
    intro other hNe idx
    rw [hCtrl3]
    exact controllerStep_zDelta_zero_of_unlaid c2 hEnv1.restart feat2 act2 .zero other idx
      (fun h => hNe (h.1.symm.trans hRow2Eq))
  refine ⟨hP0, hSt4, hAct2, hP3, hExp3, hEnv1, hEnv2, hW2KeyOn0, hW2NN, hW3KeyGe,
    hW3OtherLe, hZ3OtherLe, hZD3Other, ?_⟩
  intro idx hIdx2
  have hFresh := hStep2.2.2.2.2.2 idx hIdx2
  rw [← hCtrl3, hRow2Eq] at hFresh
  exact hFresh

private theorem door_step3_weights {dim : Dimension} {actions : Nat}
    (c3 : Features.Controller ctrlCfg dim actions)
    (feat2 feat3 : SwiftTd.ActiveSet dim) (act3 key : Features.Action actions)
    (hEnv2 : CtrlInEnv BetaBand.grid
      ((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0) c3)
    (hLen3 : feat3.indices.length ≤ 100)
    (hW3KeyLo : ∀ idx, -318 / 100000000 ≤
      numerical32 ((c3.learners.get key).state.weights.get idx).value)
    (hW3OtherLe : ∀ other, other ≠ key → ∀ idx,
      numerical32 ((c3.learners.get other).state.weights.get idx).value ≤ 4 / 1000000)
    (hZ3OtherLe : ∀ other, other ≠ key → ∀ idx,
      numerical32 ((c3.learners.get other).state.transient.z.get idx).value ≤ 504 / 10000000)
    (hZD3Other : ∀ other, other ≠ key → ∀ idx,
      ((c3.learners.get other).state.transient.zDelta.get idx).value = .zero)
    (hFreshAll : ∀ idx ∈ feat2.indices,
      39 / 1000000 ≤ numerical32 ((c3.learners.get key).state.transient.z.get idx).value ∧
        idx ∈ (c3.learners.get key).state.transient.eligible) :
    let c4 := (c3.step feat3 act3 .one).1
    CtrlInEnv BetaBand.grid
        (((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0).next
          BetaBand.grid 100 1) c4 ∧
      (∀ idx ∈ feat2.indices,
        numerical32 ((c3.learners.get key).state.weights.get idx).value + 335 / 10000000 ≤
          numerical32 ((c4.learners.get key).state.weights.get idx).value) ∧
      (∀ idx, -4 / 1000000 ≤ numerical32 ((c4.learners.get key).state.weights.get idx).value) ∧
      (∀ other, other ≠ key → ∀ idx,
        numerical32 ((c4.learners.get other).state.weights.get idx).value ≤ 62 / 1000000) := by
  dsimp only
  obtain ⟨_, _, hAdm2, _, _⟩ := postReward_admissible_door_100
  have hStep3 := ctrlInEnv_step BetaBand.grid 100 1
    ((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0) hAdm2
    c3 hEnv2 feat3 hLen3 act3 .one (by decide) (by rw [one_value]; norm_num)
  set env2 := (PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0
  have hEnv2Bds : env2.wMax ≤ 6 / 10000 ∧ env2.vBound 100 ≤ 6 / 100 ∧
      env2.vOldMax ≤ 6 / 100 ∧ env2.vDeltaMax ≤ 4 / 1000 := door_env2_bounds
  set delta3 := (Binary32.one.add (ctrlCfg.rule.gamma.mul
    ((c3.predictAll feat3).get act3))).sub c3.vOld
  have hV3Bd : |numerical32 ((c3.predictAll feat3).get act3)| ≤ 6 / 100 := by
    rw [Controller.predictAll_def, get_map_vec]
    have hL : (feat3.indices.length : ℚ) ≤ 100 := by exact_mod_cast hLen3
    have hLe : (feat3.indices.length : ℚ) * (env2.wMax + ulpHalf 6) ≤ env2.vBound 100 :=
      mul_le_mul_of_nonneg_right hL (by linarith only [hAdm2.nonnegW, ulpHalf_nonneg 6])
    have hA := linearPrediction_approx (c3.learners.get act3).state feat3 env2.wMax hAdm2.nonnegW
      (fun idx _ => (hEnv2.slots act3 idx).wBd) 6 (by omega)
      (by norm_num; linarith only [hLe, hEnv2Bds.2.1])
    linarith only [hA.2.2, hLe, hEnv2Bds.2.1]
  have hDelta3Bounds : 87 / 100 ≤ numerical32 delta3 ∧ numerical32 delta3 ≤ 113 / 100 := by
    have hErr := abs_le.mp hStep3.2.2.2.1
    rw [one_value] at hErr
    have hV3S := abs_le.mp hV3Bd
    have hVO3S := abs_le.mp (le_trans hEnv2.vOldBd hEnv2Bds.2.2.1)
    have hG1 := ctrlCfg_gamma_bounds.2.1
    have hG2 := ctrlCfg_gamma_bounds.2.2
    have hU6 : ulpHalf 6 ≤ 2 / 1000000 := by unfold ulpHalf; norm_num
    constructor
    · nlinarith only [hErr.1, hV3S.1, hV3S.2, hVO3S.2, hG1, hG2, hU6]
    · nlinarith only [hErr.2, hV3S.1, hV3S.2, hVO3S.1, hG1, hG2, hU6]
  have hDelta3Fin : delta3.Finite := hStep3.2.2.1
  have hVD3Bd : |numerical32 c3.vDelta| ≤ 4 / 1000 := le_trans hEnv2.vDeltaBd hEnv2Bds.2.2.2
  have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
  have hGain : ∀ idx ∈ feat2.indices,
      numerical32 ((c3.learners.get key).state.weights.get idx).value + 335 / 10000000 ≤
        numerical32 (((c3.step feat3 act3 .one).1.learners.get key).state.weights.get
          idx).value := by
    intro idx hIdx2
    have hFresh := hFreshAll idx hIdx2
    have hS3 := hEnv2.slots key idx
    have hPw3 := controllerStep_pointwise c3 hEnv2.restart feat3 act3 .one
    rw [(hPw3.2.2.2 key).2.2.2 idx hFresh.2]
    exact door_step3_slot_gain_door (c3.learners.get key).state idx delta3 c3.vDelta
      hDelta3Fin hDelta3Bounds.1 hDelta3Bounds.2 hEnv2.vDeltaFin
      hVD3Bd (le_trans hS3.wBd hEnv2Bds.1)
      hS3.zFin hFresh.1 hS3.zHi hS3.zDeltaFin hS3.zDeltaLo hS3.zDeltaHi
  have hW4KeyLo : ∀ idx,
      -4 / 1000000 ≤ numerical32 (((c3.step feat3 act3 .one).1.learners.get key).state.weights.get
        idx).value := by
    intro idx
    have hS3 := hEnv2.slots key idx
    have hW3Bd : |numerical32 ((c3.learners.get key).state.weights.get idx).value| ≤ env2.wMax :=
      hS3.wBd
    have hZ3Lo : 0 ≤ numerical32 ((c3.learners.get key).state.transient.z.get idx).value :=
      hS3.zLo
    have hZ3Hi : numerical32 ((c3.learners.get key).state.transient.z.get idx).value ≤
        53 / 100000 := hS3.zHi
    have hZD3Lo : 0 ≤ numerical32 ((c3.learners.get key).state.transient.zDelta.get idx).value :=
      hS3.zDeltaLo
    have hZD3Hi : numerical32 ((c3.learners.get key).state.transient.zDelta.get idx).value ≤
        565 / 10000000 := hS3.zDeltaHi
    have hP1 : |numerical32 delta3 *
        numerical32 ((c3.learners.get key).state.transient.z.get idx).value| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith only [hDelta3Bounds.1]) hZ3Lo)]
      nlinarith only [hDelta3Bounds.1, hDelta3Bounds.2, hZ3Lo, hZ3Hi]
    have hP2Bd : |numerical32 ((c3.learners.get key).state.transient.zDelta.get idx).value *
        numerical32 c3.vDelta| ≤ 23 / 100000000 := by
      rw [abs_mul, abs_of_nonneg hZD3Lo]
      nlinarith only [hZD3Lo, hZD3Hi, hVD3Bd, abs_nonneg (numerical32 c3.vDelta)]
    have hEx : |exactWeightDelta (numerical32 delta3)
          (numerical32 ((c3.learners.get key).state.transient.z.get idx).value)
          (numerical32 ((c3.learners.get key).state.transient.zDelta.get idx).value)
          (numerical32 c3.vDelta)| + 4 * ulpHalf 0 < 1 / 2 := by
      unfold exactWeightDelta
      have hT := abs_sub
        (numerical32 delta3 * numerical32 ((c3.learners.get key).state.transient.z.get idx).value)
        (numerical32 ((c3.learners.get key).state.transient.zDelta.get idx).value *
          numerical32 c3.vDelta)
      rw [abs_of_nonneg (mul_nonneg (by linarith only [hDelta3Bounds.1]) hZ3Lo)] at hT
      nlinarith only [hT, hDelta3Bounds.1, hDelta3Bounds.2, hZ3Lo, hZ3Hi, hP2Bd, hU0]
    have hApp := controllerStep_weight_approx_0 c3 hEnv2.restart feat3 act3 key .one idx
      hDelta3Fin hEnv2.vDeltaFin (by linarith only [hW3Bd, hEnv2Bds.1]) hS3.zFin
      hS3.zDeltaFin hP1 (by linarith only [hP2Bd]) hEx
    have hLo := (abs_le.mp hApp).1
    have hP2S := abs_le.mp hP2Bd
    unfold exactWeightDelta at hLo
    nlinarith only [hLo, hW3KeyLo idx, hDelta3Bounds.1, hZ3Lo, hP2S.2, hU0]
  have hW4OtherLe : ∀ other, other ≠ key → ∀ idx,
      numerical32 (((c3.step feat3 act3 .one).1.learners.get other).state.weights.get
        idx).value ≤ 62 / 1000000 := by
    intro other hNe idx
    have hS3 := hEnv2.slots other idx
    have hW3Bd : |numerical32 ((c3.learners.get other).state.weights.get idx).value| ≤ env2.wMax :=
      hS3.wBd
    have hZ3Lo : 0 ≤ numerical32 ((c3.learners.get other).state.transient.z.get idx).value :=
      hS3.zLo
    have hZ3Hi := hZ3OtherLe other hNe idx
    have hZD0 := hZD3Other other hNe idx
    have hP1 : |numerical32 delta3 *
        numerical32 ((c3.learners.get other).state.transient.z.get idx).value| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith only [hDelta3Bounds.1]) hZ3Lo)]
      nlinarith only [hDelta3Bounds.1, hDelta3Bounds.2, hZ3Lo, hZ3Hi]
    have hP2 : |numerical32 ((c3.learners.get other).state.transient.zDelta.get idx).value *
        numerical32 c3.vDelta| < 1 := by
      rw [hZD0, zero_value, zero_mul, abs_zero]; norm_num
    have hEx : |exactWeightDelta (numerical32 delta3)
          (numerical32 ((c3.learners.get other).state.transient.z.get idx).value)
          (numerical32 ((c3.learners.get other).state.transient.zDelta.get idx).value)
          (numerical32 c3.vDelta)| + 4 * ulpHalf 0 < 1 / 2 := by
      unfold exactWeightDelta
      rw [hZD0, zero_value, zero_mul, sub_zero,
        abs_of_nonneg (mul_nonneg (by linarith only [hDelta3Bounds.1]) hZ3Lo)]
      nlinarith only [hDelta3Bounds.1, hDelta3Bounds.2, hZ3Lo, hZ3Hi, hU0]
    have hApp := controllerStep_weight_approx_0 c3 hEnv2.restart feat3 act3 other .one idx
      hDelta3Fin hEnv2.vDeltaFin (by linarith only [hW3Bd, hEnv2Bds.1]) hS3.zFin
      hS3.zDeltaFin hP1 hP2 hEx
    have hHi := (abs_le.mp hApp).2
    unfold exactWeightDelta at hHi
    rw [hZD0, zero_value, zero_mul, sub_zero] at hHi
    nlinarith only [hHi, hW3OtherLe other hNe idx, hDelta3Bounds.1, hDelta3Bounds.2,
      hZ3Lo, hZ3Hi, hU0]
  exact ⟨hStep3.1, hGain, hW4KeyLo, hW4OtherLe⟩

theorem door_multiVisit_acquisition {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false) (perStep : profile.credit = .perStep)
    (declared : profile.rate = .declared)
    (key : Kernel.Act interface) (shown paid : Percept interface)
    (silent : shown.reward = .zero) (pays : paid.reward = .one)
    (young : 5 ≤ config.tester.maturity)
    (opens : Kernel.actionAt (door key shown paid)
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      Door.start 0 = key)
    (fits : ∀ t, t ≤ 4 →
      (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start t).features.indices.length ≤ 100)
    (hWin02 : ∃ slot,
      slot ∈ (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start 0).features.indices ∧
      slot ∈ (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start 2).features.indices)
    (hOverlap4 :
      4 * (laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start 4).features.indices.length + 1 <
      5 * ((laidAt (Agent.initial interface profile config .discounted dimension planning)
        (door key shown paid) Door.start 4).features.indices.countP fun idx =>
          decide (idx ∈ (laidAt (Agent.initial interface profile config .discounted dimension
              planning) (door key shown paid) Door.start 0).features.indices ∧
            idx ∈ (laidAt (Agent.initial interface profile config .discounted dimension
              planning) (door key shown paid) Door.start 2).features.indices)))
    (hUnserved2 : (explorerOf (Kernel.memoryAt (door key shown paid)
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      Door.start 2).control).run.bind ExploratoryRun.serve = none)
    (hCalm2 : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt (door key shown paid)
        (executedAgent (Agent.initial interface profile config .discounted dimension planning))
        Door.start 2).control).rng).1 = none)
    (hUnserved4 : (explorerOf (Kernel.memoryAt (door key shown paid)
      (executedAgent (Agent.initial interface profile config .discounted dimension planning))
      Door.start 4).control).run.bind ExploratoryRun.serve = none)
    (hCalm4 : (beginExploration interface.actions declaredRate
      (explorerOf (Kernel.memoryAt (door key shown paid)
        (executedAgent (Agent.initial interface profile config .discounted dimension planning))
        Door.start 4).control).rng).1 = none) :
    let agent := Agent.initial interface profile config .discounted dimension planning
    let world := door key shown paid
    Kernel.actionAt world (executedAgent agent) Door.start 2 = key ∧
      Kernel.perceptAt world (executedAgent agent) Door.start 3 = paid ∧
      (∀ idx ∈ (laidAt agent world Door.start 0).features.indices,
        idx ∈ (laidAt agent world Door.start 2).features.indices →
        numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
            2)).learners.get key).state.weights.get idx).value + 3 / 100000 ≤
          numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
            4)).learners.get key).state.weights.get idx).value) ∧
      Kernel.actionAt world (executedAgent agent) Door.start 4 = key ∧
      Kernel.perceptAt world (executedAgent agent) Door.start 5 = paid ∧
      CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.fold BetaBand.grid 100 [1, 0, 1, 0])
        (controlOf (Kernel.memoryAt world (executedAgent agent) Door.start 5)) := by
  dsimp only
  set agent := Agent.initial interface profile config .discounted dimension planning
  have hColdClock : agent.clock.toNat = 0 := rfl
  obtain ⟨_, hSt4, hAct2, hP3, _, _, hEnv2, hW2KeyOn0, hW2NN, hW3KeyGe, hW3OtherLe, hZ3OtherLe,
    hZD3Other, hFreshAll⟩ :=
    door_visits_0_to_3 primitive perStep declared key shown paid silent pays young opens fits
      hWin02 hUnserved2 hCalm2
  obtain ⟨_, _, _, hAdm3, _⟩ := postReward_admissible_door_100
  have hCtrl4 : controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
      Door.start 4) =
      ((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 3)).step
        (laidAt agent (door key shown paid) Door.start 3).features
        (laidAt agent (door key shown paid) Door.start 3).row .one).1 := by
    have hEq := agent_young_step primitive perStep agent (door key shown paid) Door.start 3
      (by rw [hColdClock]; omega)
    rw [hP3, pays] at hEq
    exact hEq
  have hStep3W := door_step3_weights
    (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 3))
    (laidAt agent (door key shown paid) Door.start 2).features
    (laidAt agent (door key shown paid) Door.start 3).features
    (laidAt agent (door key shown paid) Door.start 3).row key
    hEnv2 (fits 3 (by omega))
    (fun idx => by linarith only [hW2NN key idx, hW3KeyGe idx])
    hW3OtherLe hZ3OtherLe hZD3Other hFreshAll
  have hEnv3 : CtrlInEnv BetaBand.grid
      (((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0).next
        BetaBand.grid 100 1)
      (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 4)) :=
    hCtrl4 ▸ hStep3W.1
  have hW4Gain : ∀ idx ∈ (laidAt agent (door key shown paid) Door.start 0).features.indices,
      idx ∈ (laidAt agent (door key shown paid) Door.start 2).features.indices →
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 2)).learners.get key).state.weights.get idx).value + 3 / 100000 ≤
      numerical32 (((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
        Door.start 4)).learners.get key).state.weights.get idx).value := by
    intro idx _ hIn2
    have h1 := hW3KeyGe idx
    have h2 := hStep3W.2.1 idx hIn2
    rw [hCtrl4]
    linarith only [h1, h2]
  have hStepLo : 5 / 100000 ≤ numerical32 stepWord := by rw [step_value]; norm_num
  have hEnv3WCap : (((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100
      0).next BetaBand.grid 100 1).wMax ≤ 13 / 10000 := door_env3_wCap
  set c4 := controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 4)
  set f4 := (laidAt agent (door key shown paid) Door.start 4).features
  have hL4 : (f4.indices.length : ℚ) ≤ 100 := by exact_mod_cast fits 4 (by omega)
  have hL4NN : (0 : ℚ) ≤ (f4.indices.length : ℚ) := Nat.cast_nonneg _
  have hFit0 : (f4.indices.length : ℚ) * ((13 / 10000 : ℚ) + ulpHalf 0) < (2 : ℚ) ^ (0 : Int) := by
    unfold ulpHalf; norm_num; linarith only [hL4]
  have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
  have hPredKeyCap : |numerical32 ((c4.predictAll f4).get key)| ≤ 2 / 10 := by
    rw [Controller.predictAll_def, get_map_vec]
    have hA := linearPrediction_approx (c4.learners.get key).state f4 (13 / 10000) (by norm_num)
      (fun i _ => le_trans (hEnv3.slots key i).wBd hEnv3WCap) 0 (by omega) hFit0
    nlinarith only [hA.2.2, hL4, hL4NN, hU0]
  let p02 : FeatIdx dimension → Bool := fun idx =>
    decide (idx ∈ (laidAt agent (door key shown paid) Door.start 0).features.indices ∧
      idx ∈ (laidAt agent (door key shown paid) Door.start 2).features.indices)
  have hPredKeyLo :
      (f4.indices.countP p02 : ℚ) * (8 / 100000 : ℚ) +
          ((f4.indices.length - f4.indices.countP p02 : ℕ) : ℚ) * (-4 / 1000000 : ℚ) -
          (f4.indices.length : ℚ) * ulpHalf 0 ≤
        numerical32 ((c4.predictAll f4).get key) := by
    rw [Controller.predictAll_def, get_map_vec]
    exact linearPrediction_lower_of_counts (c4.learners.get key).state f4 p02
      (8 / 100000) (-4 / 1000000) (13 / 10000) (by norm_num)
      (fun i _ => le_trans (hEnv3.slots key i).wBd hEnv3WCap)
      (fun i _ hp => by
        obtain ⟨h0, h2⟩ := of_decide_eq_true hp
        have hEq := hW2KeyOn0 i h0
        have hG := hW4Gain i h0 h2
        linarith only [hStepLo, hEq, hG])
      (fun i _ => hCtrl4 ▸ hStep3W.2.2.1 i) 0 (by omega) hFit0
  have hAct4 : Kernel.actionAt (door key shown paid) (executedAgent agent) Door.start 4 = key := by
    apply agent_action_of_margin primitive declared agent (door key shown paid) Door.start 4 key 0
      (by omega) hUnserved4 hCalm4
    · have hS := abs_le.mp hPredKeyCap
      have hTieLo : 0 ≤ numerical32 tieWindow := by
        change 0 ≤ (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int); norm_num
      have hTieHi := tieWindow_le
      rw [abs_lt]; norm_num
      constructor <;> linarith only [hS.1, hS.2, hTieLo, hTieHi]
    · intro other hNe
      have hPredOther : numerical32 ((c4.predictAll f4).get other) ≤
          (f4.indices.length : ℚ) * ((62 / 1000000 : ℚ) + ulpHalf 0) := by
        rw [Controller.predictAll_def, get_map_vec]
        exact linearPrediction_upper_of_bound (c4.learners.get other).state f4 (62 / 1000000)
          (13 / 10000) (by norm_num) (fun i _ => le_trans (hEnv3.slots other i).wBd hEnv3WCap)
          (fun i _ => hCtrl4 ▸ hStep3W.2.2.2 other hNe i) 0 (by omega) hFit0
      have hCntLe : f4.indices.countP p02 ≤ f4.indices.length := List.countP_le_length
      have hSubCast : ((f4.indices.length - f4.indices.countP p02 : ℕ) : ℚ) =
          (f4.indices.length : ℚ) - (f4.indices.countP p02 : ℚ) :=
        Nat.cast_sub hCntLe
      have hOvQ : (4 : ℚ) * (f4.indices.length : ℚ) + 2 ≤ 5 * (f4.indices.countP p02 : ℚ) := by
        have hOvN : 4 * f4.indices.length + 2 ≤ 5 * f4.indices.countP p02 := by
          change 4 * f4.indices.length + 1 < 5 * f4.indices.countP p02 at hOverlap4
          omega
        exact_mod_cast hOvN
      have hTieHi := tieWindow_le
      rw [hSubCast] at hPredKeyLo
      nlinarith only [hPredKeyLo, hPredOther, hOvQ, hL4, hL4NN, hU0, hTieHi]
  obtain ⟨hP4, hSt5, _⟩ := door_visit key shown paid (executedAgent agent) 4 hSt4
  have hP5 : Kernel.perceptAt (door key shown paid) (executedAgent agent) Door.start 5 = paid := by
    change (door key shown paid).percept
      (Kernel.stateAt (door key shown paid) (executedAgent agent) Door.start 5) = paid
    rw [hSt5, hAct4, decide_eq_true rfl]; rfl
  have hCtrl5 : controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent)
      Door.start 5) =
      ((controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 4)).step
        (laidAt agent (door key shown paid) Door.start 4).features
        (laidAt agent (door key shown paid) Door.start 4).row .zero).1 := by
    have hEq := agent_young_step primitive perStep agent (door key shown paid) Door.start 4
      (by rw [hColdClock]; omega)
    rw [hP4, silent] at hEq
    exact hEq
  have hStep4 := ctrlInEnv_step BetaBand.grid 100 0
    (((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0).next
      BetaBand.grid 100 1) hAdm3
    (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 4)) hEnv3
    (laidAt agent (door key shown paid) Door.start 4).features (fits 4 (by omega))
    (laidAt agent (door key shown paid) Door.start 4).row .zero (by decide)
    (by rw [zero_value]; norm_num)
  have hEnv4 : CtrlInEnv BetaBand.grid
      (PostRewardEnv.ofQuiet.fold BetaBand.grid 100 [1, 0, 1, 0])
      (controlOf (Kernel.memoryAt (door key shown paid) (executedAgent agent) Door.start 5)) := by
    rw [postRewardEnv_fold_four]
    exact hCtrl5 ▸ hStep4.1
  exact ⟨hAct2, hP3, hW4Gain, hAct4, hP5, hEnv4⟩

def doorWitnessInterface : Interface where
  symbols := ⟨1, by decide, by decide⟩
  signals := []
  actions := ⟨2, by decide⟩
  words := 16
  feedback := 0x50
  timing := .synchronized

def doorWitnessProfile : FeatureProfile :=
  ⟨.primitiveOnly, .perStep, .declared, .learned⟩

def doorWitnessConfig : Features.Config :=
  ⟨1, 8, by decide, ⟨1, by decide, by decide⟩, declaredTester⟩

def doorWitnessDim : Dimension :=
  ⟨Acorn.FeatureConstants.defaultWeightSpace, by decide, ⟨14, rfl⟩, by decide⟩

def doorWitnessWords : List SensorWord :=
  [⟨0x01, 0⟩, ⟨0x01, 1⟩, ⟨0x01, 2⟩, ⟨0x01, 3⟩, ⟨0x01, 4⟩, ⟨0x01, 5⟩, ⟨0x01, 6⟩, ⟨0x01, 7⟩]

def doorWitnessShown : Percept doorWitnessInterface where
  frame := {
    words := doorWitnessWords
    bounded := by decide
    clear := by decide
    symbols := Vector.replicate 1 0
    signals := .nil
    potentials := Vector.replicate Acorn.FeatureConstants.skillCount false
    achieved := false
  }
  reward := .zero

def doorWitnessPaid : Percept doorWitnessInterface :=
  { doorWitnessShown with reward := .one }

def doorWitnessKey : Kernel.Act doorWitnessInterface :=
  ⟨1, by decide⟩

private def doorWitnessExplorer : Explorer doorWitnessInterface.actions :=
  Explorer.cold doorWitnessInterface.actions 1

private def doorWitnessAfterByWord (explorer : Explorer doorWitnessInterface.actions) :
    ℕ → Explorer doorWitnessInterface.actions
  | 0 => explorer
  | time + 1 => (doorWitnessAfterByWord explorer time).byWord.2

private theorem doorWitness_after_eq_byWord (explorer : Explorer doorWitnessInterface.actions)
    (time : ℕ) : explorer.after time = doorWitnessAfterByWord explorer time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [Explorer.after, doorWitnessAfterByWord, ih, Explorer.step_eq]

private theorem doorWitness_explorer_facts :
    doorWitnessExplorer.actionAt 0 = doorWitnessKey ∧
      (doorWitnessExplorer.after 2).run.bind ExploratoryRun.serve = none ∧
      (beginExploration doorWitnessInterface.actions declaredRate
        (doorWitnessExplorer.after 2).rng).1 = none ∧
      (beginExploration doorWitnessInterface.actions declaredRate
        (beginExploration doorWitnessInterface.actions declaredRate
          (doorWitnessExplorer.after 2).rng).2.next.2).1 = none ∧
      (beginExploration doorWitnessInterface.actions declaredRate
        (beginExploration doorWitnessInterface.actions declaredRate
          (beginExploration doorWitnessInterface.actions declaredRate
            (doorWitnessExplorer.after 2).rng).2.next.2).2.next.2).1 = none := by
  have hA0 : doorWitnessExplorer.actionAt 0 = doorWitnessExplorer.byWord.1 := by
    simp only [Explorer.actionAt, Explorer.after, Explorer.step_eq]
  rw [hA0, doorWitness_after_eq_byWord]
  decide +kernel

private def doorWitnessHashes : List (FeatIdx doorWitnessDim) :=
  ((List.range 8).flatMap fun t => doorWitnessWords.map fun w =>
    FeatIdx.fromHash doorWitnessDim
      (Rng.hash3 ((1 : UInt64) ^^^ t.toUInt64) w.channel w.value)).eraseDups

private theorem doorWitness_hashes_ok :
    doorWitnessHashes.Nodup ∧ 60 ≤ doorWitnessHashes.length := by
  decide +kernel

private theorem doorWitness_hashes_in_step (planning : PlanningSelection) (t : ℕ)
    (slot : FeatIdx doorWitnessDim) (hSlot : slot ∈ doorWitnessHashes) :
    let agent := Agent.initial doorWitnessInterface doorWitnessProfile doorWitnessConfig
      .discounted doorWitnessDim planning
    let world := door doorWitnessKey doorWitnessShown doorWitnessPaid
    slot ∈ (laidAt agent world Door.start t).features.indices := by
  dsimp only
  let agent := Agent.initial doorWitnessInterface doorWitnessProfile doorWitnessConfig
    .discounted doorWitnessDim planning
  let world := door doorWitnessKey doorWitnessShown doorWitnessPaid
  have hMem : slot ∈ (List.range 8).flatMap fun i => doorWitnessWords.map fun w =>
      FeatIdx.fromHash doorWitnessDim
        (Rng.hash3 ((1 : UInt64) ^^^ i.toUInt64) w.channel w.value) :=
    List.mem_eraseDups.mp hSlot
  obtain ⟨i, hi, hMap⟩ := List.mem_flatMap.mp hMem
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hMap
  have hWIn : w ∈ (Kernel.perceptAt world (executedAgent agent) Door.start t).frame.words := by
    have hP := door_percept doorWitnessKey doorWitnessShown doorWitnessPaid
      (Kernel.stateAt world (executedAgent agent) Door.start t)
    rcases hP with hS | hP
    · change w ∈ (world.percept
        (Kernel.stateAt world (executedAgent agent) Door.start t)).frame.words
      rw [hS]; exact hw
    · change w ∈ (world.percept
        (Kernel.stateAt world (executedAgent agent) Door.start t)).frame.words
      rw [hP]; exact hw
  have hI : i < doorWitnessConfig.tilings.toNat := by
    have hLt := List.mem_range.mp hi
    change i < (8 : UInt64).toNat
    have h8 : (8 : UInt64).toNat = 8 := by decide
    omega
  exact AcornVerif.CurrentFrameSlots.word_slot
    (Kernel.memoryAt world (executedAgent agent) Door.start t) .learnThenAct _ w hWIn i hI

private theorem door_margin_of_ctrl
    (c2 c3 : Features.Controller ctrlCfg doorWitnessDim doorWitnessInterface.actions.word.toNat)
    (f0 f3 : SwiftTd.ActiveSet doorWitnessDim)
    (hLen3 : f3.indices.length ≤ 73)
    (hEnv2 : CtrlInEnv BetaBand.grid
      ((PostRewardEnv.ofQuiet.next BetaBand.grid 100 1).next BetaBand.grid 100 0) c3)
    (hW2KeyOn0 : ∀ idx ∈ f0.indices,
      numerical32 ((c2.learners.get doorWitnessKey).state.weights.get idx).value =
        numerical32 stepWord)
    (hW2NN : ∀ row idx,
      0 ≤ numerical32 ((c2.learners.get row).state.weights.get idx).value)
    (hW3KeyGe : ∀ idx,
      numerical32 ((c2.learners.get doorWitnessKey).state.weights.get idx).value -
        318 / 100000000 ≤
        numerical32 ((c3.learners.get doorWitnessKey).state.weights.get idx).value)
    (hW3OtherLe : ∀ other, other ≠ doorWitnessKey → ∀ idx,
      numerical32 ((c3.learners.get other).state.weights.get idx).value ≤ 4 / 1000000)
    (hCnt3 : 60 ≤ f3.indices.countP (fun idx => decide (idx ∈ f0.indices))) :
    |numerical32 ((c3.predictAll f3).get doorWitnessKey) - numerical32 tieWindow| <
        (2 : ℚ) ^ (0 : Int) ∧
      ∀ other, other ≠ doorWitnessKey →
        numerical32 ((c3.predictAll f3).get other) + numerical32 tieWindow + ulpHalf 0 <
          numerical32 ((c3.predictAll f3).get doorWitnessKey) := by
  have hEnv2Bds := door_env2_bounds
  have hL3 : (f3.indices.length : ℚ) ≤ 73 := by exact_mod_cast hLen3
  have hL3NN : (0 : ℚ) ≤ (f3.indices.length : ℚ) := Nat.cast_nonneg _
  have hFit0 : (f3.indices.length : ℚ) * ((6 / 10000 : ℚ) + ulpHalf 0) < (2 : ℚ) ^ (0 : Int) := by
    unfold ulpHalf; norm_num; linarith only [hL3]
  have hU0 : ulpHalf 0 ≤ 3 / 100000000 := by unfold ulpHalf; norm_num
  have hStepLo : 5 / 100000 ≤ numerical32 stepWord := by rw [step_value]; norm_num
  have hPredKeyCap : |numerical32 ((c3.predictAll f3).get doorWitnessKey)| ≤ 1 / 10 := by
    rw [Controller.predictAll_def, get_map_vec]
    have hA := linearPrediction_approx (c3.learners.get doorWitnessKey).state f3 (6 / 10000)
      (by norm_num) (fun i _ => le_trans (hEnv2.slots doorWitnessKey i).wBd hEnv2Bds.1)
      0 (by omega) hFit0
    nlinarith only [hA.2.2, hL3, hL3NN, hU0]
  let p0 : FeatIdx doorWitnessDim → Bool := fun idx => decide (idx ∈ f0.indices)
  have hPredKeyLo :
      (f3.indices.countP p0 : ℚ) * (468 / 10000000 : ℚ) +
          ((f3.indices.length - f3.indices.countP p0 : ℕ) : ℚ) * (-4 / 1000000 : ℚ) -
          (f3.indices.length : ℚ) * ulpHalf 0 ≤
        numerical32 ((c3.predictAll f3).get doorWitnessKey) := by
    rw [Controller.predictAll_def, get_map_vec]
    exact linearPrediction_lower_of_counts (c3.learners.get doorWitnessKey).state f3 p0
      (468 / 10000000) (-4 / 1000000) (6 / 10000) (by norm_num)
      (fun i _ => le_trans (hEnv2.slots doorWitnessKey i).wBd hEnv2Bds.1)
      (fun i _ hp => by
        have h0 := of_decide_eq_true hp
        have hEq := hW2KeyOn0 i h0
        have hGe := hW3KeyGe i
        linarith only [hStepLo, hEq, hGe])
      (fun i _ => by linarith only [hW2NN doorWitnessKey i, hW3KeyGe i]) 0 (by omega) hFit0
  refine ⟨?_, ?_⟩
  · have hS := abs_le.mp hPredKeyCap
    have hTieLo : 0 ≤ numerical32 tieWindow := by
      change 0 ≤ (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int); norm_num
    have hTieHi := tieWindow_le
    rw [abs_lt]; norm_num
    constructor <;> linarith only [hS.1, hS.2, hTieLo, hTieHi]
  · intro other hNe
    have hPredOther : numerical32 ((c3.predictAll f3).get other) ≤
        (f3.indices.length : ℚ) * ((4 / 1000000 : ℚ) + ulpHalf 0) := by
      rw [Controller.predictAll_def, get_map_vec]
      exact linearPrediction_upper_of_bound (c3.learners.get other).state f3 (4 / 1000000)
        (6 / 10000) (by norm_num) (fun i _ => le_trans (hEnv2.slots other i).wBd hEnv2Bds.1)
        (fun i _ => hW3OtherLe other hNe i) 0 (by omega) hFit0
    have hCntLe : f3.indices.countP p0 ≤ f3.indices.length := List.countP_le_length
    have hSubCast : ((f3.indices.length - f3.indices.countP p0 : ℕ) : ℚ) =
        (f3.indices.length : ℚ) - (f3.indices.countP p0 : ℚ) :=
      Nat.cast_sub hCntLe
    have hCntQ : (60 : ℚ) ≤ (f3.indices.countP p0 : ℚ) := by exact_mod_cast hCnt3
    have hTieHi := tieWindow_le
    rw [hSubCast] at hPredKeyLo
    nlinarith only [hPredKeyLo, hPredOther, hCntQ, hL3, hL3NN, hU0, hTieHi]

theorem door_multiVisit_witness (planning : PlanningSelection) :
    let agent := Agent.initial doorWitnessInterface doorWitnessProfile doorWitnessConfig
      .discounted doorWitnessDim planning
    let world := door doorWitnessKey doorWitnessShown doorWitnessPaid
    Kernel.actionAt world (executedAgent agent) Door.start 0 = doorWitnessKey ∧
      Kernel.perceptAt world (executedAgent agent) Door.start 1 = doorWitnessPaid ∧
      Kernel.actionAt world (executedAgent agent) Door.start 2 = doorWitnessKey ∧
      Kernel.perceptAt world (executedAgent agent) Door.start 3 = doorWitnessPaid ∧
      (∀ idx ∈ (laidAt agent world Door.start 0).features.indices,
        idx ∈ (laidAt agent world Door.start 2).features.indices →
        numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
            2)).learners.get doorWitnessKey).state.weights.get idx).value + 3 / 100000 ≤
          numerical32 (((controlOf (Kernel.memoryAt world (executedAgent agent) Door.start
            4)).learners.get doorWitnessKey).state.weights.get idx).value) ∧
      Kernel.actionAt world (executedAgent agent) Door.start 4 = doorWitnessKey ∧
      Kernel.perceptAt world (executedAgent agent) Door.start 5 = doorWitnessPaid ∧
      CtrlInEnv BetaBand.grid (PostRewardEnv.ofQuiet.fold BetaBand.grid 100 [1, 0, 1, 0])
        (controlOf (Kernel.memoryAt world (executedAgent agent) Door.start 5)) := by
  dsimp only
  let agent := Agent.initial doorWitnessInterface doorWitnessProfile doorWitnessConfig
    .discounted doorWitnessDim planning
  let world := door doorWitnessKey doorWitnessShown doorWitnessPaid
  have hPrim : doorWitnessProfile.usesHierarchy = false := rfl
  have hPerStep : doorWitnessProfile.credit = .perStep := rfl
  have hDecl : doorWitnessProfile.rate = .declared := rfl
  have hExpInit : explorerOf agent.control = doorWitnessExplorer := rfl
  have hExpFacts := doorWitness_explorer_facts
  obtain ⟨hP0, hSt1, _⟩ := door_visit doorWitnessKey doorWitnessShown doorWitnessPaid
    (executedAgent agent) 0 rfl
  have hQuiet1 := explorer_after_quiet hPrim hDecl agent Quiet.initial world Door.start 1
    (fun e he => by
      obtain rfl : e = 0 := by omega
      rw [hP0]; rfl)
  have hAct0 : Kernel.actionAt world (executedAgent agent) Door.start 0 = doorWitnessKey := by
    have hA := hQuiet1.1 0 (by omega)
    rw [hExpInit] at hA; exact hA.trans hExpFacts.1
  have hP1 : Kernel.perceptAt world (executedAgent agent) Door.start 1 = doorWitnessPaid := by
    change world.percept (Kernel.stateAt world (executedAgent agent) Door.start 1) = doorWitnessPaid
    rw [hSt1, hAct0, decide_eq_true rfl]; rfl
  have hExp2 : explorerOf (Kernel.memoryAt world (executedAgent agent) Door.start 2).control =
      doorWitnessExplorer.after 2 := by
    rw [hQuiet1.2, hExpInit]
  have hFits73 : ∀ t, (laidAt agent world Door.start t).features.indices.length ≤ 73 := by
    intro t
    have hS := choose_slots (Kernel.memoryAt world (executedAgent agent) Door.start t)
      .learnThenAct (Kernel.perceptAt world (executedAgent agent) Door.start t)
    have hWLen : (Kernel.perceptAt world (executedAgent agent) Door.start t).frame.words.length =
        8 := by
      have hP := door_percept doorWitnessKey doorWitnessShown doorWitnessPaid
        (Kernel.stateAt world (executedAgent agent) Door.start t)
      rcases hP with hS' | hP'
      · change (world.percept (Kernel.stateAt world (executedAgent agent)
          Door.start t)).frame.words.length = 8
        rw [hS']; rfl
      · change (world.percept (Kernel.stateAt world (executedAgent agent)
          Door.start t)).frame.words.length = 8
        rw [hP']; rfl
    have hTil : doorWitnessConfig.tilings.toNat = 8 := by decide
    have hLay : doorWitnessInterface.layout.length = 1 := rfl
    have hUni : doorWitnessConfig.units.count = 1 := rfl
    rw [hWLen, hTil, hLay, hUni] at hS
    exact hS
  have hFits100 : ∀ t, t ≤ 4 →
      (laidAt agent world Door.start t).features.indices.length ≤ 100 := fun t _ =>
    le_trans (hFits73 t) (by omega)
  have hWin02 : ∃ slot,
      slot ∈ (laidAt agent world Door.start 0).features.indices ∧
      slot ∈ (laidAt agent world Door.start 2).features.indices := by
    have hNonEmpty : doorWitnessHashes ≠ [] := by
      intro hE; have hLen := doorWitness_hashes_ok.2; rw [hE] at hLen; simp at hLen
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil doorWitnessHashes hNonEmpty
    exact ⟨s, doorWitness_hashes_in_step planning 0 s hs,
      doorWitness_hashes_in_step planning 2 s hs⟩
  have hV03 := door_visits_0_to_3 hPrim hPerStep hDecl doorWitnessKey doorWitnessShown
    doorWitnessPaid rfl rfl (by decide) hAct0 hFits100 hWin02
    (by rw [hExp2]; exact hExpFacts.2.1) (by rw [hExp2]; exact hExpFacts.2.2.1)
  have hExp3 : explorerOf (Kernel.memoryAt world (executedAgent agent) Door.start 3).control =
      ⟨none, (beginExploration doorWitnessInterface.actions declaredRate
        (doorWitnessExplorer.after 2).rng).2.next.2⟩ := by
    have hE := hV03.2.2.2.2.1; rw [hExp2] at hE; exact hE
  have hEnv2 := hV03.2.2.2.2.2.2.1
  have hW2KeyOn0 := hV03.2.2.2.2.2.2.2.1
  have hW2NN := hV03.2.2.2.2.2.2.2.2.1
  have hW3KeyGe := hV03.2.2.2.2.2.2.2.2.2.1
  have hW3OtherLe := hV03.2.2.2.2.2.2.2.2.2.2.1
  have hExp4 : explorerOf (Kernel.memoryAt world (executedAgent agent) Door.start 4).control =
      ⟨none, (beginExploration doorWitnessInterface.actions declaredRate
        (beginExploration doorWitnessInterface.actions declaredRate
          (doorWitnessExplorer.after 2).rng).2.next.2).2.next.2⟩ := by
    have hCnt3 : 60 ≤ (laidAt agent world Door.start 3).features.indices.countP
        (fun idx => decide (idx ∈ (laidAt agent world Door.start 0).features.indices)) :=
      le_trans doorWitness_hashes_ok.2 (countP_ge_of_nodup_subset doorWitnessHashes _ _
        doorWitness_hashes_ok.1 (fun s hs =>
          ⟨doorWitness_hashes_in_step planning 3 s hs,
            decide_eq_true (doorWitness_hashes_in_step planning 0 s hs)⟩))
    have hMargin := door_margin_of_ctrl
      (controlOf (Kernel.memoryAt world (executedAgent agent) Door.start 2))
      (controlOf (Kernel.memoryAt world (executedAgent agent) Door.start 3))
      (laidAt agent world Door.start 0).features
      (laidAt agent world Door.start 3).features
      (hFits73 3) hEnv2 hW2KeyOn0 hW2NN hW3KeyGe hW3OtherLe hCnt3
    have hE := agent_explorer_of_margin hPrim hDecl agent world Door.start 3 doorWitnessKey 0
      (by omega) (by rw [hExp3]; rfl) (by rw [hExp3]; exact hExpFacts.2.2.2.1)
      hMargin.1 hMargin.2
    rw [hExp3] at hE
    exact hE
  have hOverlap4 :
      4 * (laidAt agent world Door.start 4).features.indices.length + 1 <
      5 * ((laidAt agent world Door.start 4).features.indices.countP fun idx =>
        decide (idx ∈ (laidAt agent world Door.start 0).features.indices ∧
          idx ∈ (laidAt agent world Door.start 2).features.indices)) := by
    have hCnt4 : 60 ≤ (laidAt agent world Door.start 4).features.indices.countP (fun idx =>
        decide (idx ∈ (laidAt agent world Door.start 0).features.indices ∧
          idx ∈ (laidAt agent world Door.start 2).features.indices)) :=
      le_trans doorWitness_hashes_ok.2 (countP_ge_of_nodup_subset doorWitnessHashes _ _
        doorWitness_hashes_ok.1 (fun s hs =>
          ⟨doorWitness_hashes_in_step planning 4 s hs,
            decide_eq_true ⟨doorWitness_hashes_in_step planning 0 s hs,
              doorWitness_hashes_in_step planning 2 s hs⟩⟩))
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hFits73 4)) 1)
      (Nat.lt_of_lt_of_le (by omega : 4 * 73 + 1 < 5 * 60) (Nat.mul_le_mul_left 5 hCnt4))
  have hMain := door_multiVisit_acquisition hPrim hPerStep hDecl doorWitnessKey doorWitnessShown
    doorWitnessPaid rfl rfl (by decide) hAct0 hFits100 hWin02 hOverlap4
    (by rw [hExp2]; exact hExpFacts.2.1) (by rw [hExp2]; exact hExpFacts.2.2.1)
    (by rw [hExp4]; rfl) (by rw [hExp4]; exact hExpFacts.2.2.2.2)
  exact ⟨hAct0, hP1, hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2.1,
    hMain.2.2.2.2.2⟩

end DoorMultiVisit

end AcornVerif.CurrentMultiStep
