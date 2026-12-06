module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent
open Acorn.V2.LatentActionModel
open Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
open AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
open AcornVerif.V2.AgentV2PerceivingFrame2PlanStep
open AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2

theorem fin2_cases_t1 {a0 a1 t1 : Fin 2} {s : ℚ} (hNe : a1 ≠ a0)
    (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1)) :
    (a0 = t1 ∧ a1 = otherFin2 t1 ∧ s = 1) ∨
    (a0 = otherFin2 t1 ∧ a1 = t1 ∧ s = -1) := by
  rcases hS with ⟨rfl, rfl⟩ | ⟨hNt, rfl⟩
  · rcases fin2_eq_or_eq_other a0 a1 with rfl | rfl
    · exact False.elim (hNe rfl)
    · exact Or.inl ⟨rfl, rfl, rfl⟩
  · rcases fin2_eq_or_eq_other t1 a0 with rfl | rfl
    · exact False.elim (hNt rfl)
    · rcases fin2_eq_or_eq_other t1 a1 with rfl | rfl
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact False.elim (hNe rfl)

theorem plan_list_sum16_abs_le (f : Fin 16 → ℚ) (B : ℚ) (hf : ∀ i : Fin 16, |f i| ≤ B) :
    |((List.finRange 16).map f).sum| ≤ 16 * B := by
  have hL : ∀ xs : List (Fin 16), |(xs.map f).sum| ≤ (xs.length : ℚ) * B := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := abs_add_le (f x) (rest.map f).sum
      have h2 := hf x
      linarith only [h1, h2, ih]
  have h1 := hL (List.finRange 16)
  rw [List.length_finRange] at h1
  norm_num at h1; exact h1

theorem plan_list_sum16_sub (f g : Fin 16 → ℚ) :
    ((List.finRange 16).map f).sum - ((List.finRange 16).map g).sum =
      ((List.finRange 16).map fun i => f i - g i).sum := by
  have hL : ∀ xs : List (Fin 16),
      (xs.map f).sum - (xs.map g).sum = (xs.map fun i => f i - g i).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
  exact hL (List.finRange 16)

theorem plan_list_sum16_mul_const (c : ℚ) (f : Fin 16 → ℚ) :
    ((List.finRange 16).map fun i => c * f i).sum = c * ((List.finRange 16).map f).sum := by
  have hL : ∀ xs : List (Fin 16),
      (xs.map fun i => c * f i).sum = c * (xs.map f).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact hL (List.finRange 16)

theorem plan_list_sum16_zero_left (f g : Fin 16 → ℚ) (hf : ∀ i : Fin 16, f i = 0) :
    ((List.finRange 16).map fun i => f i * g i).sum = 0 := by
  have hL : ∀ xs : List (Fin 16), (xs.map fun i => f i * g i).sum = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons i rest ih => rw [List.map_cons, List.sum_cons, hf i, zero_mul, zero_add, ih]
  exact hL (List.finRange 16)

theorem advanceTrack_executing_terminate (opt : Fin 4) :
    advanceTrack (.executing opt.val) (v2OptionTermProbs probeCfg) .terminate = .idle := by
  unfold advanceTrack; split <;> rfl

theorem planner_t2_perceiving_gap
    (p2 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z2 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP2 : PrefixP2 a0 a1 z0 s 30 p2) :
    (25 / 100 : ℚ) ≤ numerical32 ((p2.actionValues.get t1).eval z2).value -
      numerical32 ((p2.actionValues.get (otherFin2 t1)).eval z2).value ∧
    (∀ a : Fin 2, |numerical32 ((p2.actionValues.get a).eval z2).value| ≤ 1) := by
  have hEval : ∀ a : Fin 2,
      numerical32 ((p2.actionValues.get a).eval z2).value =
        numerical32 (p2.actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights (p2.actionValues.get a) z2 (hP2.qZW a)
  have hB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (3 / 10)| ≤ 16 / 1000 := by
    have h1 := hP2.qB0; norm_num at h1; linarith only [h1]
  have hB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000 := hP2.qB1
  refine ⟨?_, ?_⟩
  · rw [hEval t1, hEval (otherFin2 t1)]
    rcases fin2_cases_t1 hNe hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h0 := (abs_le.mp hB0).1; have h1 := (abs_le.mp hB1).2; linarith only [h0, h1]
    · have h0 := (abs_le.mp hB0).2; have h1 := (abs_le.mp hB1).1; linarith only [h0, h1]
  · intro a; rw [hEval a]
    rcases fin2_cases_ne hNe a with rfl | rfl
    · rcases hS with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have h1 := plan_q_abs_le_of_sub hB0 (by norm_num : |(1 : ℚ) * (3 / 10)| ≤ 3 / 10)
        linarith only [h1]
      · have h1 := plan_q_abs_le_of_sub hB0 (by norm_num : |(-1 : ℚ) * (3 / 10)| ≤ 3 / 10)
        linarith only [h1]
    · linarith only [hB1]

theorem t3_real_q_bounds
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16) (beh2 tgt2 : UnitProb) :
    let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
    let realRho := realTransitionWeight .retrace tgt2 beh2
    let realTgt := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
    let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
      p3.actionValues p3.actionValueTraces z2 t1 realTgt).val
    let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
      realRho p3.stateValue p3.stateValueTrace z2 realTgt).val
    let deltaQ := numerical32 realTgt.value - numerical32 (p3.actionValues.get t1).bias.value
    (-(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1565 / 100)) ∧
    (69 / 1000 : ℚ) ≤ numerical32 (qRes.1.get t1).bias.value -
      numerical32 (qRes.1.get (otherFin2 t1)).bias.value ∧
    numerical32 (qRes.1.get t1).bias.value -
      numerical32 (qRes.1.get (otherFin2 t1)).bias.value ≤ 211 / 1000 ∧
    |numerical32 (qRes.1.get a0).bias.value - (if a0 = t1 then 137 / 1000 else -(3 / 10))| ≤
      15 / 100 ∧
    |numerical32 (qRes.1.get a1).bias.value - (if a1 = t1 then -(16 / 100) else 0)| ≤
      15 / 100 ∧
    HeadZeroWeights (qRes.1.get (otherFin2 t1)) ∧
    (∀ i : Fin 16, |numerical32 ((qRes.1.get t1).weights.get i).value -
      (1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1 / 30000) ∧
    (ZeroLatentVec z2 → HeadZeroWeights (qRes.1.get t1)) ∧
    |numerical32 vRes.1.bias.value| ≤ 75 / 100 ∧
    (∀ i : Fin 16, |numerical32 (vRes.1.weights.get i).value| ≤ 17 / 100) ∧
    (ZeroLatentVec z2 → HeadZeroWeights vRes.1) := by
  intro realTc realRho realTgt qRes vRes deltaQ
  have hVB3 : |numerical32 p3.stateValue.bias.value| ≤ 335 / 1000 := by
    have h1 := hP3.vB; norm_num at h1; linarith only [h1]
  have hQB0 : |numerical32 (p3.actionValues.get a0).bias.value - s * (3 / 10)| ≤ 32 / 1000 := by
    have h1 := hP3.qB0; norm_num at h1; linarith only [h1]
  have hQB1 : |numerical32 (p3.actionValues.get a1).bias.value| ≤ 85 / 10000 := by
    have h1 := hP3.qB1; norm_num at h1; linarith only [h1]
  have hTcB : 0 ≤ numerical32 realTc.value ∧ numerical32 realTc.value ≤ 801 / 1000 :=
    retraceWeight_default_bounds tgt2 beh2
  have hVNext : numerical32 (p3.stateValue.eval z3).value = numerical32 p3.stateValue.bias.value :=
    linearHead_eval16_zeroWeights p3.stateValue z3 hP3.vZW
  have hRTApprox := bellmanTarget_approx r3 (p3.stateValue.eval z3)
    (by rw [hR3]; norm_num) (by rw [hVNext]; linarith only [hVB3])
  have hRTB : -(16335 / 1000) ≤ numerical32 realTgt.value ∧
      numerical32 realTgt.value ≤ -(15665 / 1000) := by
    have h1 := abs_le.mp hRTApprox; have h2 := abs_le.mp hVB3
    rw [hR3, hVNext] at h1
    exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hRTAbs : |numerical32 realTgt.value| ≤ 1634 / 100 :=
    abs_le.mpr ⟨by linarith only [hRTB.1], by linarith only [hRTB.2]⟩
  have hQBAll : ∀ a : Fin 2, |numerical32 (p3.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · rcases hS with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have h1 := plan_q_abs_le_of_sub hQB0 (by norm_num : |(1 : ℚ) * (3 / 10)| ≤ 3 / 10)
        linarith only [h1]
      · have h1 := plan_q_abs_le_of_sub hQB0 (by norm_num : |(-1 : ℚ) * (3 / 10)| ≤ 3 / 10)
        linarith only [h1]
    · linarith only [hQB1]
  have hQTBAll : ∀ a : Fin 2, |numerical32 (p3.actionValueTraces.get a).bias.value| ≤ 1 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · have h1 := plan_q_abs_le_of_sub hP3.qTB0
          (by norm_num : |(127 / 128 : ℚ) * (4 / 5)| ≤ 795 / 1000)
        linarith only [h1]
      · rw [hP3.qTB1]; norm_num
  have hQU := updateRealActionValues_bounds realTc p3.actionValues p3.actionValueTraces z2 t1
    realTgt 0 1 0 1 (1634 / 100)
    (fun a => headZeroWeights_abs_zero (hP3.qZW a)) hQBAll
    (fun a => traceZeroWeights_abs_zero (hP3.qTZ a)) hQTBAll hRTAbs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hVU := updateRealStateValue_bounds realTc realRho p3.stateValue p3.stateValueTrace z2
    realTgt 0 1 0 (9 / 5 + 1 / 1000) (1634 / 100) hTcB.2
    (headZeroWeights_abs_zero hP3.vZW) (by linarith only [hVB3])
    (traceZeroWeights_abs_zero hP3.vTZ) hP3.vTBLo hP3.vTBHi (by norm_num) hRTAbs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQPred : numerical32 ((p3.actionValues.get t1).eval z2).value =
      numerical32 (p3.actionValues.get t1).bias.value :=
    hQU.2.2.2.2.2.2.2.2.2 (hP3.qZW t1)
  have hVPred : numerical32 (p3.stateValue.eval z2).value = numerical32 p3.stateValue.bias.value :=
    hVU.2.2.2.2.2.2.2 hP3.vZW
  have hDeltaQ : -(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1565 / 100) := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, _, rfl⟩ | ⟨_, rfl, rfl⟩
    · have h0 := abs_le.mp hQB0
      exact ⟨by dsimp only [deltaQ]; linarith only [hRTB.1, h0.2],
        by dsimp only [deltaQ]; linarith only [hRTB.2, h0.1]⟩
    · have h1 := abs_le.mp hQB1
      exact ⟨by dsimp only [deltaQ]; linarith only [hRTB.1, h1.2],
        by dsimp only [deltaQ]; linarith only [hRTB.2, h1.1]⟩
  have hQUpdB : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      (numerical32 (p3.actionValues.get a).bias.value +
        (1 / 100) * deltaQ * numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := fun a => by
    have h1 : |numerical32 (qRes.1.get a).bias.value -
        (numerical32 (p3.actionValues.get a).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p3.actionValues.get t1).eval z2).value) *
            numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a
    rw [hQPred] at h1; exact h1
  have hQT0Approx : |numerical32 (qRes.2.get a0).bias.value -
      ((127 / 128) * numerical32 realTc.value *
        numerical32 (p3.actionValueTraces.get a0).bias.value +
        if a0 = t1 then 1 else 0)| ≤ 1 / 50000 := hQU.1 a0
  have hQT1Approx : |numerical32 (qRes.2.get a1).bias.value -
      ((127 / 128) * numerical32 realTc.value * 1 +
        if a1 = t1 then 1 else 0)| ≤ 1 / 50000 := by
    have h1 : |numerical32 (qRes.2.get a1).bias.value -
        ((127 / 128) * numerical32 realTc.value *
          numerical32 (p3.actionValueTraces.get a1).bias.value +
          if a1 = t1 then 1 else 0)| ≤ 1 / 50000 := hQU.1 a1
    rw [hP3.qTB1] at h1; exact h1
  have hE0B : 7935 / 10000 ≤ numerical32 (p3.actionValueTraces.get a0).bias.value ∧
      numerical32 (p3.actionValueTraces.get a0).bias.value ≤ 7940 / 10000 := by
    have h1 := abs_le.mp hP3.qTB0
    exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
  have hTcE0 : 0 ≤ (127 / 128) * numerical32 realTc.value *
        numerical32 (p3.actionValueTraces.get a0).bias.value ∧
      (127 / 128) * numerical32 realTc.value *
        numerical32 (p3.actionValueTraces.get a0).bias.value ≤ 6315 / 10000 := by
    have hP1 := mul_nonneg hTcB.1 (by linarith only [hE0B.1] :
      0 ≤ numerical32 (p3.actionValueTraces.get a0).bias.value)
    have hP2 := mul_le_mul hTcB.2 hE0B.2 (by linarith only [hE0B.1]) (by norm_num)
    exact ⟨by linarith only [hP1], by linarith only [hP2]⟩
  have hTcE1 : 0 ≤ (127 / 128) * numerical32 realTc.value * 1 ∧
      (127 / 128) * numerical32 realTc.value * 1 ≤ 7950 / 10000 :=
    ⟨by linarith only [hTcB.1], by linarith only [hTcB.2]⟩
  have hTcDiff : 0 ≤ (127 / 128) * numerical32 realTc.value *
        (1 - numerical32 (p3.actionValueTraces.get a0).bias.value) ∧
      (127 / 128) * numerical32 realTc.value *
        (1 - numerical32 (p3.actionValueTraces.get a0).bias.value) ≤ 1645 / 10000 := by
    have hP1 := mul_nonneg hTcB.1 (by linarith only [hE0B.2] :
      0 ≤ 1 - numerical32 (p3.actionValueTraces.get a0).bias.value)
    have hP2 := mul_le_mul hTcB.2 (by linarith only [hE0B.1] :
      1 - numerical32 (p3.actionValueTraces.get a0).bias.value ≤ 2065 / 10000)
      (by linarith only [hE0B.2]) (by norm_num)
    exact ⟨by linarith only [hP1], by linarith only [hP2]⟩
  have hBiasMain : (69 / 1000 : ℚ) ≤ numerical32 (qRes.1.get t1).bias.value -
      numerical32 (qRes.1.get (otherFin2 t1)).bias.value ∧
      numerical32 (qRes.1.get t1).bias.value -
        numerical32 (qRes.1.get (otherFin2 t1)).bias.value ≤ 211 / 1000 ∧
      |numerical32 (qRes.1.get a0).bias.value - (if a0 = t1 then 137 / 1000 else -(3 / 10))| ≤
        15 / 100 ∧
      |numerical32 (qRes.1.get a1).bias.value - (if a1 = t1 then -(16 / 100) else 0)| ≤
        15 / 100 := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hNeT : otherFin2 a0 ≠ a0 := otherFin2_ne a0
      simp only [↓reduceIte, hNeT] at hQT0Approx hQT1Approx ⊢
      have hT0 := abs_le.mp hQT0Approx; have hT1 := abs_le.mp hQT1Approx
      have h0 := abs_le.mp hQB0; have h1 := abs_le.mp hQB1
      have hU0 := abs_le.mp (hQUpdB a0); have hU1 := abs_le.mp (hQUpdB (otherFin2 a0))
      have hDQ0 : -(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1593 / 100) :=
        ⟨hDeltaQ.1, by dsimp only [deltaQ]; linarith only [hRTB.2, h0.1]⟩
      have hDT : 8354 / 10000 ≤ numerical32 (qRes.2.get a0).bias.value -
          numerical32 (qRes.2.get (otherFin2 a0)).bias.value ∧
          numerical32 (qRes.2.get a0).bias.value -
            numerical32 (qRes.2.get (otherFin2 a0)).bias.value ≤ 10001 / 10000 :=
        ⟨by linarith only [hT0.1, hT1.2, hTcDiff.2], by linarith only [hT0.2, hT1.1, hTcDiff.1]⟩
      have hP0Lo : -(1667 / 100) * (16316 / 10000) ≤
          deltaQ * numerical32 (qRes.2.get a0).bias.value :=
        by nlinarith only [hDQ0.1, hDQ0.2, hT0.1, hT0.2, hTcE0.1, hTcE0.2]
      have hP0Hi : deltaQ * numerical32 (qRes.2.get a0).bias.value ≤
          -(1593 / 100) * (9999 / 10000) :=
        by nlinarith only [hDQ0.1, hDQ0.2, hT0.1, hT0.2, hTcE0.1, hTcE0.2]
      have hP1Lo : -(1667 / 100) * (7951 / 10000) ≤
          deltaQ * numerical32 (qRes.2.get (otherFin2 a0)).bias.value :=
        by nlinarith only [hDQ0.1, hDQ0.2, hT1.1, hT1.2, hTcE1.1, hTcE1.2]
      have hP1Hi : deltaQ * numerical32 (qRes.2.get (otherFin2 a0)).bias.value ≤
          (1667 / 100) * (1 / 50000) :=
        by nlinarith only [hDQ0.1, hDQ0.2, hT1.1, hT1.2, hTcE1.1, hTcE1.2]
      have hDPLo : -(1667 / 100) * (10001 / 10000) ≤
          deltaQ * (numerical32 (qRes.2.get a0).bias.value -
            numerical32 (qRes.2.get (otherFin2 a0)).bias.value) :=
        by nlinarith only [hDQ0.1, hDQ0.2, hDT.1, hDT.2]
      have hDPHi : deltaQ * (numerical32 (qRes.2.get a0).bias.value -
            numerical32 (qRes.2.get (otherFin2 a0)).bias.value) ≤
          -(1593 / 100) * (8354 / 10000) :=
        by nlinarith only [hDQ0.1, hDQ0.2, hDT.1, hDT.2]
      refine ⟨by linarith only [hU0.1, hU1.2, h0.1, h1.2, hDPLo],
        by linarith only [hU0.2, hU1.1, h0.2, h1.1, hDPHi],
        abs_le.mpr ⟨by linarith only [hU0.1, h0.1, hP0Lo],
          by linarith only [hU0.2, h0.2, hP0Hi]⟩,
        abs_le.mpr ⟨by linarith only [hU1.1, h1.1, hP1Lo],
          by linarith only [hU1.2, h1.2, hP1Hi]⟩⟩
    · have hNeT : otherFin2 a1 ≠ a1 := otherFin2_ne a1
      simp only [↓reduceIte, hNeT] at hQT0Approx hQT1Approx ⊢
      have hT0 := abs_le.mp hQT0Approx; have hT1 := abs_le.mp hQT1Approx
      have h0 := abs_le.mp hQB0; have h1 := abs_le.mp hQB1
      have hU0 := abs_le.mp (hQUpdB (otherFin2 a1)); have hU1 := abs_le.mp (hQUpdB a1)
      have hDQ1 : -(16344 / 1000) ≤ deltaQ ∧ deltaQ ≤ -(15655 / 1000) :=
        ⟨by dsimp only [deltaQ]; linarith only [hRTB.1, h1.2],
         by dsimp only [deltaQ]; linarith only [hRTB.2, h1.1]⟩
      have hDT : 9999 / 10000 ≤ numerical32 (qRes.2.get a1).bias.value -
          numerical32 (qRes.2.get (otherFin2 a1)).bias.value ∧
          numerical32 (qRes.2.get a1).bias.value -
            numerical32 (qRes.2.get (otherFin2 a1)).bias.value ≤ 11646 / 10000 :=
        ⟨by linarith only [hT1.1, hT0.2, hTcDiff.1], by linarith only [hT1.2, hT0.1, hTcDiff.2]⟩
      have hP0Lo : -(16344 / 1000) * (6316 / 10000) ≤
          deltaQ * numerical32 (qRes.2.get (otherFin2 a1)).bias.value :=
        by nlinarith only [hDQ1.1, hDQ1.2, hT0.1, hT0.2, hTcE0.1, hTcE0.2]
      have hP0Hi : deltaQ * numerical32 (qRes.2.get (otherFin2 a1)).bias.value ≤
          (16344 / 1000) * (1 / 50000) :=
        by nlinarith only [hDQ1.1, hDQ1.2, hT0.1, hT0.2, hTcE0.1, hTcE0.2]
      have hP1Lo : -(16344 / 1000) * (17951 / 10000) ≤
          deltaQ * numerical32 (qRes.2.get a1).bias.value :=
        by nlinarith only [hDQ1.1, hDQ1.2, hT1.1, hT1.2, hTcE1.1, hTcE1.2]
      have hP1Hi : deltaQ * numerical32 (qRes.2.get a1).bias.value ≤
          -(15655 / 1000) * (9999 / 10000) :=
        by nlinarith only [hDQ1.1, hDQ1.2, hT1.1, hT1.2, hTcE1.1, hTcE1.2]
      have hDPLo : -(16344 / 1000) * (11646 / 10000) ≤
          deltaQ * (numerical32 (qRes.2.get a1).bias.value -
            numerical32 (qRes.2.get (otherFin2 a1)).bias.value) :=
        by nlinarith only [hDQ1.1, hDQ1.2, hDT.1, hDT.2]
      have hDPHi : deltaQ * (numerical32 (qRes.2.get a1).bias.value -
            numerical32 (qRes.2.get (otherFin2 a1)).bias.value) ≤
          -(15655 / 1000) * (9999 / 10000) :=
        by nlinarith only [hDQ1.1, hDQ1.2, hDT.1, hDT.2]
      refine ⟨by linarith only [hU1.1, hU0.2, h1.1, h0.2, hDPLo],
        by linarith only [hU1.2, hU0.1, h1.2, h0.1, hDPHi],
        abs_le.mpr ⟨by linarith only [hU0.1, h0.1, hP0Lo],
          by linarith only [hU0.2, h0.2, hP0Hi]⟩,
        abs_le.mpr ⟨by linarith only [hU1.1, h1.1, hP1Lo],
          by linarith only [hU1.2, h1.2, hP1Hi]⟩⟩
  have hOtherZW : HeadZeroWeights (qRes.1.get (otherFin2 t1)) := fun i => by
    have hT0 : numerical32 ((qRes.2.get (otherFin2 t1)).weights.get i).value = 0 :=
      hQU.2.2.2.1 (otherFin2 t1) i (hP3.qTZ (otherFin2 t1) i) (Or.inl (otherFin2_ne t1))
    exact (hQU.2.2.2.2.2.2.2.1 (otherFin2 t1) i hT0).trans (hP3.qZW (otherFin2 t1) i)
  have hT1W : ∀ i : Fin 16, |numerical32 ((qRes.1.get t1).weights.get i).value -
      (1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1 / 30000 := fun i => by
    have hTW : numerical32 ((qRes.2.get t1).weights.get i).value =
        numerical32 (z2.get i).value := hQU.2.2.2.2.1 t1 i (hP3.qTZ t1 i) rfl
    have hW0 : numerical32 ((p3.actionValues.get t1).weights.get i).value = 0 := hP3.qZW t1 i
    have h1 : |numerical32 ((qRes.1.get t1).weights.get i).value -
        (numerical32 ((p3.actionValues.get t1).weights.get i).value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p3.actionValues.get t1).eval z2).value) *
            numerical32 ((qRes.2.get t1).weights.get i).value)| ≤ 1 / 30000 :=
      hQU.2.2.2.2.2.2.1 t1 i
    rw [hW0, zero_add, hQPred, hTW] at h1; exact h1
  have hT1ZW : ZeroLatentVec z2 → HeadZeroWeights (qRes.1.get t1) := fun hZ2 i => by
    have hT0 : numerical32 ((qRes.2.get t1).weights.get i).value = 0 :=
      hQU.2.2.2.1 t1 i (hP3.qTZ t1 i) (Or.inr (hZ2 i))
    exact (hQU.2.2.2.2.2.2.2.1 t1 i hT0).trans (hP3.qZW t1 i)
  have hVDiff : |numerical32 realTgt.value - numerical32 p3.stateValue.bias.value| ≤ 1668 / 100 :=
    le_trans (abs_sub _ _) (by linarith only [hRTAbs, hVB3])
  have hVTB : |numerical32 vRes.2.bias.value| ≤ 245 / 100 := by
    have hV1 : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
    have hV2 : numerical32 vRes.2.bias.value ≤ (4 / 5) * (9 / 5 + 1 / 1000) + 1 + 1 / 50000 :=
      hVU.1.2
    exact abs_le.mpr ⟨by linarith only [hV1], by linarith only [hV2]⟩
  have hVB : |numerical32 vRes.1.bias.value| ≤ 75 / 100 := by
    have hA : |numerical32 vRes.1.bias.value - (numerical32 p3.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p3.stateValue.bias.value) *
          numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes.1.bias.value - (numerical32 p3.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value - numerical32 (p3.stateValue.eval z2).value) *
            numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := hVU.2.2.2.1
      rw [hVPred] at h1; exact h1
    have hP : |(1 / 100) * (numerical32 realTgt.value - numerical32 p3.stateValue.bias.value) *
        numerical32 vRes.2.bias.value| ≤ 41 / 100 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hVDiff hVTB (abs_nonneg _) (by norm_num)
      linarith only [h1]
    have hEx : |numerical32 p3.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p3.stateValue.bias.value) *
          numerical32 vRes.2.bias.value| ≤ 745 / 1000 :=
      le_trans (abs_add_le _ _) (by linarith only [hVB3, hP])
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1]
  have hVW : ∀ i : Fin 16, |numerical32 (vRes.1.weights.get i).value| ≤ 17 / 100 := fun i => by
    have hVW0 : numerical32 (p3.stateValue.weights.get i).value = 0 := hP3.vZW i
    have hA : |numerical32 (vRes.1.weights.get i).value -
        ((1 / 100) * (numerical32 realTgt.value - numerical32 p3.stateValue.bias.value) *
          numerical32 (vRes.2.weights.get i).value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 (vRes.1.weights.get i).value -
          (numerical32 (p3.stateValue.weights.get i).value +
            (1 / 100) * (numerical32 realTgt.value - numerical32 (p3.stateValue.eval z2).value) *
              numerical32 (vRes.2.weights.get i).value)| ≤ 1 / 30000 := hVU.2.2.2.2.1 i
      rw [hVW0, zero_add, hVPred] at h1; exact h1
    have hTW : |numerical32 (vRes.2.weights.get i).value| ≤ 1 + 1 / 50000 := by
      have h1 : |numerical32 (vRes.2.weights.get i).value| ≤ 0 + 1 + 1 / 50000 := hVU.2.1 i
      linarith only [h1]
    have hP : |(1 / 100) * (numerical32 realTgt.value - numerical32 p3.stateValue.bias.value) *
        numerical32 (vRes.2.weights.get i).value| ≤ 167 / 1000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hVDiff hTW (abs_nonneg _) (by norm_num)
      linarith only [h1]
    have h1 := plan_q_abs_le_of_sub hA hP; linarith only [h1]
  have hVZW : ZeroLatentVec z2 → HeadZeroWeights vRes.1 := fun hZ2 i =>
    (hVU.2.2.2.2.2.1 i (hVU.2.2.1 i (hP3.vTZ i) (hZ2 i))).trans (hP3.vZW i)
  exact ⟨hDeltaQ, hBiasMain.1, hBiasMain.2.1, hBiasMain.2.2.1, hBiasMain.2.2.2,
    hOtherZW, hT1W, hT1ZW, hVB, hVW, hVZW⟩

private theorem t3_model_trans_bounds_of
    (sl upd : TransitionSlice 16) (pred : TransitionPrediction 16)
    (a0 t1 : Fin 2) (z2 z3 : LatentVec 16)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16) (hZero : Bool)
    (hZPrev : hZero = true → ZeroLatentVec z2)
    (hUpd : upd = (sl.updateCosted defaultPlannerStepSize z2 z3 r3).val)
    (hPred : pred = (sl.predictCosted z2).val)
    (hTrT1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (3 / 10 + 1 / 10000) sl)
    (hBias : |numerical32 sl.rewardBias.value - (if a0 = t1 then 3 / 10 else 0)| ≤ 1 / 20000) :
    TransInv (if hZero then 0 else 1 / 80) (if hZero then 1 / 16 else 7 / 80)
      (if hZero then 0 else 1 / 80) (2 / 80)
      (if hZero then 0 else 17 / 100) (1 / 2) upd ∧
    |numerical32 pred.reward.value| ≤ 301 / 1000 ∧
    |numerical32 upd.rewardBias.value - (if a0 = t1 then 137 / 1000 else -(16 / 100))| ≤
      1 / 1000 ∧
    (∀ i : Fin 16, |numerical32 (upd.rewardWeights.get i).value -
      (1 / 100) * (-16 - numerical32 pred.reward.value) * numerical32 (z2.get i).value| ≤
      1 / 30000) := by
  have hTP : (∀ i : Fin 16, |numerical32 (pred.nextLatent.get i).value| ≤ 1 / 14) ∧
      |numerical32 pred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 (sl.rewardWeights.get i).value * numerical32 (z2.get i).value).sum +
        numerical32 sl.rewardBias.value)| ≤ 1 / 50000 := by
    rw [hPred]
    exact transitionSlice_predict_bounds sl z2 0 (1 / 16) 0 (1 / 80) 0 (3 / 10 + 1 / 10000)
      hTrT1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hRW0 : ∀ i : Fin 16, numerical32 (sl.rewardWeights.get i).value = 0 := fun i =>
    abs_eq_zero.mp (le_antisymm (hTrT1.rewW i) (abs_nonneg _))
  have hSum0 : ((List.finRange 16).map fun i =>
      numerical32 (sl.rewardWeights.get i).value * numerical32 (z2.get i).value).sum = 0 :=
    plan_list_sum16_zero_left (fun i => numerical32 (sl.rewardWeights.get i).value)
      (fun i => numerical32 (z2.get i).value) hRW0
  have hPredDiff : |numerical32 pred.reward.value - numerical32 sl.rewardBias.value| ≤
      1 / 50000 := by
    have h1 := hTP.2
    rw [hSum0, zero_add] at h1; exact h1
  have hPredAbs : |numerical32 pred.reward.value| ≤ 301 / 1000 := by
    have h1 := plan_q_abs_le_of_sub hPredDiff hTrT1.rewB; linarith only [h1]
  have hTU := transitionSlice_update_bounds sl z2 z3 r3 0 (1 / 16) 0 (1 / 80) 0
    (3 / 10 + 1 / 10000) hTrT1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hR3]; norm_num) hZero hZPrev
  refine ⟨?_, hPredAbs, ?_, ?_⟩
  · rw [hUpd]
    cases hZero
    · simp only [Bool.false_eq_true, ↓reduceIte] at hTU ⊢
      exact transInv_mono hTU.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [hR3]; norm_num) (by rw [hR3]; norm_num)
    · simp only [↓reduceIte] at hTU ⊢
      exact transInv_mono hTU.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hR3]; norm_num)
  · have hRB : |numerical32 upd.rewardBias.value - (numerical32 sl.rewardBias.value +
        (1 / 100) * (-16 - numerical32 pred.reward.value))| ≤ 1 / 30000 := by
      rw [hUpd, hPred]
      have h0 := hTU.2.2.1
      rw [hR3] at h0; exact h0
    by_cases hEq : a0 = t1
    · simp only [hEq, ↓reduceIte] at hBias ⊢
      have h1 := abs_le.mp hRB; have h2 := abs_le.mp hPredDiff; have h3 := abs_le.mp hBias
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3.1],
        by linarith only [h1.2, h2.1, h3.2]⟩
    · simp only [hEq, ↓reduceIte, sub_zero] at hBias ⊢
      have h1 := abs_le.mp hRB; have h2 := abs_le.mp hPredDiff; have h3 := abs_le.mp hBias
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3.1],
        by linarith only [h1.2, h2.1, h3.2]⟩
  · intro i
    rw [hUpd, hPred]
    have h1 := hTU.2.2.2 i
    rw [hRW0 i, zero_add, hR3] at h1; exact h1

theorem t3_model_trans_bounds
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16) (hZero : Bool)
    (hZPrev : hZero = true → ZeroLatentVec z2) :
    let sl := p3.transitions.get t1
    let upd := (sl.updateCosted defaultPlannerStepSize z2 z3 r3).val
    let pred := (sl.predictCosted z2).val
    TransInv (if hZero then 0 else 1 / 80) (if hZero then 1 / 16 else 7 / 80)
      (if hZero then 0 else 1 / 80) (2 / 80)
      (if hZero then 0 else 17 / 100) (1 / 2) upd ∧
    |numerical32 pred.reward.value| ≤ 301 / 1000 ∧
    |numerical32 upd.rewardBias.value - (if a0 = t1 then 137 / 1000 else -(16 / 100))| ≤
      1 / 1000 ∧
    (∀ i : Fin 16, |numerical32 (upd.rewardWeights.get i).value -
      (1 / 100) * (-16 - numerical32 pred.reward.value) * numerical32 (z2.get i).value| ≤
      1 / 30000) := by
  have hTrT1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (3 / 10 + 1 / 10000) (p3.transitions.get t1) := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩
    · exact transInv_mono hP3.tr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact transInv_mono hP3.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hBias : |numerical32 (p3.transitions.get t1).rewardBias.value -
      (if a0 = t1 then 3 / 10 else 0)| ≤ 1 / 20000 := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, _, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte]
      have h1 := hP3.tr0B; norm_num at h1; linarith only [h1]
    · have hNeT : otherFin2 a1 ≠ a1 := otherFin2_ne a1
      simp only [hNeT, ↓reduceIte, sub_zero]
      exact hP3.tr1B
  exact t3_model_trans_bounds_of (p3.transitions.get t1) _ _ a0 t1 z2 z3 r3 hR3 hZero hZPrev
    rfl rfl hTrT1 hBias

private structure NoCueBkInv (t1 : Fin 2) (refA : Fin 2 → ℚ) (VB dQ gap : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 4
  ent : ∀ k : Fin 4,
    ZeroLatentVec (st.queries.entries.get ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩).latent
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (2 / 80) 0 (1 / 2) (st.transitions.get a) ∧
    |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000
  opt : ∀ o : Fin 4, OptRewardInv (1 / 5000) (75 / 100) 1 2 (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  vB : |numerical32 st.stateValue.bias.value| ≤ VB
  qRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ dQ
  gapH : gap ≤ numerical32 (st.actionValues.get t1).bias.value -
    numerical32 (st.actionValues.get (otherFin2 t1)).bias.value

private theorem noCue_backup_step (st : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions) (t1 : Fin 2) (refA : Fin 2 → ℚ)
    (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (VB dQ gap : ℚ) (hVBLe : VB ≤ 79 / 100) (hDQLe : dQ ≤ 19 / 100)
    (hInv : NoCueBkInv t1 refA VB dQ gap st) :
    NoCueBkInv t1 refA (VB + 8 / 1000) (dQ + 1 / 100) (gap - 1 / 100)
      (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3)) := by
  set st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3)
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.pop]; decide
  set q := (st.queries.nextPopulatedQuery hPopS).2.1
  have hSlotLt : st.queries.readCursor.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hNxt := querySet_next_eq st.queries hPopS
    ⟨st.queries.readCursor.val % 4, Nat.lt_trans hSlotLt (by decide)⟩ (by rw [hInv.pop])
  have hLatZ : ZeroLatentVec q.latent := by
    have h1 : q = st.queries.entries.get
        ⟨st.queries.readCursor.val % 4, Nat.lt_trans hSlotLt (by decide)⟩ := hNxt.1
    rw [h1]; exact hInv.ent ⟨st.queries.readCursor.val % 4, hSlotLt⟩
  have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 1 := fun a => by
    have h1 := plan_q_abs_le_of_sub (hInv.qRef a) (hRefAbs a); linarith only [h1, hDQLe]
  have hER : |numerical32 (st.transitions.get q.action).rewardBias.value -
      numerical32 (st.actionValues.get q.action).bias.value| ≤ dQ + 1 / 1000 := by
    have hId : numerical32 (st.transitions.get q.action).rewardBias.value -
        numerical32 (st.actionValues.get q.action).bias.value =
        (numerical32 (st.transitions.get q.action).rewardBias.value - refA q.action) -
        (numerical32 (st.actionValues.get q.action).bias.value - refA q.action) := by ring
    rw [hId]
    have h1 := abs_sub (numerical32 (st.transitions.get q.action).rewardBias.value - refA q.action)
      (numerical32 (st.actionValues.get q.action).bias.value - refA q.action)
    linarith only [h1, (hInv.tr q.action).2, hInv.qRef q.action]
  have hBk := zeroLatent_backup_step st mask3 hPopS hLatZ 0 (1 / 16) 0 (2 / 80) 0 (1 / 2)
    (1 / 5000) (75 / 100) 1 2 VB 1 (76 / 100)
    (numerical32 (st.actionValues.get q.action).bias.value) (dQ + 1 / 1000) 0
    (hInv.tr q.action).1 (hInv.opt _) hInv.vZW hInv.qZW hInv.vB hQBAll
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hVBLe]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hER (by rw [sub_self, abs_zero])
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
  have hShift : |numerical32 (st'.actionValues.get q.action).bias.value -
      numerical32 (st.actionValues.get q.action).bias.value| ≤ 1 / 100 := by
    have h1 : |numerical32 (st'.actionValues.get q.action).bias.value -
        numerical32 (st.actionValues.get q.action).bias.value| ≤
        0 + (1 / 100) * (dQ + 1 / 1000 + VB) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
    linarith only [h1, hVBLe, hDQLe]
  refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.pop),
    fun k => by
      have hEq := (congrArg (fun qs => qs.entries.get
          ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) hQSt).trans
        (congrArg (fun v => v.get ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) hNxt.2.1)
      rw [hEq]; exact hInv.ent k,
    fun a => by rw [hBk.1]; exact hInv.tr a,
    fun o => by rw [hBk.2.1]; exact hInv.opt o,
    hBk.2.2.2.2.2.2.1, hBk.2.2.2.2.2.2.2.1,
    by have h1 : |numerical32 st'.stateValue.bias.value| ≤ VB + (1 / 100) * (76 / 100) +
        1 / 20000 := hBk.2.2.2.2.2.2.2.2.1; linarith only [h1],
    fun a => ?_, ?_⟩
  · by_cases hEq : a = q.action
    · subst hEq
      have hId : numerical32 (st'.actionValues.get q.action).bias.value - refA q.action =
          (numerical32 (st'.actionValues.get q.action).bias.value -
            numerical32 (st.actionValues.get q.action).bias.value) +
          (numerical32 (st.actionValues.get q.action).bias.value - refA q.action) := by ring
      rw [hId]; exact le_trans (abs_add_le _ _) (by linarith only [hShift, hInv.qRef q.action])
    · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a hEq
      change |numerical32 (st'.actionValues.get a).bias.value - refA a| ≤ _
      rw [hNE]; linarith only [hInv.qRef a]
  · by_cases hEq : q.action = t1
    · have hNE : st'.actionValues.get (otherFin2 t1) = st.actionValues.get (otherFin2 t1) :=
        hBk.2.2.2.2.2.2.2.2.2.1 (otherFin2 t1) (by rw [hEq]; exact otherFin2_ne t1)
      have h1 : numerical32 (st'.actionValues.get (otherFin2 t1)).bias.value =
          numerical32 (st.actionValues.get (otherFin2 t1)).bias.value := by rw [hNE]
      rw [h1]; rw [hEq] at hShift
      have hS1 := (abs_le.mp hShift).1; linarith only [hS1, hInv.gapH]
    · have hOEq : q.action = otherFin2 t1 := by
        rcases fin2_eq_or_eq_other t1 q.action with h | h
        · exact False.elim (hEq h)
        · exact h
      have hNE : st'.actionValues.get t1 = st.actionValues.get t1 :=
        hBk.2.2.2.2.2.2.2.2.2.1 t1 (fun h => hEq h.symm)
      have h1 : numerical32 (st'.actionValues.get t1).bias.value =
          numerical32 (st.actionValues.get t1).bias.value := by rw [hNE]
      rw [h1]; rw [hOEq] at hShift
      have hS2 := (abs_le.mp hShift).2; linarith only [hS2, hInv.gapH]

theorem planner_t3_perceiving_noCue
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 z4 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1) (hZ2 : ZeroLatentVec z2)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (mask3 : ActionMask probeCfg.maxActions)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16)
    (beh2 tgt2 : UnitProb) (optTgt2 : Vector UnitProb 4) (ext2 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp3 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z2, t1, r3, z3, beh2, tgt2, optTgt2, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask3 z3, Vector.replicate 4 tgt2, ext2, trEv⟩
    let p4 := (smdpLearnAndPlanCosted p3 (v2OptionPolicy probeCfg mask3) inp3).val.1
    (28 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get t1).eval z4).value -
      numerical32 ((p4.actionValues.get (otherFin2 t1)).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 2) := by
  intro inp3 p4
  have hML := smdpModelLearn_fields p3 inp3
  set learned := (smdpModelLearnCosted p3 inp3).val
  have hTrT1 := t3_model_trans_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3
    true (fun _ => hZ2)
  dsimp only at hTrT1
  set refA : Fin 2 → ℚ := fun a =>
    if a = a0 then (if a0 = t1 then 137 / 1000 else -(3 / 10))
    else (if a1 = t1 then -(16 / 100) else 0)
  have hLTr : ∀ a : Fin 2,
      TransInv 0 (1 / 16) 0 (2 / 80) 0 (1 / 2) (learned.transitions.get a) ∧
      |numerical32 (learned.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000 := by
    intro a
    by_cases hEq : a = t1
    · subst hEq
      have hE : learned.transitions.get a =
          ((p3.transitions.get a).updateCosted defaultPlannerStepSize z2 z3 r3).val := hML.1
      rw [hE]; refine ⟨hTrT1.1, ?_⟩
      rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩
      · have h1 := hTrT1.2.2.1; simp only [refA, ↓reduceIte] at h1 ⊢; exact h1
      · have h1 := hTrT1.2.2.1; have hNe0 : a0 ≠ a1 := fun h => hNe h.symm
        simp only [refA, hNe, hNe0, ↓reduceIte] at h1 ⊢; exact h1
    · rw [hML.2.1 a hEq]
      rcases fin2_cases_ne hNe a with rfl | rfl
      · have h1 := hP3.tr0B
        rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩
        · exact False.elim (hEq rfl)
        · simp only [refA, hEq, ↓reduceIte]
          have h2 := abs_le.mp h1
          refine ⟨transInv_mono hP3.tr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num),
            abs_le.mpr ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
      · simp only [refA, hNe, hEq, ↓reduceIte, sub_zero]
        exact ⟨transInv_mono hP3.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num), by linarith only [hP3.tr1B]⟩
  have hLOpt : ∀ o : Fin 4,
      OptRewardInv (1 / 5000) (75 / 100) 1 2 (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p3.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt2.get o) beh2
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask3 z3).get o)
      z2 z3 t1 r3).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask3 z3 o]
    have hO3 : OptRewardInv (1 / 10000) (314 / 1000) (1 / 12000) (7 / 5) (p3.smdpOptions.get o) :=
      optRewardInv_mono (hP3.opt o) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU := smdpOptionModel_update_reward_inv (p3.smdpOptions.get o)
      (p3.optionsGammaAligned o) mask3 o (optTgt2.get o) beh2 z2 z3 t1 r3 16 (1 / 10000)
      (314 / 1000) (1 / 12000) (7 / 5) 0 17 hO3 (by rw [hR3]; norm_num)
      (fun i => by rw [hZ2 i, abs_zero]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact optRewardInv_mono hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hReal := t3_real_q_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3 beh2 tgt2
  dsimp only at hReal
  set realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
  set realRho := realTransitionWeight .retrace tgt2 beh2
  set realTgt := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
  set qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p3.actionValues p3.actionValueTraces z2 t1 realTgt).val
  set vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p3.stateValue p3.stateValueTrace z2 realTgt).val
  have hQZW : ∀ a : Fin 2, HeadZeroWeights (qRes.1.get a) := fun a => by
    rcases fin2_eq_or_eq_other t1 a with rfl | rfl
    · exact hReal.2.2.2.2.2.2.2.1 hZ2
    · exact hReal.2.2.2.2.2.1
  have hQRef : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value - refA a| ≤ 15 / 100 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · simp only [refA, ↓reduceIte]; exact hReal.2.2.2.1
      · simp only [refA, hNe, ↓reduceIte]; exact hReal.2.2.2.2.1
  have hVZW : HeadZeroWeights vRes.1 := hReal.2.2.2.2.2.2.2.2.2.2 hZ2
  have hPush := querySet_push_eq p3.queries probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
    (by rw [hP3.pop]; decide)
  set afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
    { learned with
      queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
  have hLap : p4 = (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask3)).1 := by
    have hF := smdpLearnAndPlan_fields p3 (v2OptionPolicy probeCfg mask3) inp3
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  have hALQ : afterLearn.queries =
      p3.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩) hML.2.2.2.1
  have hALPop : afterLearn.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hP3.pop]))
  have hPopAL : 0 < afterLearn.queries.populatedCount := by rw [hALPop]; decide
  have hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · simp only [refA, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [refA, hNe, ↓reduceIte]; split_ifs <;> norm_num
  have hALE0 : afterLearn.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨0, by decide⟩ (by rw [hP3.pop]; decide)).trans hP3.e0)
  have hALE1 : afterLearn.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨1, by decide⟩ (by rw [hP3.pop]; decide)).trans hP3.e1)
  have hALE2 : afterLearn.queries.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨2, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨2, by decide⟩ (by rw [hP3.pop]; decide)).trans hP3.e2)
  have hALE3 : afterLearn.queries.entries.get ⟨3, by decide⟩ = ⟨z2, t1⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨3, by decide⟩) hALQ).trans
      ((congrArg (fun idx => (p3.queries.push probeCfg.plannerConfig.queryCapacityPos
        ⟨z2, t1⟩).entries.get idx) (Fin.ext hP3.pop)).symm.trans hPush.2.2.2.1)
  have hALEnt : ∀ k : Fin 4, ZeroLatentVec
      (afterLearn.queries.entries.get ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩).latent := by
    intro k
    match k with
    | ⟨0, _⟩ => rw [hALE0]; exact hZ0
    | ⟨1, _⟩ => rw [hALE1]; exact hZ0
    | ⟨2, _⟩ => rw [hALE2]; exact hZ1
    | ⟨3, _⟩ => rw [hALE3]; exact hZ2
  have h0 : NoCueBkInv t1 refA (75 / 100) (15 / 100) (69 / 1000) afterLearn :=
    ⟨hALPop, hALEnt, hLTr, hLOpt, hVZW, hQZW, hReal.2.2.2.2.2.2.2.2.1, hQRef, hReal.2.1⟩
  have h1 := noCue_backup_step afterLearn mask3 t1 refA hRefAbs _ _ _
    (by norm_num) (by norm_num) h0
  have h2 := noCue_backup_step _ mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h1
  have h3 := noCue_backup_step _ mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h2
  have h4 := noCue_backup_step _ mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h3
  rw [hLap, runSmdpBackups_4_eq afterLearn (v2OptionPolicy probeCfg mask3) hPopAL]
  have hEv : ∀ a : Fin 2, numerical32 (((smdpDynaBackupStep (smdpDynaBackupStep
      (smdpDynaBackupStep (smdpDynaBackupStep afterLearn (v2OptionPolicy probeCfg mask3))
        (v2OptionPolicy probeCfg mask3)) (v2OptionPolicy probeCfg mask3))
      (v2OptionPolicy probeCfg mask3)).actionValues.get a).eval z4).value =
      numerical32 ((smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep
        (smdpDynaBackupStep afterLearn (v2OptionPolicy probeCfg mask3))
        (v2OptionPolicy probeCfg mask3)) (v2OptionPolicy probeCfg mask3))
      (v2OptionPolicy probeCfg mask3)).actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights _ z4 (h4.qZW a)
  refine ⟨?_, ?_⟩
  · rw [hEv t1, hEv (otherFin2 t1)]; linarith only [h4.gapH]
  · intro a; rw [hEv a]
    have hB := plan_q_abs_le_of_sub (h4.qRef a) (hRefAbs a); linarith only [hB]

end AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue
