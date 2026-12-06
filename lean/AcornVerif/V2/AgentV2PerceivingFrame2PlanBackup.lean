module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanStep

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent
open Acorn.V2.LatentActionModel
open Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
open AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
open AcornVerif.V2.AgentV2PerceivingFrame2PlanStep

private theorem list_sum16_abs_le (f : Fin 16 → ℚ) (M : ℚ) (h : ∀ i : Fin 16, |f i| ≤ M) :
    |((List.finRange 16).map f).sum| ≤ 16 * M := by
  have hL : ∀ xs : List (Fin 16), |(xs.map f).sum| ≤ (xs.length : ℚ) * M := by
    intro xs; induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hTri := abs_add_le (f i) (rest.map f).sum
      linarith only [hTri, h i, ih]
  have h16 := hL (List.finRange 16); rw [List.length_finRange] at h16; exact_mod_cast h16

def HeadZeroWeights (h : LinearHead 16) : Prop :=
  ∀ i : Fin 16, numerical32 (h.weights.get i).value = 0

def TraceZeroWeights (tr : LinearTrace 16) : Prop :=
  ∀ i : Fin 16, numerical32 (tr.weights.get i).value = 0

theorem headZeroWeights_initial : HeadZeroWeights (LinearHead.initial 16) := fun i => by
  rw [LinearHead.initial_weights, plan_vec_get_replicate]
  exact binary32_zero_numerical

theorem traceZeroWeights_initial : TraceZeroWeights (LinearTrace.zero 16) := fun i => by
  change numerical32 ((Vector.replicate 16 zeroTrace).get i).value = 0
  rw [plan_vec_get_replicate]
  exact binary32_zero_numerical

theorem linearHead_initial_bias_num :
    numerical32 (LinearHead.initial 16).bias.value = 0 := by
  rw [LinearHead.initial_bias]; exact binary32_zero_numerical

theorem linearTrace_zero_bias_num :
    numerical32 (LinearTrace.zero 16).bias.value = 0 :=
  binary32_zero_numerical

theorem maxValueScalar_interval (a b : ValueScalar) (lo hi : ℚ)
    (ha : lo ≤ numerical32 a.value ∧ numerical32 a.value ≤ hi)
    (hb : lo ≤ numerical32 b.value ∧ numerical32 b.value ≤ hi) :
    lo ≤ numerical32 (maxValueScalar a b).value ∧
      numerical32 (maxValueScalar a b).value ≤ hi := by
  unfold maxValueScalar; split <;> assumption

theorem updateStateTraceEntry_bias_bounds (tc rho : UnitProb) (prev : ModelTrace) (P : ℚ)
    (hTCLe : numerical32 tc.value ≤ 801 / 1000)
    (hPLo : -(1 / 1000) ≤ numerical32 prev.value)
    (hPHi : numerical32 prev.value ≤ P) (hPNN : 0 ≤ P) (hPLe : P ≤ 10) :
    let nxt := updateStateTraceEntry defaultPlannerGamma tc rho prev oneLatent
    (-(1 / 1000) : ℚ) ≤ numerical32 nxt.value ∧
      numerical32 nxt.value ≤ (4 / 5) * P + 1 + 1 / 50000 := by
  intro nxt
  have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
  have hRho := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds rho
  have hPB : |numerical32 prev.value| ≤ 10 := abs_le.mpr ⟨by linarith only [hPLo],
    by linarith only [hPHi, hPLe]⟩
  dsimp only [nxt]; unfold updateStateTraceEntry
  split
  · have hGNN : (0 : ℚ) ≤ 127 / 128 := by norm_num
    have hWG := Conversion.widen_finite _ defaultPlannerGamma.legal.1
    have hWGN := (numerical_widen_exact _ defaultPlannerGamma.legal.1).trans defaultPlannerGamma_num
    have hWTC := Conversion.widen_finite _ tc.legal.1
    have hWTCN := numerical_widen_exact _ tc.legal.1
    have hWP := Conversion.widen_finite _ prev.legal.1
    have hWPN := numerical_widen_exact _ prev.legal.1
    have hWR := Conversion.widen_finite _ rho.legal.1
    have hWRN := numerical_widen_exact _ rho.legal.1
    have hWF := Conversion.widen_finite _ oneLatent.legal.1
    have hWFN : numerical64 (Conversion.widen oneLatent.value) = 1 :=
      (numerical_widen_exact _ oneLatent.legal.1).trans binary32_one_numerical
    have hDecB : |numerical64 (Conversion.widen defaultPlannerGamma.value) *
        numerical64 (Conversion.widen tc.value)| ≤ 1 := by
      rw [hWGN, hWTCN, abs_mul, abs_of_nonneg hGNN, abs_of_nonneg hTC.1]; linarith only [hTC.2]
    have hDec := binary64_mul_finite_error _ _ hWG hWTC (le_trans hDecB (by norm_num))
    set dec := (Conversion.widen defaultPlannerGamma.value).mul (Conversion.widen tc.value)
    have hDecE : |numerical64 dec - (127 / 128) * numerical32 tc.value| ≤ 1 / 100000000 := by
      have h1 := hDec.2; rw [hWGN, hWTCN] at h1; exact le_trans h1 (by norm_num)
    have hDecAbs : |numerical64 dec| ≤ 2 :=
      le_trans (plan_q_abs_le_of_sub hDec.2 hDecB) (by norm_num)
    have hDPB : |numerical64 dec * numerical64 (Conversion.widen prev.value)| ≤ 20 := by
      rw [hWPN, abs_mul]
      exact le_trans (mul_le_mul hDecAbs hPB (abs_nonneg _) (by norm_num)) (by norm_num)
    have hDP := binary64_mul_finite_error dec _ hDec.1 hWP (le_trans hDPB (by norm_num))
    set dp := dec.mul (Conversion.widen prev.value)
    have hDPE : |numerical64 dp - (127 / 128) * numerical32 tc.value *
        numerical32 prev.value| ≤ 1 / 1000000 := by
      have hId : numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value =
          (numerical64 dp - numerical64 dec * numerical64 (Conversion.widen prev.value)) +
          (numerical64 dec - (127 / 128) * numerical32 tc.value) * numerical32 prev.value := by
        rw [hWPN]; ring
      rw [hId]
      have hT := abs_add_le
        (numerical64 dp - numerical64 dec * numerical64 (Conversion.widen prev.value))
        ((numerical64 dec - (127 / 128) * numerical32 tc.value) * numerical32 prev.value)
      have hP : |(numerical64 dec - (127 / 128) * numerical32 tc.value) *
          numerical32 prev.value| ≤ 10 / 100000000 := by
        rw [abs_mul]; exact le_trans (mul_le_mul hDecE hPB (abs_nonneg _) (by norm_num))
          (by norm_num)
      linarith only [hT, hDP.2, hP]
    have hCB : |numerical64 (Conversion.widen rho.value) *
        numerical64 (Conversion.widen oneLatent.value)| ≤ 1 := by
      rw [hWRN, hWFN, mul_one, abs_of_nonneg hRho.1]; exact hRho.2
    have hCur := binary64_mul_finite_error _ _ hWR hWF (le_trans hCB (by norm_num))
    set cur := (Conversion.widen rho.value).mul (Conversion.widen oneLatent.value)
    have hCurE : |numerical64 cur - numerical32 rho.value| ≤ 1 / 100000000 := by
      have h1 := hCur.2; rw [hWRN, hWFN, mul_one] at h1; exact le_trans h1 (by norm_num)
    have hExDP : |(127 / 128) * numerical32 tc.value * numerical32 prev.value| ≤ 10 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hGNN, abs_of_nonneg hTC.1]
      have h1 : (127 / 128 : ℚ) * numerical32 tc.value ≤ 1 := by linarith only [hTC.2]
      have h2 := mul_le_mul h1 hPB (abs_nonneg _) zero_le_one
      linarith only [h2]
    have hDPAbs : |numerical64 dp| ≤ 11 :=
      le_trans (plan_q_abs_le_of_sub hDPE hExDP) (by norm_num)
    have hCurAbs : |numerical64 cur| ≤ 2 :=
      le_trans (plan_q_abs_le_of_sub hCur.2 hCB) (by norm_num)
    have hSumB : |numerical64 dp + numerical64 cur| ≤ 13 :=
      le_trans (abs_add_le _ _) (by linarith only [hDPAbs, hCurAbs])
    have hAdd := binary64_add_finite_error dp cur hDP.1 hCur.1 (le_trans hSumB (by norm_num))
    set tot := dp.add cur
    have hTotE : |numerical64 tot - ((127 / 128) * numerical32 tc.value *
        numerical32 prev.value + numerical32 rho.value)| ≤ 2 / 1000000 := by
      have hId : numerical64 tot - ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
          numerical32 rho.value) =
          (numerical64 tot - (numerical64 dp + numerical64 cur)) +
          ((numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value) +
            (numerical64 cur - numerical32 rho.value)) := by ring
      rw [hId]
      have hT1 := abs_add_le (numerical64 tot - (numerical64 dp + numerical64 cur))
        ((numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value) +
          (numerical64 cur - numerical32 rho.value))
      have hT2 := abs_add_le
        (numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value)
        (numerical64 cur - numerical32 rho.value)
      linarith only [hT1, hT2, hAdd.2, hDPE, hCurE]
    have hTotAbs : |numerical64 tot| ≤ 14 :=
      le_trans (plan_q_abs_le_of_sub hAdd.2 hSumB) (by norm_num)
    have hNar := b64_narrow_err_64 tot hAdd.1 (le_trans hTotAbs (by norm_num))
    have hNarAbs : |numerical32 (Conversion.narrow tot)| ≤ 15 :=
      le_trans (plan_q_abs_le_of_sub hNar.2 hTotAbs) (by norm_num)
    rw [project_eq_of_abs_le_range traceRange 64
      (by rw [traceRange_bounds.1]) (by rw [traceRange_bounds.2]) _ hNar.1
      (le_trans hNarAbs (by norm_num))]
    have hApprox : |numerical32 (Conversion.narrow tot) -
        ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
          numerical32 rho.value)| ≤ 1 / 50000 := by
      have hId : numerical32 (Conversion.narrow tot) -
          ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
            numerical32 rho.value) =
          (numerical32 (Conversion.narrow tot) - numerical64 tot) +
          (numerical64 tot - ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
            numerical32 rho.value)) := by ring
      rw [hId]
      have hTri := abs_add_le (numerical32 (Conversion.narrow tot) - numerical64 tot)
        (numerical64 tot - ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
          numerical32 rho.value))
      linarith only [hTri, hNar.2, hTotE]
    have hGTcNN : 0 ≤ (127 / 128 : ℚ) * numerical32 tc.value := mul_nonneg hGNN hTC.1
    have hGTcLe : (127 / 128 : ℚ) * numerical32 tc.value ≤ 4 / 5 := by linarith only [hTCLe]
    have hProdLo : -(4 / 5) * (1 / 1000) ≤
        (127 / 128) * numerical32 tc.value * numerical32 prev.value := by
      have h1 := mul_le_mul_of_nonneg_left hPLo hGTcNN
      nlinarith only [h1, hGTcLe]
    have hProdHi : (127 / 128) * numerical32 tc.value * numerical32 prev.value ≤ (4 / 5) * P := by
      have h1 := mul_le_mul_of_nonneg_left hPHi hGTcNN
      have h2 := mul_le_mul_of_nonneg_right hGTcLe hPNN
      linarith only [h1, h2]
    have hA := abs_le.mp hApprox
    exact ⟨by linarith only [hA.1, hProdLo, hRho.1], by linarith only [hA.2, hProdHi, hRho.2]⟩
  · change -(1 / 1000) ≤ numerical32 Binary32.zero ∧ numerical32 Binary32.zero ≤ _
    rw [binary32_zero_numerical]
    exact ⟨by norm_num, by linarith only [hPNN]⟩

theorem linearHead_update_bounds (head : LinearHead 16) (z : LatentVec 16)
    (target : ValueScalar) (HW HB T : ℚ)
    (hW : ∀ i : Fin 16, |numerical32 (head.weights.get i).value| ≤ HW)
    (hB : |numerical32 head.bias.value| ≤ HB)
    (hT : |numerical32 target.value| ≤ T)
    (hHWLe : HW ≤ 2) (hHBLe : HB ≤ 10) (hTot : T + 16 * HW + HB ≤ 38) :
    let pred := head.eval z
    let upd := head.update defaultPlannerStepSize z target
    |numerical32 upd.bias.value -
      (numerical32 head.bias.value +
        (1 / 100) * (numerical32 target.value - numerical32 pred.value))| ≤ 1 / 30000 ∧
    (∀ i : Fin 16,
      |numerical32 (upd.weights.get i).value -
        (numerical32 (head.weights.get i).value +
          (1 / 100) * (numerical32 target.value - numerical32 pred.value) *
            numerical32 (z.get i).value)| ≤ 1 / 30000) ∧
    (ZeroLatentVec z → ∀ i : Fin 16,
      numerical32 (upd.weights.get i).value = numerical32 (head.weights.get i).value) ∧
    |numerical32 pred.value - (((List.finRange 16).map fun i =>
      numerical32 (head.weights.get i).value * numerical32 (z.get i).value).sum +
      numerical32 head.bias.value)| ≤ 1 / 50000 ∧
    (HeadZeroWeights head → numerical32 pred.value = numerical32 head.bias.value) := by
  intro pred upd
  have hHWNN : 0 ≤ HW := le_trans (abs_nonneg _) (hW ⟨0, by decide⟩)
  have hHBNN : 0 ≤ HB := le_trans (abs_nonneg _) hB
  have hPredApprox := linearHead_eval16_approx head z HW HB hHWNN
    (by linarith only [hHWLe]) (by linarith only [hHBLe]) hW hB
  have hPredSum := list_sum16_abs_le
    (fun i : Fin 16 => numerical32 (head.weights.get i).value * numerical32 (z.get i).value) HW
    (fun i => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hW i) (latentScalar_abs_le (z.get i))
        (abs_nonneg _) hHWNN)
  have hPredAbs : |numerical32 pred.value| ≤ 16 * HW + HB + 1 / 50000 :=
    plan_q_abs_le_of_sub hPredApprox (le_trans (abs_add_le _ _) (by linarith only [hPredSum, hB]))
  have hDiffB : |numerical32 target.value - numerical32 pred.value| ≤
      T + 16 * HW + HB + 1 / 50000 :=
    le_trans (abs_sub _ _) (by linarith only [hT, hPredAbs])
  have hErr := b64_sub32_approx target.value pred.value target.legal.1 pred.legal.1
    (by linarith only [hDiffB, hTot])
  set err64 := (Conversion.widen target.value).sub (Conversion.widen pred.value)
  have hErr40 : |numerical64 err64| ≤ 40 := by
    have h1 := plan_q_abs_le_of_sub hErr.2 hDiffB; linarith only [h1, hTot]
  refine ⟨?_, ?_, ?_, hPredApprox, fun hZW => linearHead_eval16_zeroWeights head z hZW⟩
  · change |numerical32 (head.update defaultPlannerStepSize z target).bias.value - _| ≤ _
    rw [LinearHead.update_bias_eq]
    have hU := updateBias64_approx err64 head.bias hErr.1 hErr40 (le_trans hB hHBLe)
    have hId : numerical32 (updateBias64 defaultPlannerStepSize err64 head.bias).value -
        (numerical32 head.bias.value +
          (1 / 100) * (numerical32 target.value - numerical32 pred.value)) =
        (numerical32 (updateBias64 defaultPlannerStepSize err64 head.bias).value -
          (numerical32 head.bias.value + (1 / 100) * numerical64 err64)) +
        (1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) := by
      ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (updateBias64 defaultPlannerStepSize err64 head.bias).value -
        (numerical32 head.bias.value + (1 / 100) * numerical64 err64))
      ((1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
    linarith only [hTri, hU, hErr.2]
  · intro i
    change |numerical32
      ((head.update defaultPlannerStepSize z target).weights.get i).value - _| ≤ _
    rw [LinearHead.update_weights_eq]
    have hU := updateWeight64_approx err64 (head.weights.get i) (z.get i).value
      hErr.1 hErr40 (le_trans (hW i) (by linarith only [hHWLe])) (z.get i).legal.1
      (le_trans (latentScalar_abs_le (z.get i)) (by norm_num))
    have hId : numerical32 (updateWeight64 defaultPlannerStepSize err64
          (head.weights.get i) (z.get i).value).value -
        (numerical32 (head.weights.get i).value +
          (1 / 100) * (numerical32 target.value - numerical32 pred.value) *
            numerical32 (z.get i).value) =
        (numerical32 (updateWeight64 defaultPlannerStepSize err64
          (head.weights.get i) (z.get i).value).value -
          (numerical32 (head.weights.get i).value +
            (1 / 100) * numerical64 err64 * numerical32 (z.get i).value)) +
        (1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) *
          numerical32 (z.get i).value := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (updateWeight64 defaultPlannerStepSize err64
        (head.weights.get i) (z.get i).value).value -
        (numerical32 (head.weights.get i).value +
          (1 / 100) * numerical64 err64 * numerical32 (z.get i).value))
      ((1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) *
        numerical32 (z.get i).value)
    have hP : |(1 / 100) * (numerical64 err64 -
        (numerical32 target.value - numerical32 pred.value)) *
        numerical32 (z.get i).value| ≤ 1 / 10000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hErr.2 (latentScalar_abs_le (z.get i)) (abs_nonneg _) (by norm_num)
      linarith only [h1]
    linarith only [hTri, hU, hP]
  · intro hZ i
    change numerical32 ((head.update defaultPlannerStepSize z target).weights.get i).value = _
    rw [LinearHead.update_weights_eq]
    exact updateWeight64_zero_dir err64 (head.weights.get i) (z.get i).value
      hErr.1 (by linarith only [hErr40]) (z.get i).legal.1 (hZ i)

theorem updateRealActionValues_bounds (tc : UnitProb)
    (heads : Vector (LinearHead 16) 2) (traces : Vector (LinearTrace 16) 2)
    (prevLat : LatentVec 16) (act : Fin 2) (target : ValueScalar)
    (HW HB TrW TrB T : ℚ)
    (hW : ∀ (a : Fin 2) (i : Fin 16), |numerical32 ((heads.get a).weights.get i).value| ≤ HW)
    (hB : ∀ a : Fin 2, |numerical32 (heads.get a).bias.value| ≤ HB)
    (hTW : ∀ (a : Fin 2) (i : Fin 16), |numerical32 ((traces.get a).weights.get i).value| ≤ TrW)
    (hTB : ∀ a : Fin 2, |numerical32 (traces.get a).bias.value| ≤ TrB)
    (hT : |numerical32 target.value| ≤ T)
    (hHWLe : HW ≤ 2) (hHBLe : HB ≤ 10) (hTWLe : TrW ≤ 3) (hTBLe : TrB ≤ 3)
    (hTot : T + 16 * HW + HB ≤ 38) :
    let res := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize tc
      heads traces prevLat act target).val
    let predAct := (heads.get act).eval prevLat
    (∀ a : Fin 2,
      |numerical32 (res.2.get a).bias.value -
        ((127 / 128) * numerical32 tc.value * numerical32 (traces.get a).bias.value +
          if a = act then 1 else 0)| ≤ 1 / 50000) ∧
    (∀ a : Fin 2, numerical32 (traces.get a).bias.value = 0 → a ≠ act →
      numerical32 (res.2.get a).bias.value = 0) ∧
    (∀ a : Fin 2, numerical32 (traces.get a).bias.value = 0 → a = act →
      numerical32 (res.2.get a).bias.value = 1) ∧
    (∀ (a : Fin 2) (i : Fin 16), numerical32 ((traces.get a).weights.get i).value = 0 →
      (a ≠ act ∨ numerical32 (prevLat.get i).value = 0) →
      numerical32 ((res.2.get a).weights.get i).value = 0) ∧
    (∀ (a : Fin 2) (i : Fin 16), numerical32 ((traces.get a).weights.get i).value = 0 →
      a = act → numerical32 ((res.2.get a).weights.get i).value =
        numerical32 (prevLat.get i).value) ∧
    (∀ a : Fin 2,
      |numerical32 (res.1.get a).bias.value -
        (numerical32 (heads.get a).bias.value +
          (1 / 100) * (numerical32 target.value - numerical32 predAct.value) *
            numerical32 (res.2.get a).bias.value)| ≤ 1 / 30000) ∧
    (∀ (a : Fin 2) (i : Fin 16),
      |numerical32 ((res.1.get a).weights.get i).value -
        (numerical32 ((heads.get a).weights.get i).value +
          (1 / 100) * (numerical32 target.value - numerical32 predAct.value) *
            numerical32 ((res.2.get a).weights.get i).value)| ≤ 1 / 30000) ∧
    (∀ (a : Fin 2) (i : Fin 16), numerical32 ((res.2.get a).weights.get i).value = 0 →
      numerical32 ((res.1.get a).weights.get i).value =
        numerical32 ((heads.get a).weights.get i).value) ∧
    |numerical32 predAct.value - (((List.finRange 16).map fun i =>
      numerical32 ((heads.get act).weights.get i).value * numerical32 (prevLat.get i).value).sum +
      numerical32 (heads.get act).bias.value)| ≤ 1 / 50000 ∧
    (HeadZeroWeights (heads.get act) →
      numerical32 predAct.value = numerical32 (heads.get act).bias.value) := by
  intro res predAct
  have hHWNN : 0 ≤ HW := le_trans (abs_nonneg _) (hW act ⟨0, by decide⟩)
  have hHBNN : 0 ≤ HB := le_trans (abs_nonneg _) (hB act)
  have hTWNN : 0 ≤ TrW := le_trans (abs_nonneg _) (hTW act ⟨0, by decide⟩)
  have hTBNN : 0 ≤ TrB := le_trans (abs_nonneg _) (hTB act)
  have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
  have hPredApprox := linearHead_eval16_approx (heads.get act) prevLat HW HB hHWNN
    (by linarith only [hHWLe]) (by linarith only [hHBLe]) (hW act) (hB act)
  have hPredSum := list_sum16_abs_le
    (fun i : Fin 16 => numerical32 ((heads.get act).weights.get i).value *
      numerical32 (prevLat.get i).value) HW
    (fun i => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hW act i) (latentScalar_abs_le (prevLat.get i))
        (abs_nonneg _) hHWNN)
  have hPredAbs : |numerical32 predAct.value| ≤ 16 * HW + HB + 1 / 50000 :=
    plan_q_abs_le_of_sub hPredApprox
      (le_trans (abs_add_le _ _) (by linarith only [hPredSum, hB act]))
  have hDiffB : |numerical32 target.value - numerical32 predAct.value| ≤
      T + 16 * HW + HB + 1 / 50000 :=
    le_trans (abs_sub _ _) (by linarith only [hT, hPredAbs])
  have hErr := b64_sub32_approx target.value predAct.value target.legal.1 predAct.legal.1
    (by linarith only [hDiffB, hTot])
  set err64 := (Conversion.widen target.value).sub (Conversion.widen predAct.value)
  have hErr40 : |numerical64 err64| ≤ 40 := by
    have h1 := plan_q_abs_le_of_sub hErr.2 hDiffB; linarith only [h1, hTot]
  have hPair : ∀ a : Fin 2,
      res.1.get a = (updateRealActionSliceCosted defaultPlannerGamma defaultPlannerStepSize tc
        (heads.get a) (traces.get a) prevLat (a.val == act.val) err64).val.1 ∧
      res.2.get a = (updateRealActionSliceCosted defaultPlannerGamma defaultPlannerStepSize tc
        (heads.get a) (traces.get a) prevLat (a.val == act.val) err64).val.2 := fun a => by
    constructor <;> (
      dsimp only [res]; unfold updateRealActionValuesCosted
      simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.mapFinIdx_val,
        CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
      rw [plan_vec_get_map, plan_vec_get_mapFinIdx]
      rfl)
  have hTrB : ∀ a : Fin 2, (res.2.get a).bias =
      updateActionTraceEntry defaultPlannerGamma tc (traces.get a).bias oneLatent
        (a.val == act.val) := fun a => by
    rw [(hPair a).2]
    simp only [updateRealActionSliceCosted, updateSliceScalarHeadCosted,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  have hTrW : ∀ (a : Fin 2) (i : Fin 16), (res.2.get a).weights.get i =
      updateActionTraceEntry defaultPlannerGamma tc ((traces.get a).weights.get i)
        (prevLat.get i) (a.val == act.val) := fun a i => by
    rw [(hPair a).2]
    simp only [updateRealActionSliceCosted, updateSliceScalarHeadCosted,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    rw [plan_vec_get_ofFn]
  have hHB' : ∀ a : Fin 2, (res.1.get a).bias =
      safeUpdateWeight64 defaultPlannerStepSize err64 (heads.get a).bias (res.2.get a).bias :=
    fun a => by
      rw [(hPair a).1, hTrB a]
      simp only [updateRealActionSliceCosted, updateSliceScalarHeadCosted,
        CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  have hHW' : ∀ (a : Fin 2) (i : Fin 16), (res.1.get a).weights.get i =
      safeUpdateWeight64 defaultPlannerStepSize err64 ((heads.get a).weights.get i)
        ((res.2.get a).weights.get i) := fun a i => by
    rw [(hPair a).1, hTrW a i]
    simp only [updateRealActionSliceCosted, updateSliceScalarHeadCosted,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    rw [plan_vec_get_ofFn, plan_vec_get_ofFn]
  have hBeq : ∀ a : Fin 2, (a.val == act.val) = decide (a = act) := fun a => by
    by_cases h : a = act
    · subst h; simp
    · have hNe : a.val ≠ act.val := fun hv => h (Fin.ext hv)
      simp [h, hNe]
  have hTrBApprox : ∀ a : Fin 2,
      |numerical32 (res.2.get a).bias.value -
        ((127 / 128) * numerical32 tc.value * numerical32 (traces.get a).bias.value +
          if a = act then 1 else 0)| ≤ 1 / 50000 := fun a => by
    rw [hTrB a, hBeq a]
    have hA := updateActionTraceEntry_approx tc (traces.get a).bias oneLatent (decide (a = act))
      (le_trans (hTB a) (by linarith only [hTBLe]))
    have hOne : numerical32 oneLatent.value = 1 := binary32_one_numerical
    rw [hOne] at hA
    by_cases h : a = act <;> simpa [h] using hA
  have hTrBAbs : ∀ a : Fin 2, |numerical32 (res.2.get a).bias.value| ≤ 5 := fun a => by
    have hA := hTrBApprox a
    have hProd : |(127 / 128) * numerical32 tc.value * numerical32 (traces.get a).bias.value| ≤
        TrB := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128),
        abs_of_nonneg hTC.1]
      have h1 : (127 / 128 : ℚ) * numerical32 tc.value ≤ 1 := by linarith only [hTC.2]
      simpa only [one_mul] using mul_le_mul h1 (hTB a) (abs_nonneg _) zero_le_one
    have hIf : |(if a = act then (1 : ℚ) else 0)| ≤ 1 := by split <;> norm_num
    have hEx : |(127 / 128) * numerical32 tc.value * numerical32 (traces.get a).bias.value +
        if a = act then 1 else 0| ≤ TrB + 1 :=
      le_trans (abs_add_le _ _) (by linarith only [hProd, hIf])
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1, hTBLe]
  have hTrWAbs : ∀ (a : Fin 2) (i : Fin 16), |numerical32 ((res.2.get a).weights.get i).value| ≤
      5 := fun a i => by
    rw [hTrW a i]
    have hA := updateActionTraceEntry_approx tc ((traces.get a).weights.get i) (prevLat.get i)
      (a.val == act.val) (le_trans (hTW a i) (by linarith only [hTWLe]))
    have hProd : |(127 / 128) * numerical32 tc.value *
        numerical32 ((traces.get a).weights.get i).value| ≤ TrW := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128),
        abs_of_nonneg hTC.1]
      have h1 : (127 / 128 : ℚ) * numerical32 tc.value ≤ 1 := by linarith only [hTC.2]
      simpa only [one_mul] using mul_le_mul h1 (hTW a i) (abs_nonneg _) zero_le_one
    have hIf : |(if (a.val == act.val) = true then numerical32 (prevLat.get i).value else 0)| ≤
        1 := by
      split
      · exact latentScalar_abs_le (prevLat.get i)
      · rw [abs_zero]; norm_num
    have hEx : |(127 / 128) * numerical32 tc.value *
        numerical32 ((traces.get a).weights.get i).value +
        if (a.val == act.val) = true then numerical32 (prevLat.get i).value else 0| ≤ TrW + 1 :=
      le_trans (abs_add_le _ _) (by linarith only [hProd, hIf])
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1, hTWLe]
  refine ⟨hTrBApprox, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPredApprox,
    fun hZW => linearHead_eval16_zeroWeights (heads.get act) prevLat hZW⟩
  · intro a h0 hNe
    rw [hTrB a]
    have hF : (a.val == act.val) = false := by rw [hBeq a]; simp [hNe]
    exact updateActionTraceEntry_zero_of_zero defaultPlannerGamma tc _ oneLatent _ h0 (Or.inl hF)
  · intro a h0 hEq
    rw [hTrB a, hBeq a, decide_eq_true hEq]
    exact (updateActionTraceEntry_from_zero_taken defaultPlannerGamma tc _ oneLatent h0).trans
      binary32_one_numerical
  · intro a i h0 hOr
    rw [hTrW a i]
    refine updateActionTraceEntry_zero_of_zero defaultPlannerGamma tc _ (prevLat.get i) _ h0 ?_
    rcases hOr with hNe | hZ
    · left; rw [hBeq a]; simp [hNe]
    · right; exact hZ
  · intro a i h0 hEq
    rw [hTrW a i, hBeq a, decide_eq_true hEq]
    exact updateActionTraceEntry_from_zero_taken defaultPlannerGamma tc _ (prevLat.get i) h0
  · intro a
    rw [hHB' a]
    have hU := safeUpdateWeight64_approx err64 (heads.get a).bias (res.2.get a).bias
      hErr.1 hErr40 (le_trans (hB a) hHBLe) (hTrBAbs a)
    have hId : numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 (heads.get a).bias
          (res.2.get a).bias).value -
        (numerical32 (heads.get a).bias.value +
          (1 / 100) * (numerical32 target.value - numerical32 predAct.value) *
            numerical32 (res.2.get a).bias.value) =
        (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 (heads.get a).bias
          (res.2.get a).bias).value -
          (numerical32 (heads.get a).bias.value +
            (1 / 100) * numerical64 err64 * numerical32 (res.2.get a).bias.value)) +
        (1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 predAct.value)) *
          numerical32 (res.2.get a).bias.value := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 (heads.get a).bias
        (res.2.get a).bias).value -
        (numerical32 (heads.get a).bias.value +
          (1 / 100) * numerical64 err64 * numerical32 (res.2.get a).bias.value))
      ((1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 predAct.value)) *
        numerical32 (res.2.get a).bias.value)
    have hP : |(1 / 100) * (numerical64 err64 -
        (numerical32 target.value - numerical32 predAct.value)) *
        numerical32 (res.2.get a).bias.value| ≤ 1 / 1000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hErr.2 (hTrBAbs a) (abs_nonneg _) (by norm_num)
      linarith only [h1]
    linarith only [hTri, hU, hP]
  · intro a i
    rw [hHW' a i]
    have hU := safeUpdateWeight64_approx err64 ((heads.get a).weights.get i)
      ((res.2.get a).weights.get i) hErr.1 hErr40 (le_trans (hW a i) (by linarith only [hHWLe]))
      (hTrWAbs a i)
    have hId : numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64
          ((heads.get a).weights.get i) ((res.2.get a).weights.get i)).value -
        (numerical32 ((heads.get a).weights.get i).value +
          (1 / 100) * (numerical32 target.value - numerical32 predAct.value) *
            numerical32 ((res.2.get a).weights.get i).value) =
        (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64
          ((heads.get a).weights.get i) ((res.2.get a).weights.get i)).value -
          (numerical32 ((heads.get a).weights.get i).value +
            (1 / 100) * numerical64 err64 * numerical32 ((res.2.get a).weights.get i).value)) +
        (1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 predAct.value)) *
          numerical32 ((res.2.get a).weights.get i).value := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64
        ((heads.get a).weights.get i) ((res.2.get a).weights.get i)).value -
        (numerical32 ((heads.get a).weights.get i).value +
          (1 / 100) * numerical64 err64 * numerical32 ((res.2.get a).weights.get i).value))
      ((1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 predAct.value)) *
        numerical32 ((res.2.get a).weights.get i).value)
    have hP : |(1 / 100) * (numerical64 err64 -
        (numerical32 target.value - numerical32 predAct.value)) *
        numerical32 ((res.2.get a).weights.get i).value| ≤ 1 / 1000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hErr.2 (hTrWAbs a i) (abs_nonneg _) (by norm_num)
      linarith only [h1]
    linarith only [hTri, hU, hP]
  · intro a i hZ
    rw [hHW' a i]
    exact safeUpdateWeight64_zero_dir err64 ((heads.get a).weights.get i)
      ((res.2.get a).weights.get i) hErr.1 (by linarith only [hErr40]) hZ

theorem updateRealStateValue_bounds (tc rho : UnitProb) (head : LinearHead 16)
    (trace : LinearTrace 16) (prevLat : LatentVec 16) (target : ValueScalar)
    (VW VB TrW TrB T : ℚ)
    (hTCLe : numerical32 tc.value ≤ 801 / 1000)
    (hW : ∀ i : Fin 16, |numerical32 (head.weights.get i).value| ≤ VW)
    (hB : |numerical32 head.bias.value| ≤ VB)
    (hTW : ∀ i : Fin 16, |numerical32 (trace.weights.get i).value| ≤ TrW)
    (hTBLo : -(1 / 1000) ≤ numerical32 trace.bias.value)
    (hTBHi : numerical32 trace.bias.value ≤ TrB) (hTBNN : 0 ≤ TrB)
    (hT : |numerical32 target.value| ≤ T)
    (hVWLe : VW ≤ 2) (hVBLe : VB ≤ 10) (hTWLe : TrW ≤ 3) (hTBLe : TrB ≤ 4)
    (hTot : T + 16 * VW + VB ≤ 38) :
    let res := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize tc rho
      head trace prevLat target).val
    let pred := head.eval prevLat
    (-(1 / 1000) ≤ numerical32 res.2.bias.value ∧
      numerical32 res.2.bias.value ≤ (4 / 5) * TrB + 1 + 1 / 50000) ∧
    (∀ i : Fin 16, |numerical32 (res.2.weights.get i).value| ≤ TrW + 1 + 1 / 50000) ∧
    (∀ i : Fin 16, numerical32 (trace.weights.get i).value = 0 →
      numerical32 (prevLat.get i).value = 0 →
      numerical32 (res.2.weights.get i).value = 0) ∧
    |numerical32 res.1.bias.value -
      (numerical32 head.bias.value +
        (1 / 100) * (numerical32 target.value - numerical32 pred.value) *
          numerical32 res.2.bias.value)| ≤ 1 / 30000 ∧
    (∀ i : Fin 16,
      |numerical32 (res.1.weights.get i).value -
        (numerical32 (head.weights.get i).value +
          (1 / 100) * (numerical32 target.value - numerical32 pred.value) *
            numerical32 (res.2.weights.get i).value)| ≤ 1 / 30000) ∧
    (∀ i : Fin 16, numerical32 (res.2.weights.get i).value = 0 →
      numerical32 (res.1.weights.get i).value = numerical32 (head.weights.get i).value) ∧
    |numerical32 pred.value - (((List.finRange 16).map fun i =>
      numerical32 (head.weights.get i).value * numerical32 (prevLat.get i).value).sum +
      numerical32 head.bias.value)| ≤ 1 / 50000 ∧
    (HeadZeroWeights head → numerical32 pred.value = numerical32 head.bias.value) := by
  intro res pred
  have hVWNN : 0 ≤ VW := le_trans (abs_nonneg _) (hW ⟨0, by decide⟩)
  have hVBNN : 0 ≤ VB := le_trans (abs_nonneg _) hB
  have hPredApprox := linearHead_eval16_approx head prevLat VW VB hVWNN
    (by linarith only [hVWLe]) (by linarith only [hVBLe]) hW hB
  have hPredSum := list_sum16_abs_le
    (fun i : Fin 16 =>
      numerical32 (head.weights.get i).value * numerical32 (prevLat.get i).value) VW
    (fun i => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hW i) (latentScalar_abs_le (prevLat.get i))
        (abs_nonneg _) hVWNN)
  have hPredAbs : |numerical32 pred.value| ≤ 16 * VW + VB + 1 / 50000 :=
    plan_q_abs_le_of_sub hPredApprox (le_trans (abs_add_le _ _) (by linarith only [hPredSum, hB]))
  have hDiffB : |numerical32 target.value - numerical32 pred.value| ≤
      T + 16 * VW + VB + 1 / 50000 :=
    le_trans (abs_sub _ _) (by linarith only [hT, hPredAbs])
  have hErr := b64_sub32_approx target.value pred.value target.legal.1 pred.legal.1
    (by linarith only [hDiffB, hTot])
  set err64 := (Conversion.widen target.value).sub (Conversion.widen pred.value)
  have hErr40 : |numerical64 err64| ≤ 40 := by
    have h1 := plan_q_abs_le_of_sub hErr.2 hDiffB; linarith only [h1, hTot]
  have hTrB : res.2.bias =
      updateStateTraceEntry defaultPlannerGamma tc rho trace.bias oneLatent := by
    dsimp only [res]; unfold updateRealStateValueCosted
    simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  have hTrW : ∀ i : Fin 16, res.2.weights.get i =
      updateStateTraceEntry defaultPlannerGamma tc rho (trace.weights.get i) (prevLat.get i) :=
    fun i => by
      dsimp only [res]; unfold updateRealStateValueCosted
      simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.mapSite_val,
        CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
      rw [plan_vec_get_ofFn]
  have hHB' : res.1.bias =
      safeUpdateWeight64 defaultPlannerStepSize err64 head.bias res.2.bias := by
    rw [hTrB]; dsimp only [res]; unfold updateRealStateValueCosted
    simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    rfl
  have hHW' : ∀ i : Fin 16, res.1.weights.get i =
      safeUpdateWeight64 defaultPlannerStepSize err64 (head.weights.get i) (res.2.weights.get i) :=
    fun i => by
      rw [hTrW i]; dsimp only [res]; unfold updateRealStateValueCosted
      simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.mapSite_val,
        CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
      rw [plan_vec_get_ofFn, plan_vec_get_ofFn]; rfl
  have hTrBB : -(1 / 1000) ≤ numerical32 res.2.bias.value ∧
      numerical32 res.2.bias.value ≤ (4 / 5) * TrB + 1 + 1 / 50000 := by
    rw [hTrB]
    exact updateStateTraceEntry_bias_bounds tc rho trace.bias TrB hTCLe hTBLo hTBHi hTBNN
      (by linarith only [hTBLe])
  have hTrBAbs : |numerical32 res.2.bias.value| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [hTrBB.1], by linarith only [hTrBB.2, hTBLe]⟩
  have hTrWB : ∀ i : Fin 16, |numerical32 (res.2.weights.get i).value| ≤ TrW + 1 + 1 / 50000 :=
    fun i => by
      rw [hTrW i]
      exact updateStateTraceEntry_abs_le tc rho (trace.weights.get i) (prevLat.get i) TrW
        (hTW i) (by linarith only [hTWLe])
  have hTrWAbs : ∀ i : Fin 16, |numerical32 (res.2.weights.get i).value| ≤ 5 := fun i =>
    by linarith only [hTrWB i, hTWLe]
  refine ⟨hTrBB, hTrWB, ?_, ?_, ?_, ?_, hPredApprox,
    fun hZW => linearHead_eval16_zeroWeights head prevLat hZW⟩
  · intro i hZ0 hZ1
    rw [hTrW i]
    exact updateStateTraceEntry_zero_of_zero defaultPlannerGamma tc rho _ _ hZ0 hZ1
  · rw [hHB']
    have hU := safeUpdateWeight64_approx err64 head.bias res.2.bias hErr.1 hErr40
      (le_trans hB hVBLe) hTrBAbs
    have hId : numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 head.bias
          res.2.bias).value -
        (numerical32 head.bias.value +
          (1 / 100) * (numerical32 target.value - numerical32 pred.value) *
            numerical32 res.2.bias.value) =
        (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 head.bias res.2.bias).value -
          (numerical32 head.bias.value +
            (1 / 100) * numerical64 err64 * numerical32 res.2.bias.value)) +
        (1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) *
          numerical32 res.2.bias.value := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 head.bias res.2.bias).value -
        (numerical32 head.bias.value +
          (1 / 100) * numerical64 err64 * numerical32 res.2.bias.value))
      ((1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) *
        numerical32 res.2.bias.value)
    have hP : |(1 / 100) * (numerical64 err64 -
        (numerical32 target.value - numerical32 pred.value)) *
        numerical32 res.2.bias.value| ≤ 1 / 1000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hErr.2 hTrBAbs (abs_nonneg _) (by norm_num)
      linarith only [h1]
    linarith only [hTri, hU, hP]
  · intro i
    rw [hHW' i]
    have hU := safeUpdateWeight64_approx err64 (head.weights.get i) (res.2.weights.get i)
      hErr.1 hErr40 (le_trans (hW i) (by linarith only [hVWLe])) (hTrWAbs i)
    have hId : numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64
          (head.weights.get i) (res.2.weights.get i)).value -
        (numerical32 (head.weights.get i).value +
          (1 / 100) * (numerical32 target.value - numerical32 pred.value) *
            numerical32 (res.2.weights.get i).value) =
        (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64
          (head.weights.get i) (res.2.weights.get i)).value -
          (numerical32 (head.weights.get i).value +
            (1 / 100) * numerical64 err64 * numerical32 (res.2.weights.get i).value)) +
        (1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) *
          numerical32 (res.2.weights.get i).value := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64
        (head.weights.get i) (res.2.weights.get i)).value -
        (numerical32 (head.weights.get i).value +
          (1 / 100) * numerical64 err64 * numerical32 (res.2.weights.get i).value))
      ((1 / 100) * (numerical64 err64 - (numerical32 target.value - numerical32 pred.value)) *
        numerical32 (res.2.weights.get i).value)
    have hP : |(1 / 100) * (numerical64 err64 -
        (numerical32 target.value - numerical32 pred.value)) *
        numerical32 (res.2.weights.get i).value| ≤ 1 / 1000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hErr.2 (hTrWAbs i) (abs_nonneg _) (by norm_num)
      linarith only [h1]
    linarith only [hTri, hU, hP]
  · intro i hZ
    rw [hHW' i]
    exact safeUpdateWeight64_zero_dir err64 (head.weights.get i) (res.2.weights.get i)
      hErr.1 (by linarith only [hErr40]) hZ

private theorem smdpDynaBackupStep_fields_of
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (pol : OptionPolicyFn probeCfg.plannerConfig.model)
    (hPop : 0 < state.queries.populatedCount)
    (pulled : Fin probeCfg.plannerConfig.queryCapacity ×
      LatentQuery probeCfg.plannerConfig.model.latentDim
        probeCfg.plannerConfig.model.actionCount ×
      QuerySet probeCfg.plannerConfig.model.latentDim
        probeCfg.plannerConfig.model.actionCount probeCfg.plannerConfig.queryCapacity)
    (hPulled : pulled = state.queries.nextPopulatedQuery hPop)
    (q : LatentQuery probeCfg.plannerConfig.model.latentDim
      probeCfg.plannerConfig.model.actionCount) (hQ : q = pulled.2.1)
    (primPred : TransitionPrediction probeCfg.plannerConfig.model.latentDim)
    (hPP : primPred = ((state.transitions.get q.action).predictCosted q.latent).val)
    (vNextPrim : ValueScalar)
    (hVN : vNextPrim = (state.stateValue.evalCosted primPred.nextLatent).val)
    (primTarget : ValueScalar)
    (hPT : primTarget = bellmanTarget probeCfg.plannerConfig.gamma primPred.reward vNextPrim)
    (opt : Fin probeCfg.plannerConfig.model.optionCount)
    (hOpt : opt = ⟨state.totalBackups.toNat % probeCfg.plannerConfig.model.optionCount,
      Nat.mod_lt _ (by decide)⟩)
    (optPred : SmdpOptionPrediction probeCfg.plannerConfig.model.latentDim
      (state.smdpOptions.get opt).gamma)
    (hOP : optPred = ((state.smdpOptions.get opt).expectedPredictCosted q.latent
      (pol opt q.latent)).val)
    (optTarget : ValueScalar)
    (hOT : optTarget = (smdpBellmanTargetCosted state.stateValue optPred).val)
    (jointTarget : ValueScalar) (hJT : jointTarget = maxValueScalar primTarget optTarget) :
    let next := smdpDynaBackupStep state pol
    next.transitions = state.transitions ∧
    next.smdpOptions = state.smdpOptions ∧
    next.stateValueTrace = state.stateValueTrace ∧
    next.actionValueTraces = state.actionValueTraces ∧
    next.track = state.track ∧
    next.queries = pulled.2.2 ∧
    next.actionValues.get q.action =
      (state.actionValues.get q.action).update probeCfg.plannerConfig.planStepSize
        q.latent primTarget ∧
    (∀ a : Fin 2, a ≠ q.action → next.actionValues.get a = state.actionValues.get a) ∧
    next.stateValue = state.stateValue.update probeCfg.plannerConfig.planStepSize
      q.latent jointTarget := by
  intro next
  have hOptRes : (smdpOptionBackupCosted state pol q.latent).val.1 = optTarget ∧
      (smdpOptionBackupCosted state pol q.latent).val.2.2 = true := by
    unfold smdpOptionBackupCosted
    have hPos : (0 : Nat) < probeCfg.plannerConfig.model.optionCount := by decide
    rw [CostedWith.dite_val, dite_eq_left hPos]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    refine ⟨?_, trivial⟩
    subst hOT; subst hOP; subst hOpt; rfl
  have hStep : next =
      { state with
        queries := pulled.2.2
        stateValue := state.stateValue.update probeCfg.plannerConfig.planStepSize
          q.latent jointTarget
        actionValues := state.actionValues.set q.action.val
          ((state.actionValues.get q.action).update probeCfg.plannerConfig.planStepSize
            q.latent primTarget)
          q.action.isLt
        optionValues := (smdpOptionBackupCosted state pol q.latent).val.2.1
        totalBackups := state.totalBackups + 1 } := by
    dsimp only [next, smdpDynaBackupStep, smdpDynaBackupStepCosted]
    rw [CostedWith.dite_val, dite_eq_left hPop]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    rw [← hPulled]
    subst hQ
    rw [← hPP, ← hVN, hOptRes.2, hOptRes.1, ← hPT, ← hJT]
    rfl
  rw [hStep]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · exact plan_vec_get_set_eq state.actionValues q.action q.action _ rfl
  · intro a hNe
    exact plan_vec_get_set_ne state.actionValues q.action a _ (fun h => hNe (Fin.ext h))

theorem smdpDynaBackupStep_fields
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (pol : OptionPolicyFn probeCfg.plannerConfig.model)
    (hPop : 0 < state.queries.populatedCount) :
    let next := smdpDynaBackupStep state pol
    let pulled := state.queries.nextPopulatedQuery hPop
    let q := pulled.2.1
    let primPred := ((state.transitions.get q.action).predictCosted q.latent).val
    let vNextPrim := state.stateValue.eval primPred.nextLatent
    let primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
    let opt : Fin 4 := ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
    let optPred := ((state.smdpOptions.get opt).expectedPredictCosted q.latent
      (pol opt q.latent)).val
    let optTarget := (smdpBellmanTargetCosted state.stateValue optPred).val
    let jointTarget := maxValueScalar primTarget optTarget
    next.transitions = state.transitions ∧
    next.smdpOptions = state.smdpOptions ∧
    next.stateValueTrace = state.stateValueTrace ∧
    next.actionValueTraces = state.actionValueTraces ∧
    next.track = state.track ∧
    next.queries = pulled.2.2 ∧
    next.actionValues.get q.action =
      (state.actionValues.get q.action).update defaultPlannerStepSize q.latent primTarget ∧
    (∀ a : Fin 2, a ≠ q.action → next.actionValues.get a = state.actionValues.get a) ∧
    next.stateValue = state.stateValue.update defaultPlannerStepSize q.latent jointTarget :=
  smdpDynaBackupStep_fields_of state pol hPop _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

theorem smdpDynaBackupStep_populatedCount
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (pol : OptionPolicyFn probeCfg.plannerConfig.model)
    (hPop : 0 < state.queries.populatedCount) :
    (smdpDynaBackupStep state pol).queries.populatedCount = state.queries.populatedCount := by
  have hF := smdpDynaBackupStep_fields state pol hPop
  rw [hF.2.2.2.2.2.1]
  exact QuerySet.nextPopulatedQuery_populatedCount state.queries hPop

theorem runSmdpBackups_4_eq (state : SmdpPlannerState probeCfg.plannerConfig)
    (pol : OptionPolicyFn probeCfg.plannerConfig.model)
    (hPop : 0 < state.queries.populatedCount) :
    let step := fun s => smdpDynaBackupStep s pol
    (runSmdpBackups 4 state pol).1 = step (step (step (step state))) := by
  intro step
  have hP1 : 0 < (step state).queries.populatedCount := by
    rw [smdpDynaBackupStep_populatedCount state pol hPop]; exact hPop
  have hP2 : 0 < (step (step state)).queries.populatedCount := by
    rw [smdpDynaBackupStep_populatedCount (step state) pol hP1]; exact hP1
  have hP3 : 0 < (step (step (step state))).queries.populatedCount := by
    rw [smdpDynaBackupStep_populatedCount (step (step state)) pol hP2]; exact hP2
  have hOne : ∀ (s : SmdpPlannerState probeCfg.plannerConfig) (n : Nat),
      0 < s.queries.populatedCount →
      (CostedWith.dite (0 < s.queries.populatedCount)
        (fun _ => do let next ← smdpDynaBackupStepCosted s pol; CostedWith.pure (next, n + 1))
        (fun _ => CostedWith.pure (s, n))).val = (step s, n + 1) := fun s n hP => by
    rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]
    rfl
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hR : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hR]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hOne state 0 hPop, hOne (step state) 1 hP1,
    hOne (step (step state)) 2 hP2, hOne (step (step (step state))) 3 hP3]

theorem smdpModelLearn_fields (state : SmdpPlannerState probeCfg.plannerConfig)
    (inp : SmdpTransitionInput probeCfg.plannerConfig.model) :
    let learned := (smdpModelLearnCosted state inp).val
    learned.transitions.get inp.action =
      ((state.transitions.get inp.action).updateCosted defaultPlannerStepSize
        inp.prevLatent inp.nextLatent inp.reward).val ∧
    (∀ a : Fin 2, a ≠ inp.action → learned.transitions.get a = state.transitions.get a) ∧
    (∀ opt : Fin 4, learned.smdpOptions.get opt =
      ((state.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda
        defaultPlannerStepSize (inp.optionTargetProbs.get opt) inp.behaviorProb
        (inp.optionTermProbs.get opt) (inp.optionNextPolicies.get opt)
        inp.prevLatent inp.nextLatent inp.action inp.reward).val) ∧
    learned.queries = state.queries ∧
    learned.stateValue = state.stateValue ∧
    learned.stateValueTrace = state.stateValueTrace ∧
    learned.actionValues = state.actionValues ∧
    learned.actionValueTraces = state.actionValueTraces ∧
    learned.track = advanceTrack state.track inp.optionTermProbs inp.trackEvent := by
  intro learned
  simp only [learned, smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
    CostedWith.attach_val, CostedWith.mapFinIdx_val, CostedWith.mapVector_val, CostedWith.op_val]
  refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact plan_vec_get_set_eq state.transitions inp.action inp.action _ rfl
  · intro a hNe
    exact plan_vec_get_set_ne state.transitions inp.action a _ (fun h => hNe (Fin.ext h))
  · intro opt
    exact plan_vec_get_mapFinIdx state.smdpOptions
      (fun idx optModel bound =>
        let optIdx : Fin probeCfg.plannerConfig.model.optionCount := ⟨idx, bound⟩
        (optModel.updateCosted probeCfg.plannerConfig.model.traceMode
          probeCfg.plannerConfig.model.lambda probeCfg.plannerConfig.model.stepSize
          (inp.optionTargetProbs.get optIdx) inp.behaviorProb
          (inp.optionTermProbs.get optIdx) (inp.optionNextPolicies.get optIdx)
          inp.prevLatent inp.nextLatent inp.action inp.reward).val) opt

theorem smdpLearnAndPlan_fields (state : SmdpPlannerState probeCfg.plannerConfig)
    (pol : OptionPolicyFn probeCfg.plannerConfig.model)
    (inp : SmdpTransitionInput probeCfg.plannerConfig.model) :
    let learned := (smdpModelLearnCosted state inp).val
    let recordedQueries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos
      ⟨inp.prevLatent, inp.action⟩
    let vNextReal := learned.stateValue.eval inp.nextLatent
    let realTarget := bellmanTarget defaultPlannerGamma inp.reward vNextReal
    let realRho := realTransitionWeight .retrace inp.targetProb inp.behaviorProb
    let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda inp.targetProb inp.behaviorProb
    let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
      learned.actionValues learned.actionValueTraces inp.prevLatent inp.action realTarget).val
    let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
      realRho learned.stateValue learned.stateValueTrace inp.prevLatent realTarget).val
    let afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
      { learned with
        queries := recordedQueries
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 }
    (smdpLearnAndPlanCosted state pol inp).val.1 = (runSmdpBackups 4 afterLearn pol).1 := by
  simp only [smdpLearnAndPlanCosted, runSmdpBackups, LinearHead.eval,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  rfl

private theorem smdpDynaBackupStep_target_bounds_of
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (mask : ActionMask probeCfg.maxActions)
    (DW RIn ROut B RW RB OW OB OTrW OTrB VW VB : ℚ)
    (q : LatentQuery 16 2)
    (opt : Fin 4)
    (hTrans : TransInv DW RIn ROut B RW RB (state.transitions.get q.action))
    (hOpt : OptRewardInv OW OB OTrW OTrB (state.smdpOptions.get opt))
    (hVW : ∀ i : Fin 16, |numerical32 (state.stateValue.weights.get i).value| ≤ VW)
    (hVB : |numerical32 state.stateValue.bias.value| ≤ VB)
    (hSmall : DW + (16 * RIn + 1 / 1000000) * ROut + B ≤ 3 / 50)
    (hRInLe : RIn ≤ 1 / 8) (hRWLe : RW ≤ 1) (hRBLe : RB ≤ 5)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1) (hOBLe : OB ≤ 5)
    (hVWLe : VW ≤ 1) (hVBLe : VB ≤ 5)
    (primPred : TransitionPrediction 16)
    (hPP : primPred = ((state.transitions.get q.action).predictCosted q.latent).val)
    (vNextPrim : ValueScalar) (hVN : vNextPrim = state.stateValue.eval primPred.nextLatent)
    (primTarget : ValueScalar)
    (hPT : primTarget = bellmanTarget defaultPlannerGamma primPred.reward vNextPrim)
    (optPred : SmdpOptionPrediction 16 (state.smdpOptions.get opt).gamma)
    (hOP : optPred = ((state.smdpOptions.get opt).expectedPredictCosted q.latent
      (v2OptionPolicy probeCfg mask opt q.latent)).val)
    (optTarget : ValueScalar)
    (hOT : optTarget = (smdpBellmanTargetCosted state.stateValue optPred).val)
    (jointTarget : ValueScalar) (hJT : jointTarget = maxValueScalar primTarget optTarget) :
    (∀ i : Fin 16, |numerical32 (primPred.nextLatent.get i).value| ≤ 1 / 14) ∧
    |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
      numerical32 ((state.transitions.get q.action).rewardWeights.get i).value *
        numerical32 (q.latent.get i).value).sum +
      numerical32 (state.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 ∧
    |numerical32 vNextPrim.value| ≤ (16 / 14) * VW + VB + 1 / 50000 ∧
    |numerical32 vNextPrim.value - numerical32 state.stateValue.bias.value| ≤
      (16 / 14) * VW + 1 / 50000 ∧
    |numerical32 primTarget.value - (numerical32 primPred.reward.value +
      (127 / 128) * numerical32 vNextPrim.value)| ≤ 1 / 50000 ∧
    |numerical32 optTarget.value| ≤ (16 * OW + OB) + (16 * VW + VB) + 1 / 10000 ∧
    |numerical32 jointTarget.value| ≤
      max (16 * RW + RB + (16 / 14) * VW + VB + 1 / 10000)
        ((16 * OW + OB) + (16 * VW + VB) + 1 / 10000) := by
  have hVWNN : 0 ≤ VW := le_trans (abs_nonneg _) (hVW ⟨0, by decide⟩)
  have hVBNN : 0 ≤ VB := le_trans (abs_nonneg _) hVB
  have hRWNN : 0 ≤ RW := le_trans (abs_nonneg _) (hTrans.rewW ⟨0, by decide⟩)
  have hRBNN : 0 ≤ RB := le_trans (abs_nonneg _) hTrans.rewB
  have hTP : (∀ i : Fin 16, |numerical32 (primPred.nextLatent.get i).value| ≤ 1 / 14) ∧
      |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 ((state.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum +
        numerical32 (state.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 := by
    rw [hPP]
    exact transitionSlice_predict_bounds (state.transitions.get q.action) q.latent
      DW RIn ROut B RW RB hTrans hSmall (by linarith only [hRInLe])
      (by linarith only [hRWLe]) (by linarith only [hRBLe])
  have hVP : |numerical32 vNextPrim.value - (((List.finRange 16).map fun i =>
      numerical32 (state.stateValue.weights.get i).value *
        numerical32 (primPred.nextLatent.get i).value).sum +
      numerical32 state.stateValue.bias.value)| ≤ 1 / 50000 := by
    rw [hVN]
    exact linearHead_eval16_approx state.stateValue primPred.nextLatent VW VB hVWNN
      (by linarith only [hVWLe]) (by linarith only [hVBLe]) hVW hVB
  have hVSum := list_sum16_abs_le
    (fun i : Fin 16 => numerical32 (state.stateValue.weights.get i).value *
      numerical32 (primPred.nextLatent.get i).value) ((1 / 14) * VW)
    (fun i => by
      rw [abs_mul]
      have h1 : |numerical32 (state.stateValue.weights.get i).value| *
          |numerical32 (primPred.nextLatent.get i).value| ≤ VW * (1 / 14) :=
        mul_le_mul (hVW i) (hTP.1 i) (abs_nonneg _) hVWNN
      have h2 : VW * (1 / 14 : ℚ) = (1 / 14) * VW := by ring
      exact h2 ▸ h1)
  have hVDiff : |numerical32 vNextPrim.value - numerical32 state.stateValue.bias.value| ≤
      (16 / 14) * VW + 1 / 50000 := by
    have hId : numerical32 vNextPrim.value - numerical32 state.stateValue.bias.value =
        (numerical32 vNextPrim.value - (((List.finRange 16).map fun i =>
          numerical32 (state.stateValue.weights.get i).value *
            numerical32 (primPred.nextLatent.get i).value).sum +
          numerical32 state.stateValue.bias.value)) +
        ((List.finRange 16).map fun i =>
          numerical32 (state.stateValue.weights.get i).value *
            numerical32 (primPred.nextLatent.get i).value).sum := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 vNextPrim.value - (((List.finRange 16).map fun i =>
        numerical32 (state.stateValue.weights.get i).value *
          numerical32 (primPred.nextLatent.get i).value).sum +
        numerical32 state.stateValue.bias.value))
      ((List.finRange 16).map fun i =>
        numerical32 (state.stateValue.weights.get i).value *
          numerical32 (primPred.nextLatent.get i).value).sum
    have hAdd := add_le_add hVP hVSum
    have hLe : 1 / 50000 + 16 * (1 / 14 * VW) = (16 / 14) * VW + 1 / 50000 := by ring
    exact le_trans hTri (hLe ▸ hAdd)
  have hVAbs : |numerical32 vNextPrim.value| ≤ (16 / 14) * VW + VB + 1 / 50000 := by
    have h1 := plan_q_abs_le_of_sub hVDiff hVB; linarith only [h1]
  have hRewSum := list_sum16_abs_le
    (fun i : Fin 16 => numerical32 ((state.transitions.get q.action).rewardWeights.get i).value *
      numerical32 (q.latent.get i).value) RW
    (fun i => by
      rw [abs_mul]
      have hW := hTrans.rewW i
      change |numerical32 ((state.transitions.get q.action).rewardWeights.get i).value| ≤ RW at hW
      have h1 := mul_le_mul hW (latentScalar_abs_le (q.latent.get i)) (abs_nonneg _) hRWNN
      linarith only [h1])
  have hRewB : |numerical32 (state.transitions.get q.action).rewardBias.value| ≤ RB := hTrans.rewB
  have hRewAbs : |numerical32 primPred.reward.value| ≤ 16 * RW + RB + 1 / 50000 :=
    plan_q_abs_le_of_sub hTP.2 (le_trans (abs_add_le _ _) (add_le_add hRewSum hRewB))
  have hBT : |numerical32 primTarget.value - (numerical32 primPred.reward.value +
      (127 / 128) * numerical32 vNextPrim.value)| ≤ 1 / 50000 := by
    rw [hPT]
    exact bellmanTarget_approx primPred.reward vNextPrim
      (by linarith only [hRewAbs, hRWLe, hRBLe]) (by linarith only [hVAbs, hVWLe, hVBLe])
  have hPrimAbs : |numerical32 primTarget.value| ≤
      16 * RW + RB + (16 / 14) * VW + VB + 1 / 10000 := by
    have hEx : |numerical32 primPred.reward.value + (127 / 128) * numerical32 vNextPrim.value| ≤
        16 * RW + RB + (16 / 14) * VW + VB + 2 / 50000 := by
      have h1 := abs_add_le (numerical32 primPred.reward.value)
        ((127 / 128) * numerical32 vNextPrim.value)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)] at h1
      linarith only [h1, hRewAbs, hVAbs, hVWNN, hVBNN]
    have h2 := plan_q_abs_le_of_sub hBT hEx; linarith only [h2]
  have hOptRew : |numerical32 optPred.reward.value| ≤ 16 * OW + OB + 1 / 50000 := by
    rw [hOP]
    exact smdpOptionModel_expectedPredict_reward_abs_le (state.smdpOptions.get opt)
      mask opt q.latent OW OB OTrW OTrB hOpt hOWNN
      (by linarith only [hOWLe]) (by linarith only [hOBLe])
  have hOptTgt : |numerical32 optTarget.value| ≤
      (16 * OW + OB + 1 / 50000) + 16 * VW + VB + 1 / 20000 := by
    rw [hOT]
    exact smdpBellmanTarget_abs_le state.stateValue optPred
      (16 * OW + OB + 1 / 50000) VW VB hVWNN
      (by linarith only [hOWLe, hOBLe, hVWLe, hVBLe]) hOptRew hVW hVB
  have hOptAbs : |numerical32 optTarget.value| ≤ (16 * OW + OB) + (16 * VW + VB) + 1 / 10000 := by
    linarith only [hOptTgt]
  refine ⟨hTP.1, hTP.2, hVAbs, hVDiff, hBT, hOptAbs, ?_⟩
  rw [hJT]
  exact maxValueScalar_abs_le primTarget optTarget _
    (le_trans hPrimAbs (le_max_left _ _)) (le_trans hOptAbs (le_max_right _ _))

theorem smdpDynaBackupStep_target_bounds
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (mask : ActionMask probeCfg.maxActions)
    (hPop : 0 < state.queries.populatedCount)
    (DW RIn ROut B RW RB OW OB OTrW OTrB VW VB : ℚ)
    (hTrans : TransInv DW RIn ROut B RW RB
      (state.transitions.get (state.queries.nextPopulatedQuery hPop).2.1.action))
    (hOpt : OptRewardInv OW OB OTrW OTrB
      (state.smdpOptions.get ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩))
    (hVW : ∀ i : Fin 16, |numerical32 (state.stateValue.weights.get i).value| ≤ VW)
    (hVB : |numerical32 state.stateValue.bias.value| ≤ VB)
    (hSmall : DW + (16 * RIn + 1 / 1000000) * ROut + B ≤ 3 / 50)
    (hRInLe : RIn ≤ 1 / 8) (hRWLe : RW ≤ 1) (hRBLe : RB ≤ 5)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1) (hOBLe : OB ≤ 5)
    (hVWLe : VW ≤ 1) (hVBLe : VB ≤ 5) :
    let q := (state.queries.nextPopulatedQuery hPop).2.1
    let primPred := ((state.transitions.get q.action).predictCosted q.latent).val
    let vNextPrim := state.stateValue.eval primPred.nextLatent
    let primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
    let opt : Fin 4 := ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
    let optPred := ((state.smdpOptions.get opt).expectedPredictCosted q.latent
      (v2OptionPolicy probeCfg mask opt q.latent)).val
    let optTarget := (smdpBellmanTargetCosted state.stateValue optPred).val
    let jointTarget := maxValueScalar primTarget optTarget
    (∀ i : Fin 16, |numerical32 (primPred.nextLatent.get i).value| ≤ 1 / 14) ∧
    |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
      numerical32 ((state.transitions.get q.action).rewardWeights.get i).value *
        numerical32 (q.latent.get i).value).sum +
      numerical32 (state.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 ∧
    |numerical32 vNextPrim.value| ≤ (16 / 14) * VW + VB + 1 / 50000 ∧
    |numerical32 vNextPrim.value - numerical32 state.stateValue.bias.value| ≤
      (16 / 14) * VW + 1 / 50000 ∧
    |numerical32 primTarget.value - (numerical32 primPred.reward.value +
      (127 / 128) * numerical32 vNextPrim.value)| ≤ 1 / 50000 ∧
    |numerical32 optTarget.value| ≤ (16 * OW + OB) + (16 * VW + VB) + 1 / 10000 ∧
    |numerical32 jointTarget.value| ≤
      max (16 * RW + RB + (16 / 14) * VW + VB + 1 / 10000)
        ((16 * OW + OB) + (16 * VW + VB) + 1 / 10000) :=
  smdpDynaBackupStep_target_bounds_of state mask DW RIn ROut B RW RB OW OB OTrW OTrB VW VB
    _ _ hTrans hOpt hVW hVB hSmall hRInLe hRWLe hRBLe hOWNN hOWLe hOBLe hVWLe hVBLe
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

end AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup
