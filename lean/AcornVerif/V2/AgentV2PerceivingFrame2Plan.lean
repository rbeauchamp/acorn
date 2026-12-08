module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Plan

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
open AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue

private theorem q_mul_le_of_one {a b M : ℚ} (ha : a ≤ M) (hb : b ≤ 1) (hb0 : 0 ≤ b) (hM : 0 ≤ M) :
    a * b ≤ M :=
  (mul_le_mul ha hb hb0 hM).trans (le_of_eq (mul_one M))

private theorem q_abs_add_mid {a b c e1 e2 : ℚ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) : |a - c| ≤ e1 + e2 := by
  rw [← sub_add_sub_cancel a b c]
  exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

private theorem q_list_sum16_sub_abs_le {f g : Fin 16 → ℚ} {B B' : ℚ}
    (h : ∀ i : Fin 16, |f i - g i| ≤ B) (hLe : 16 * B ≤ B') :
    |((List.finRange 16).map f).sum - ((List.finRange 16).map g).sum| ≤ B' := by
  rw [plan_list_sum16_sub]
  exact le_trans (plan_list_sum16_abs_le (fun i => f i - g i) B h) hLe

private theorem q_list_sum16_sub_mul_abs_le {f g : Fin 16 → ℚ} {c B B' : ℚ}
    (h : ∀ i : Fin 16, |f i - c * g i| ≤ B) (hLe : 16 * B ≤ B') :
    |((List.finRange 16).map f).sum - c * ((List.finRange 16).map g).sum| ≤ B' := by
  rw [← plan_list_sum16_mul_const, plan_list_sum16_sub]
  exact le_trans (plan_list_sum16_abs_le (fun i => f i - c * g i) B h) hLe

private theorem q_eval_gap {ev s b bo : ℚ}
    (h1 : ev - (s + b) ≤ 1 / 50000) (hDot : s ≤ -(312 / 1000))
    (hBD : b - bo ≤ 211 / 1000 + 12 / 1000 + 12 / 1000 + 142 / 10000 + 16 / 1000) :
    45 / 1000 ≤ bo - ev := by
  have hSum := add_le_add (add_le_add h1 hDot) hBD
  have hRe : (ev - (s + b) + s + (b - bo)) = -(bo - ev) := by abel
  rw [hRe] at hSum
  exact le_trans (by decide +kernel) (neg_le.mp hSum)

private theorem q_wc_prim_diff {pt rp vn rb qa ref dQ VW VB : ℚ}
    (h1 : |pt - (rp + (127 / 128) * vn)| ≤ 1 / 50000)
    (h2 : |rp - rb| ≤ 1 / 50000) (h3 : |rb - ref| ≤ 1 / 1000)
    (h4 : |qa - ref| ≤ dQ) (h5 : |vn| ≤ (16 / 14) * VW + VB + 1 / 50000)
    (hVWNN : 0 ≤ VW) (hVBNN : 0 ≤ VB) :
    |pt - qa| ≤ dQ + (16 / 14) * VW + VB + 1 / 500 := by
  have hId : pt - qa =
      ((pt - (rp + (127 / 128) * vn)) + (rp - rb)) +
      ((rb - ref) - (qa - ref)) + (127 / 128) * vn := by
    rw [sub_sub_sub_cancel_right, add_assoc (pt - (rp + (127 / 128) * vn)),
      sub_add_sub_cancel, add_right_comm, sub_add_eq_sub_sub, sub_add_cancel,
      sub_add_sub_cancel]
  rw [hId]
  have hT1 := abs_add_le (((pt - (rp + (127 / 128) * vn)) + (rp - rb)) +
    ((rb - ref) - (qa - ref))) ((127 / 128) * vn)
  have hT2 := abs_add_le ((pt - (rp + (127 / 128) * vn)) + (rp - rb)) ((rb - ref) - (qa - ref))
  have hT3 := abs_add_le (pt - (rp + (127 / 128) * vn)) (rp - rb)
  have hT4 := abs_sub (rb - ref) (qa - ref)
  rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 127 / 128)] at hT1
  have hVNNN : 0 ≤ (16 / 14 : ℚ) * VW + VB + 1 / 50000 :=
    add_nonneg (add_nonneg (mul_nonneg (by decide +kernel) hVWNN) hVBNN) (by decide +kernel)
  have h127 : (127 / 128 : ℚ) * |vn| ≤ (16 / 14) * VW + VB + 1 / 50000 :=
    le_trans (mul_le_mul_of_nonneg_left h5 (by decide +kernel))
      (mul_le_of_le_one_left hVNNN (by decide +kernel))
  have hTot := le_trans hT1 (add_le_add (le_trans hT2
    (add_le_add (le_trans hT3 (add_le_add h1 h2)) (le_trans hT4 (add_le_add h3 h4)))) h127)
  have hRe : ((1 / 50000 : ℚ) + 1 / 50000 + (1 / 1000 + dQ)) +
      ((16 / 14) * VW + VB + 1 / 50000) =
      dQ + (16 / 14) * VW + VB + (1 / 50000 + 1 / 50000 + 1 / 1000 + 1 / 50000) := by abel
  rw [hRe] at hTot
  exact le_trans hTot (add_le_add le_rfl (by decide +kernel))

private theorem q_wc_v_step {b' b jt VB VW : ℚ}
    (h1 : |b' - (b + (1 / 100) * (jt - b))| ≤ 1 / 30000)
    (hVB : |b| ≤ VB) (hJT : |jt| ≤ 364 / 100 + 16 * VW + VB) :
    |b'| ≤ VB + (1 / 100) * (364 / 100 + 16 * VW) + 1 / 20000 := by
  have hEx : |b + (1 / 100) * (jt - b)| ≤ VB + (1 / 100) * (364 / 100 + 16 * VW) := by
    have hId : b + (1 / 100) * (jt - b) = (99 / 100) * b + (1 / 100) * jt := by
      rw [mul_sub, show (99 / 100 : ℚ) = 1 - 1 / 100 from by decide +kernel, sub_mul, one_mul]
      abel
    rw [hId]
    have hTri := abs_add_le ((99 / 100) * b) ((1 / 100) * jt)
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 99 / 100),
      abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100)] at hTri
    have hBnd := add_le_add
      (mul_le_mul_of_nonneg_left hVB (by decide +kernel : (0 : ℚ) ≤ 99 / 100))
      (mul_le_mul_of_nonneg_left hJT (by decide +kernel : (0 : ℚ) ≤ 1 / 100))
    have hEq : (99 / 100 : ℚ) * VB + (1 / 100) * (364 / 100 + 16 * VW + VB) =
        VB + (1 / 100) * (364 / 100 + 16 * VW) := by
      have h1 : (99 / 100 : ℚ) * VB + (1 / 100) * (364 / 100 + 16 * VW + VB) =
          ((99 / 100 : ℚ) + 1 / 100) * VB + (1 / 100) * (364 / 100 + 16 * VW) := by
        rw [mul_add, add_mul]; abel
      rw [h1, (by decide +kernel : (99 / 100 : ℚ) + 1 / 100 = 1), one_mul]
    exact le_trans hTri (hEq ▸ hBnd)
  exact le_trans (plan_q_abs_le_of_sub h1 hEx) (add_le_add le_rfl (by decide +kernel))

private theorem q_wc_shift {b' b d B : ℚ}
    (h1 : |b' - (b + (1 / 100) * d)| ≤ 1 / 30000) (hD : |d| ≤ B) :
    |b' - b| ≤ (1 / 100) * B + 1 / 30000 := by
  have hId : b' - b = (1 / 100) * d + (b' - (b + (1 / 100) * d)) := by abel
  rw [hId]
  have hTri := abs_add_le ((1 / 100) * d) (b' - (b + (1 / 100) * d))
  rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100)] at hTri
  exact le_trans hTri (add_le_add (mul_le_mul_of_nonneg_left hD (by decide +kernel)) h1)

private theorem q_rw_q_diff {rw' qw rt pred vb qb dq z : ℚ}
    (h1 : |rw' - (1 / 100) * (-16 - pred) * z| ≤ 1 / 30000)
    (h2 : |qw - (1 / 100) * dq * z| ≤ 1 / 30000)
    (hRT : |rt - (-16 + (127 / 128) * vb)| ≤ 1 / 50000)
    (hPred : |pred| ≤ 301 / 1000) (hVB : |vb| ≤ 335 / 1000) (hQB : |qb| ≤ 332 / 1000)
    (hDQ : dq = rt - qb) (hZ : |z| ≤ 1) :
    |rw' - qw| ≤ 1 / 100 := by
  have hDC : |(-16 - pred) - dq| ≤ 97 / 100 := by
    have hId : (-16 - pred) - dq =
        (-(rt - (-16 + (127 / 128) * vb)) - pred) + (qb - (127 / 128) * vb) := by
      rw [hDQ]; abel
    rw [hId]
    have hT1 := abs_add_le (-(rt - (-16 + (127 / 128) * vb)) - pred) (qb - (127 / 128) * vb)
    have hT2 := abs_sub (-(rt - (-16 + (127 / 128) * vb))) pred
    have hT3 := abs_sub qb ((127 / 128) * vb)
    rw [abs_neg] at hT2
    rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 127 / 128)] at hT3
    have hS1 := le_trans hT2 (add_le_add hRT hPred)
    have hS2 := le_trans hT3 (add_le_add hQB (mul_le_mul_of_nonneg_left hVB (by decide +kernel)))
    exact le_trans (le_trans hT1 (add_le_add hS1 hS2)) (by decide +kernel)
  have hProd : |(1 / 100) * ((-16 - pred) - dq) * z| ≤ 97 / 10000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100), mul_assoc]
    exact le_trans
      (mul_le_mul_of_nonneg_left (q_mul_le_of_one hDC hZ (abs_nonneg _) (by decide +kernel))
        (by decide +kernel)) (by decide +kernel)
  have hId : rw' - qw =
      ((rw' - (1 / 100) * (-16 - pred) * z) - (qw - (1 / 100) * dq * z)) +
      (1 / 100) * ((-16 - pred) - dq) * z := by
    rw [mul_sub (1 / 100 : ℚ) (-16 - pred) dq, sub_mul]; abel
  rw [hId]
  have hT := le_trans (abs_add_le _ _)
    (add_le_add (le_trans (abs_sub _ _) (add_le_add h1 h2)) hProd)
  exact le_trans hT (by decide +kernel)

private theorem q_step3_diff {pt rp vn qp sR sQ rb qb ref : ℚ}
    (h1 : |pt - (rp + (127 / 128) * vn)| ≤ 1 / 50000)
    (h2 : |rp - (sR + rb)| ≤ 1 / 50000) (h3 : |qp - (sQ + qb)| ≤ 1 / 50000)
    (h4 : |sR - sQ| ≤ 16 / 100) (h5 : |rb - ref| ≤ 1 / 1000)
    (h6 : |qb - ref| ≤ 15 / 100 + 12 / 1000 + 12 / 1000)
    (h7 : |vn| ≤ (16 / 14) * (17 / 100) + 88 / 100 + 1 / 50000) :
    |pt - qp| ≤ 141 / 100 := by
  have hId : pt - qp =
      (((pt - (rp + (127 / 128) * vn)) + (rp - (sR + rb))) +
        ((sR - sQ) - (qp - (sQ + qb)))) +
      (((rb - ref) - (qb - ref)) + (127 / 128) * vn) := by abel
  rw [hId]
  have hA := le_trans (abs_add_le _ _) (add_le_add
    (le_trans (abs_add_le _ _) (add_le_add h1 h2))
    (le_trans (abs_sub _ _) (add_le_add h4 h3)))
  have hVN : |(127 / 128 : ℚ) * vn| ≤
      (127 / 128) * ((16 / 14) * (17 / 100) + 88 / 100 + 1 / 50000) := by
    rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 127 / 128)]
    exact mul_le_mul_of_nonneg_left h7 (by decide +kernel)
  have hB := le_trans (abs_add_le _ _)
    (add_le_add (le_trans (abs_sub _ _) (add_le_add h5 h6)) hVN)
  exact le_trans (le_trans (abs_add_le _ _) (add_le_add hA hB)) (by decide +kernel)

private theorem q_s3_qw_err {w' w d dq z : ℚ}
    (h1 : |w' - (w + (1 / 100) * d * z)| ≤ 1 / 30000)
    (h2 : |w - (1 / 100) * dq * z| ≤ 1 / 30000) :
    |w' - ((1 / 100) * (dq + d)) * z| ≤ 2 / 30000 := by
  have hId : w' - ((1 / 100) * (dq + d)) * z =
      (w' - (w + (1 / 100) * d * z)) + (w - (1 / 100) * dq * z) := by
    rw [mul_add, add_mul]; abel
  rw [hId]
  exact le_trans (le_trans (abs_add_le _ _) (add_le_add h1 h2)) (by decide +kernel)

private theorem withCue_zeroLatent_backup
    (st : SmdpPlannerState probeCfg.plannerConfig) (mask3 : ActionMask probeCfg.maxActions)
    (t1 qAct : Fin 2) (qLat : LatentVec 16) (hPop : 0 < st.queries.populatedCount)
    (hQEq : (st.queries.nextPopulatedQuery hPop).2.1 = ⟨qLat, qAct⟩)
    (hZQ : ZeroLatentVec qLat)
    (refA : Fin 2 → ℚ) (VW VB dQ : ℚ)
    (hVWLe : VW ≤ 3 / 10) (hVBLe : VB ≤ 1) (hDQLe : dQ ≤ 1 / 5)
    (hTr : ∀ a : Fin 2, TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
      (st.transitions.get a) ∧
      |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000)
    (hOpt : ∀ o : Fin 4, OptRewardInv (18 / 100) (75 / 100) 1 2 (st.smdpOptions.get o))
    (hVW : ∀ i : Fin 16, |numerical32 (st.stateValue.weights.get i).value| ≤ VW)
    (hVB : |numerical32 st.stateValue.bias.value| ≤ VB)
    (hQRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ dQ)
    (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (hQWT1 : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 1 / 5)
    (hQWO : HeadZeroWeights (st.actionValues.get (otherFin2 t1))) :
    let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3)
    st'.transitions = st.transitions ∧ st'.smdpOptions = st.smdpOptions ∧
    st'.track = st.track ∧ st'.queries = (st.queries.nextPopulatedQuery hPop).2.2 ∧
    (∀ i : Fin 16, numerical32 (st'.stateValue.weights.get i).value =
      numerical32 (st.stateValue.weights.get i).value) ∧
    (∀ a : Fin 2, ∀ i : Fin 16, numerical32 ((st'.actionValues.get a).weights.get i).value =
      numerical32 ((st.actionValues.get a).weights.get i).value) ∧
    |numerical32 st'.stateValue.bias.value| ≤
      VB + (1 / 100) * (364 / 100 + 16 * VW) + 1 / 20000 ∧
    (∀ a : Fin 2, a ≠ qAct → st'.actionValues.get a = st.actionValues.get a) ∧
    |numerical32 (st'.actionValues.get qAct).bias.value -
      numerical32 (st.actionValues.get qAct).bias.value| ≤
      (1 / 100) * (dQ + (16 / 14) * VW + VB + 1 / 500) + 1 / 30000 := by
  intro st'
  have hVWNN : 0 ≤ VW := le_trans (abs_nonneg _) (hVW ⟨0, Nat.zero_lt_succ 15⟩)
  have hVBNN : 0 ≤ VB := le_trans (abs_nonneg _) hVB
  have hF := smdpDynaBackupStep_fields st (v2OptionPolicy probeCfg mask3) hPop
  have hTB := smdpDynaBackupStep_target_bounds st mask3 hPop (1 / 80) (7 / 80) (1 / 80) (2 / 80)
    (17 / 100) (1 / 2) (18 / 100) (75 / 100) 1 2 VW VB (hTr _).1 (hOpt _) hVW hVB
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (le_trans hVWLe (by decide +kernel)) (le_trans hVBLe (by decide +kernel))
  dsimp only at hF hTB
  set q := (st.queries.nextPopulatedQuery hPop).2.1
  have hAct : q.action = qAct := congrArg LatentQuery.action hQEq
  have hLat : q.latent = qLat := congrArg LatentQuery.latent hQEq
  have hZQ' : ZeroLatentVec q.latent := fun i => by rw [hLat]; exact hZQ i
  set primPred := ((st.transitions.get q.action).predictCosted q.latent).val
  set vNextPrim := st.stateValue.eval primPred.nextLatent
  set primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
  set opt : Fin 4 := ⟨st.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred := ((st.smdpOptions.get opt).expectedPredictCosted q.latent
    (v2OptionPolicy probeCfg mask3 opt q.latent)).val
  set optTarget := (smdpBellmanTargetCosted st.stateValue optPred).val
  set jointTarget := maxValueScalar primTarget optTarget
  have hRewZ : |numerical32 primPred.reward.value -
      numerical32 (st.transitions.get q.action).rewardBias.value| ≤ 1 / 50000 := by
    have h2 : |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum +
        numerical32 (st.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 := hTB.2.1
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 ((st.transitions.get q.action).rewardWeights.get i).value)
        q.latent hZQ'
    rw [hS0, zero_add] at h2; exact h2
  have hPrimDiff : |numerical32 primTarget.value -
      numerical32 (st.actionValues.get q.action).bias.value| ≤
      dQ + (16 / 14) * VW + VB + 1 / 500 :=
    q_wc_prim_diff hTB.2.2.2.2.1 hRewZ (hTr q.action).2 (hQRef q.action) hTB.2.2.1 hVWNN hVBNN
  have hQBA : |numerical32 (st.actionValues.get q.action).bias.value| ≤ 1 :=
    le_trans (plan_q_abs_le_of_sub (hQRef q.action) (hRefAbs q.action))
      (le_trans (add_le_add le_rfl hDQLe) (by decide +kernel))
  have hPrimAbs : |numerical32 primTarget.value| ≤ 3 :=
    le_trans (plan_q_abs_le_of_sub hPrimDiff hQBA) (le_trans (add_le_add le_rfl
      (add_le_add (add_le_add (add_le_add hDQLe
        (mul_le_mul_of_nonneg_left hVWLe (by decide +kernel)))
        hVBLe) le_rfl)) (by decide +kernel))
  have hJointAbs : |numerical32 jointTarget.value| ≤ 364 / 100 + 16 * VW + VB := by
    have h1 := hTB.2.2.2.2.2.2
    have hM : max (16 * (17 / 100 : ℚ) + 1 / 2 + (16 / 14) * VW + VB + 1 / 10000)
        ((16 * (18 / 100) + 75 / 100) + (16 * VW + VB) + 1 / 10000) ≤
        364 / 100 + 16 * VW + VB :=
      max_le (by
          rw [add_right_comm _ VB, add_right_comm _ ((16 / 14 : ℚ) * VW)]
          exact add_le_add (add_le_add (by decide +kernel)
            (mul_le_mul_of_nonneg_right (by decide +kernel) hVWNN)) le_rfl)
        (by
          rw [add_right_comm _ (16 * VW + VB), ← add_assoc]
          exact add_le_add (add_le_add (by decide +kernel) le_rfl) le_rfl)
    exact le_trans h1 hM
  have hQWA : ∀ i : Fin 16, |numerical32 ((st.actionValues.get q.action).weights.get i).value| ≤
      1 / 5 := fun i => by
    rcases fin2_eq_or_eq_other t1 q.action with h | h
    · have hE : st.actionValues.get q.action = st.actionValues.get t1 :=
        congrArg (fun a => st.actionValues.get a) h
      rw [hE]; exact hQWT1 i
    · have hE : st.actionValues.get q.action = st.actionValues.get (otherFin2 t1) :=
        congrArg (fun a => st.actionValues.get a) h
      have h0 : numerical32 ((st.actionValues.get (otherFin2 t1)).weights.get i).value = 0 :=
        hQWO i
      rw [hE, h0, abs_zero]; decide +kernel
  have hQUpd := linearHead_update_bounds (st.actionValues.get q.action) q.latent primTarget
    (1 / 5) 1 3 hQWA hQBA hPrimAbs (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hVUpd := linearHead_update_bounds st.stateValue q.latent jointTarget
    VW VB (364 / 100 + 16 * VW + VB) hVW hVB hJointAbs
    (le_trans hVWLe (by decide +kernel)) (le_trans hVBLe (by decide +kernel))
    (le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hVWLe (by decide +kernel))) hVBLe)
      (mul_le_mul_of_nonneg_left hVWLe (by decide +kernel))) hVBLe) (by decide +kernel))
  dsimp only at hQUpd hVUpd
  have hQPred : numerical32 ((st.actionValues.get q.action).eval q.latent).value =
      numerical32 (st.actionValues.get q.action).bias.value :=
    linearHead_eval_zeroLatent (st.actionValues.get q.action) q.latent hZQ'
  have hVPred : numerical32 (st.stateValue.eval q.latent).value =
      numerical32 st.stateValue.bias.value :=
    linearHead_eval_zeroLatent st.stateValue q.latent hZQ'
  refine ⟨hF.1, hF.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hF.2.2.2.2.2.2.2.2]; exact hVUpd.2.2.1 hZQ' i
  · intro a i
    by_cases hEq : a = q.action
    · subst hEq; rw [hF.2.2.2.2.2.2.1]; exact hQUpd.2.2.1 hZQ' i
    · rw [hF.2.2.2.2.2.2.2.1 a hEq]
  · rw [hF.2.2.2.2.2.2.2.2]
    exact q_wc_v_step (hVPred ▸ hVUpd.1) hVB hJointAbs
  · intro a hNeA; exact hF.2.2.2.2.2.2.2.1 a (by rw [hAct]; exact hNeA)
  · have hEqA : st'.actionValues.get qAct =
        (st.actionValues.get q.action).update defaultPlannerStepSize q.latent primTarget :=
      (congrArg (fun a => st'.actionValues.get a) hAct.symm).trans hF.2.2.2.2.2.2.1
    have hStA : st.actionValues.get qAct = st.actionValues.get q.action :=
      congrArg (fun a => st.actionValues.get a) hAct.symm
    change |numerical32 (st'.actionValues.get qAct).bias.value -
        numerical32 (st.actionValues.get qAct).bias.value| ≤ _
    rw [hEqA, hStA]
    exact q_wc_shift (hQPred ▸ hQUpd.1) hPrimDiff

private theorem withCue_bias_step_diff {t1 qAct : Fin 2}
    {st st' : SmdpPlannerState probeCfg.plannerConfig}
    {refA : Fin 2 → ℚ} {dQ diff sh : ℚ}
    (hNE : ∀ a : Fin 2, a ≠ qAct → st'.actionValues.get a = st.actionValues.get a)
    (hShift : |numerical32 (st'.actionValues.get qAct).bias.value -
      numerical32 (st.actionValues.get qAct).bias.value| ≤ sh)
    (hQRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ dQ)
    (hDiff : numerical32 (st.actionValues.get t1).bias.value -
      numerical32 (st.actionValues.get (otherFin2 t1)).bias.value ≤ diff) :
    (∀ a : Fin 2, |numerical32 (st'.actionValues.get a).bias.value - refA a| ≤ dQ + sh) ∧
    numerical32 (st'.actionValues.get t1).bias.value -
      numerical32 (st'.actionValues.get (otherFin2 t1)).bias.value ≤ diff + sh := by
  have hShNN : 0 ≤ sh := le_trans (abs_nonneg _) hShift
  refine ⟨fun a => ?_, ?_⟩
  · by_cases hEq : a = qAct
    · subst hEq
      rw [add_comm]; exact q_abs_add_mid hShift (hQRef a)
    · have hE := hNE a hEq
      change |numerical32 (st'.actionValues.get a).bias.value - refA a| ≤ _
      rw [hE]; exact le_trans (hQRef a) (le_add_of_nonneg_right hShNN)
  · have h1 := abs_le.mp hShift
    rcases fin2_eq_or_eq_other t1 qAct with hEq | hEq
    · rw [hEq] at hNE hShift h1
      have hO : st'.actionValues.get (otherFin2 t1) = st.actionValues.get (otherFin2 t1) :=
        hNE (otherFin2 t1) (otherFin2_ne t1)
      rw [hO]
      have hId : numerical32 (st'.actionValues.get t1).bias.value -
          numerical32 (st.actionValues.get (otherFin2 t1)).bias.value =
          (numerical32 (st.actionValues.get t1).bias.value -
            numerical32 (st.actionValues.get (otherFin2 t1)).bias.value) +
          (numerical32 (st'.actionValues.get t1).bias.value -
            numerical32 (st.actionValues.get t1).bias.value) := by
        rw [add_comm, sub_add_sub_cancel]
      rw [hId]; exact add_le_add hDiff h1.2
    · rw [hEq] at hNE hShift h1
      have hT : st'.actionValues.get t1 = st.actionValues.get t1 :=
        hNE t1 (fun h => otherFin2_ne t1 h.symm)
      rw [hT]
      have hId : numerical32 (st.actionValues.get t1).bias.value -
          numerical32 (st'.actionValues.get (otherFin2 t1)).bias.value =
          (numerical32 (st.actionValues.get t1).bias.value -
            numerical32 (st.actionValues.get (otherFin2 t1)).bias.value) -
          (numerical32 (st'.actionValues.get (otherFin2 t1)).bias.value -
            numerical32 (st.actionValues.get (otherFin2 t1)).bias.value) := by
        rw [sub_sub_sub_cancel_right]
      rw [hId]; exact le_trans (sub_le_sub hDiff h1.1) (by rw [sub_neg_eq_add])

private structure WithCueS0Inv (a0 a1 t1 : Fin 2) (z0 z1 z2 : LatentVec 16)
    (refA : Fin 2 → ℚ) (deltaQ : ℚ) (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 4
  rc : st.queries.readCursor.val = 1
  e0 : st.queries.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩
  e1 : st.queries.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ = ⟨z0, a0⟩
  e2 : st.queries.entries.get ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ =
    ⟨z1, a1⟩
  e3 : st.queries.entries.get
    ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12)))⟩ = ⟨z2, t1⟩
  tr : ∀ a : Fin 2, TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
    (st.transitions.get a) ∧
    |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000
  opt : ∀ o : Fin 4, OptRewardInv (18 / 100) (75 / 100) 1 2 (st.smdpOptions.get o)
  vW : ∀ i : Fin 16, |numerical32 (st.stateValue.weights.get i).value| ≤ 17 / 100
  vB : |numerical32 st.stateValue.bias.value| ≤ 75 / 100
  qRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ 15 / 100
  qDiff : numerical32 (st.actionValues.get t1).bias.value -
    numerical32 (st.actionValues.get (otherFin2 t1)).bias.value ≤ 211 / 1000
  qWT1 : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value -
    (1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1 / 30000
  qWT1Le : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 17 / 100
  qWO : HeadZeroWeights (st.actionValues.get (otherFin2 t1))
  rwQDiff : ∀ i : Fin 16,
    |numerical32 ((st.transitions.get t1).rewardWeights.get i).value -
      numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 1 / 100

private structure WithCueS2Inv (a0 t1 : Fin 2) (z0 z2 : LatentVec 16)
    (refA : Fin 2 → ℚ) (deltaQ : ℚ) (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 4
  rc : st.queries.readCursor.val = 3
  e0 : st.queries.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩
  e3 : st.queries.entries.get
    ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12)))⟩ = ⟨z2, t1⟩
  tr : ∀ a : Fin 2, TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
    (st.transitions.get a) ∧
    |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000
  opt : ∀ o : Fin 4, OptRewardInv (18 / 100) (75 / 100) 1 2 (st.smdpOptions.get o)
  vW : ∀ i : Fin 16, |numerical32 (st.stateValue.weights.get i).value| ≤ 17 / 100
  vB : |numerical32 st.stateValue.bias.value| ≤ 88 / 100
  qRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤
    15 / 100 + 12 / 1000 + 12 / 1000
  qDiff : numerical32 (st.actionValues.get t1).bias.value -
    numerical32 (st.actionValues.get (otherFin2 t1)).bias.value ≤
    211 / 1000 + 12 / 1000 + 12 / 1000
  qWT1 : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value -
    (1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1 / 30000
  qWT1Le : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 17 / 100
  qWO : HeadZeroWeights (st.actionValues.get (otherFin2 t1))
  rwQDiff : ∀ i : Fin 16,
    |numerical32 ((st.transitions.get t1).rewardWeights.get i).value -
      numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 1 / 100

private structure WithCueS3Inv (a0 t1 : Fin 2) (z0 z2 : LatentVec 16)
    (refA : Fin 2 → ℚ) (c3 : ℚ) (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 4
  rc : st.queries.readCursor.val = 0
  e0 : st.queries.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩
  tr : ∀ a : Fin 2, TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
    (st.transitions.get a) ∧
    |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000
  opt : ∀ o : Fin 4, OptRewardInv (18 / 100) (75 / 100) 1 2 (st.smdpOptions.get o)
  vW : ∀ i : Fin 16, |numerical32 (st.stateValue.weights.get i).value| ≤ 29 / 100
  vB : |numerical32 st.stateValue.bias.value| ≤ 1
  qRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤
    15 / 100 + 12 / 1000 + 12 / 1000 + 142 / 10000
  qDiff : numerical32 (st.actionValues.get t1).bias.value -
    numerical32 (st.actionValues.get (otherFin2 t1)).bias.value ≤
    211 / 1000 + 12 / 1000 + 12 / 1000 + 142 / 10000
  c3Le : c3 ≤ -(1424 / 10000)
  qWT1 : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value -
    c3 * numerical32 (z2.get i).value| ≤ 2 / 30000
  qWT1Abs : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 1 / 5
  qWO : HeadZeroWeights (st.actionValues.get (otherFin2 t1))

private theorem withCue_step12
    (s0 : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions)
    (a0 a1 t1 : Fin 2) (z0 z1 z2 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (refA : Fin 2 → ℚ) (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (deltaQ : ℚ) (h0 : WithCueS0Inv a0 a1 t1 z0 z1 z2 refA deltaQ s0) :
    let s1 := smdpDynaBackupStep s0 (v2OptionPolicy probeCfg mask3)
    let s2 := smdpDynaBackupStep s1 (v2OptionPolicy probeCfg mask3)
    WithCueS2Inv a0 t1 z0 z2 refA deltaQ s2 := by
  intro s1 s2
  have hPop0 : 0 < s0.queries.populatedCount := by rw [h0.pop]; exact Nat.zero_lt_succ 3
  have hNxt1 := querySet_next_eq s0.queries hPop0
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ (by rw [h0.pop, h0.rc])
  have hQ1Eq : (s0.queries.nextPopulatedQuery hPop0).2.1 = ⟨z0, a0⟩ := hNxt1.1.trans h0.e1
  have hB1 := withCue_zeroLatent_backup s0 mask3 t1 a0 z0 hPop0 hQ1Eq hZ0
    refA (17 / 100) (75 / 100) (15 / 100) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) h0.tr h0.opt h0.vW h0.vB h0.qRef hRefAbs
    (fun i => le_trans (h0.qWT1Le i) (by decide +kernel)) h0.qWO
  dsimp only at hB1
  have hS1Pop : s1.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hB1.2.2.2.1).trans (hNxt1.2.2.2.1.trans h0.pop)
  have hPop1 : 0 < s1.queries.populatedCount := by rw [hS1Pop]; exact Nat.zero_lt_succ 3
  have hS1Rc : s1.queries.readCursor.val = 2 :=
    (congrArg (fun qs => qs.readCursor.val) hB1.2.2.2.1).trans
      (hNxt1.2.2.2.2.trans (by rw [h0.pop, h0.rc]))
  have hS1Ent : s1.queries.entries = s0.queries.entries :=
    (congrArg QuerySet.entries hB1.2.2.2.1).trans hNxt1.2.1
  have hS1BD := withCue_bias_step_diff hB1.2.2.2.2.2.2.2.1
    (le_trans hB1.2.2.2.2.2.2.2.2 (by decide +kernel : _ ≤ (12 / 1000 : ℚ))) h0.qRef h0.qDiff
  have hNxt2 := querySet_next_eq s1.queries hPop1
    ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ (by rw [hS1Pop, hS1Rc])
  have hQ2Eq : (s1.queries.nextPopulatedQuery hPop1).2.1 = ⟨z1, a1⟩ :=
    hNxt2.1.trans ((congrArg (fun v => v.get
      ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩) hS1Ent).trans h0.e2)
  have hB2 := withCue_zeroLatent_backup s1 mask3 t1 a1 z1 hPop1 hQ2Eq hZ1
    refA (17 / 100) (815 / 1000) (162 / 1000) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a => by rw [hB1.1]; exact h0.tr a)
    (fun o => by rw [hB1.2.1]; exact h0.opt o)
    (fun i => by rw [hB1.2.2.2.2.1 i]; exact h0.vW i)
    (le_trans hB1.2.2.2.2.2.2.1 (by decide +kernel))
    (fun a => le_trans (hS1BD.1 a) (by decide +kernel)) hRefAbs
    (fun i => by rw [hB1.2.2.2.2.2.1 t1 i]; exact le_trans (h0.qWT1Le i) (by decide +kernel))
    (fun i => (hB1.2.2.2.2.2.1 (otherFin2 t1) i).trans (h0.qWO i))
  dsimp only at hB2
  have hS2Ent : s2.queries.entries = s0.queries.entries :=
    ((congrArg QuerySet.entries hB2.2.2.2.1).trans hNxt2.2.1).trans hS1Ent
  have hS2BD := withCue_bias_step_diff hB2.2.2.2.2.2.2.2.1
    (le_trans hB2.2.2.2.2.2.2.2.2 (by decide +kernel : _ ≤ (12 / 1000 : ℚ))) hS1BD.1 hS1BD.2
  have hS2Tr : s2.transitions = s0.transitions := hB2.1.trans hB1.1
  have hS2QWT1 : ∀ i : Fin 16, numerical32 ((s2.actionValues.get t1).weights.get i).value =
      numerical32 ((s0.actionValues.get t1).weights.get i).value :=
    fun i => (hB2.2.2.2.2.2.1 t1 i).trans (hB1.2.2.2.2.2.1 t1 i)
  exact ⟨(congrArg QuerySet.populatedCount hB2.2.2.2.1).trans (hNxt2.2.2.2.1.trans hS1Pop),
    (congrArg (fun qs => qs.readCursor.val) hB2.2.2.2.1).trans
      (hNxt2.2.2.2.2.trans (by rw [hS1Pop, hS1Rc])),
    (congrArg (fun v => v.get ⟨0, Nat.zero_lt_succ 15⟩) hS2Ent).trans h0.e0,
    (congrArg (fun v => v.get
      ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12)))⟩)
      hS2Ent).trans h0.e3,
    fun a => by rw [hS2Tr]; exact h0.tr a,
    fun o => by rw [hB2.2.1, hB1.2.1]; exact h0.opt o,
    fun i => by rw [hB2.2.2.2.2.1 i, hB1.2.2.2.2.1 i]; exact h0.vW i,
    le_trans hB2.2.2.2.2.2.2.1 (by decide +kernel),
    hS2BD.1, hS2BD.2,
    fun i => by rw [hS2QWT1 i]; exact h0.qWT1 i,
    fun i => by rw [hS2QWT1 i]; exact h0.qWT1Le i,
    fun i => (hB2.2.2.2.2.2.1 (otherFin2 t1) i).trans
      ((hB1.2.2.2.2.2.1 (otherFin2 t1) i).trans (h0.qWO i)),
    fun i => by rw [hS2Tr, hS2QWT1 i]; exact h0.rwQDiff i⟩

private theorem withCue_step3
    (s2 : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions)
    (a0 t1 : Fin 2) (z0 z2 : LatentVec 16)
    (refA : Fin 2 → ℚ) (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (deltaQ : ℚ) (hDQ : -(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1565 / 100))
    (h2 : WithCueS2Inv a0 t1 z0 z2 refA deltaQ s2) :
    ∃ c3 : ℚ, WithCueS3Inv a0 t1 z0 z2 refA c3
      (smdpDynaBackupStep s2 (v2OptionPolicy probeCfg mask3)) := by
  let s3 := smdpDynaBackupStep s2 (v2OptionPolicy probeCfg mask3)
  have hPop2 : 0 < s2.queries.populatedCount := by rw [h2.pop]; exact Nat.zero_lt_succ 3
  have hNxt3 := querySet_next_eq s2.queries hPop2
    ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12)))⟩
    (by rw [h2.pop, h2.rc])
  have hQ3Eq : (s2.queries.nextPopulatedQuery hPop2).2.1 = ⟨z2, t1⟩ := hNxt3.1.trans h2.e3
  have hF3 := smdpDynaBackupStep_fields s2 (v2OptionPolicy probeCfg mask3) hPop2
  have hTB3 := smdpDynaBackupStep_target_bounds s2 mask3 hPop2 (1 / 80) (7 / 80) (1 / 80) (2 / 80)
    (17 / 100) (1 / 2) (18 / 100) (75 / 100) 1 2 (17 / 100) (88 / 100)
    (h2.tr _).1 (h2.opt _) h2.vW h2.vB
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  dsimp only at hF3 hTB3
  set q3 := (s2.queries.nextPopulatedQuery hPop2).2.1
  set primPred3 := ((s2.transitions.get q3.action).predictCosted q3.latent).val
  set vNext3 := s2.stateValue.eval primPred3.nextLatent
  set primTgt3 := bellmanTarget defaultPlannerGamma primPred3.reward vNext3
  set opt3 : Fin 4 := ⟨s2.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred3 := ((s2.smdpOptions.get opt3).expectedPredictCosted q3.latent
    (v2OptionPolicy probeCfg mask3 opt3 q3.latent)).val
  set optTgt3 := (smdpBellmanTargetCosted s2.stateValue optPred3).val
  set jointTgt3 := maxValueScalar primTgt3 optTgt3
  have hQ3Act : q3.action = t1 := congrArg LatentQuery.action hQ3Eq
  have hQ3Lat : q3.latent = z2 := congrArg LatentQuery.latent hQ3Eq
  have hQ2B : |numerical32 (s2.actionValues.get t1).bias.value| ≤ 1 / 2 :=
    le_trans (plan_q_abs_le_of_sub (h2.qRef t1) (hRefAbs t1)) (by decide +kernel)
  have hQPred3 := linearHead_eval16_approx (s2.actionValues.get t1) z2 (17 / 100) (1 / 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h2.qWT1Le hQ2B
  have hDiff3 : |numerical32 primTgt3.value -
      numerical32 ((s2.actionValues.get t1).eval z2).value| ≤ 141 / 100 := by
    have hDotDiff : |((List.finRange 16).map fun i =>
        numerical32 ((s2.transitions.get t1).rewardWeights.get i).value *
          numerical32 (z2.get i).value).sum -
        ((List.finRange 16).map fun i =>
          numerical32 ((s2.actionValues.get t1).weights.get i).value *
            numerical32 (z2.get i).value).sum| ≤ 16 / 100 :=
      q_list_sum16_sub_abs_le (fun i => by
        rw [← sub_mul, abs_mul]
        exact q_mul_le_of_one (h2.rwQDiff i) (latentScalar_abs_le (z2.get i))
          (abs_nonneg _) (by decide +kernel)) (by decide +kernel)
    have hR3Approx : |numerical32 primPred3.reward.value - (((List.finRange 16).map fun i =>
        numerical32 ((s2.transitions.get t1).rewardWeights.get i).value *
          numerical32 (z2.get i).value).sum +
        numerical32 (s2.transitions.get t1).rewardBias.value)| ≤ 1 / 50000 := by
      have h1 := hTB3.2.1
      rw [hQ3Act, hQ3Lat] at h1
      exact h1
    exact q_step3_diff hTB3.2.2.2.2.1 hR3Approx hQPred3 hDotDiff (h2.tr t1).2 (h2.qRef t1)
      hTB3.2.2.1
  have hQPred3Abs : |numerical32 ((s2.actionValues.get t1).eval z2).value| ≤ 33 / 10 := by
    have hSum := plan_list_sum16_abs_le (fun i =>
      numerical32 ((s2.actionValues.get t1).weights.get i).value *
        numerical32 (z2.get i).value) (17 / 100) (fun i => by
      rw [abs_mul]
      exact q_mul_le_of_one (h2.qWT1Le i) (latentScalar_abs_le (z2.get i))
        (abs_nonneg _) (by decide +kernel))
    have hAdd := le_trans (abs_add_le _ _) (add_le_add hSum hQ2B)
    exact le_trans (plan_q_abs_le_of_sub hQPred3 hAdd) (by decide +kernel)
  have hPrim3Abs : |numerical32 primTgt3.value| ≤ 5 :=
    le_trans (plan_q_abs_le_of_sub hDiff3 hQPred3Abs) (by decide +kernel)
  have hJoint3Abs : |numerical32 jointTgt3.value| ≤ 73 / 10 :=
    le_trans hTB3.2.2.2.2.2.2 (max_le (by decide +kernel) (by decide +kernel))
  have hQUpd3 := linearHead_update_bounds (s2.actionValues.get t1) z2 primTgt3
    (17 / 100) (1 / 2) 5 h2.qWT1Le hQ2B hPrim3Abs
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hVUpd3 := linearHead_update_bounds s2.stateValue q3.latent jointTgt3
    (17 / 100) (88 / 100) (73 / 10) h2.vW h2.vB hJoint3Abs
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only at hQUpd3 hVUpd3
  have hVPred3Abs : |numerical32 (s2.stateValue.eval q3.latent).value| ≤ 37 / 10 := by
    have hSum := plan_list_sum16_abs_le (fun i =>
      numerical32 (s2.stateValue.weights.get i).value * numerical32 (q3.latent.get i).value)
      (17 / 100) (fun i => by
        rw [abs_mul]
        exact q_mul_le_of_one (h2.vW i) (latentScalar_abs_le (q3.latent.get i))
          (abs_nonneg _) (by decide +kernel))
    have hAdd := le_trans (abs_add_le _ _) (add_le_add hSum h2.vB)
    exact le_trans (plan_q_abs_le_of_sub hVUpd3.2.2.2.1 hAdd) (by decide +kernel)
  have hVDiff3 : |numerical32 jointTgt3.value -
      numerical32 (s2.stateValue.eval q3.latent).value| ≤ 11 :=
    le_trans (abs_sub _ _) (le_trans (add_le_add hJoint3Abs hVPred3Abs) (by decide +kernel))
  have hS3VW : ∀ i : Fin 16, |numerical32 (s3.stateValue.weights.get i).value| ≤ 29 / 100 := by
    intro i; rw [hF3.2.2.2.2.2.2.2.2]
    have hP : |(1 / 100) * (numerical32 jointTgt3.value -
        numerical32 (s2.stateValue.eval q3.latent).value) *
        numerical32 (q3.latent.get i).value| ≤ 11 / 100 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100), mul_assoc]
      exact le_trans
        (mul_le_mul_of_nonneg_left
          (q_mul_le_of_one hVDiff3 (latentScalar_abs_le (q3.latent.get i))
            (abs_nonneg _) (by decide +kernel))
          (by decide +kernel)) (by decide +kernel)
    exact le_trans (plan_q_abs_le_of_sub (hVUpd3.2.1 i)
      (le_trans (abs_add_le _ _) (add_le_add (h2.vW i) hP))) (by decide +kernel)
  have hS3VB : |numerical32 s3.stateValue.bias.value| ≤ 1 := by
    rw [hF3.2.2.2.2.2.2.2.2]
    have hP : |(1 / 100) * (numerical32 jointTgt3.value -
        numerical32 (s2.stateValue.eval q3.latent).value)| ≤ 11 / 100 := by
      rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100)]
      exact le_trans (mul_le_mul_of_nonneg_left hVDiff3 (by decide +kernel)) (by decide +kernel)
    exact le_trans (plan_q_abs_le_of_sub hVUpd3.1
      (le_trans (abs_add_le _ _) (add_le_add h2.vB hP))) (by decide +kernel)
  let c3 : ℚ := (1 / 100) * (deltaQ + (numerical32 primTgt3.value -
    numerical32 ((s2.actionValues.get t1).eval z2).value))
  have hC3Le : c3 ≤ -(1424 / 10000) := by
    have h1 := (abs_le.mp hDiff3).2; dsimp only [c3]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hDQ.2 h1) (by decide +kernel))
      (by decide +kernel)
  have hC3Abs : |c3| ≤ 19 / 100 := by
    have h1 := abs_le.mp hDiff3; dsimp only [c3]
    exact abs_le.mpr
      ⟨le_trans (by decide +kernel)
          (mul_le_mul_of_nonneg_left (add_le_add hDQ.1 h1.1) (by decide +kernel)),
       le_trans (mul_le_mul_of_nonneg_left (add_le_add hDQ.2 h1.2) (by decide +kernel))
         (by decide +kernel)⟩
  have hS3T1Eq : s3.actionValues.get t1 =
      (s2.actionValues.get t1).update defaultPlannerStepSize z2 primTgt3 := by
    have h1 := (congrArg (fun a => s3.actionValues.get a) hQ3Act.symm).trans hF3.2.2.2.2.2.2.1
    have hA : s2.actionValues.get q3.action = s2.actionValues.get t1 :=
      congrArg (fun a => s2.actionValues.get a) hQ3Act
    exact h1.trans (by rw [hA, hQ3Lat])
  have hS3QWT1 : ∀ i : Fin 16, |numerical32 ((s3.actionValues.get t1).weights.get i).value -
      c3 * numerical32 (z2.get i).value| ≤ 2 / 30000 := fun i => by
    rw [hS3T1Eq]
    exact q_s3_qw_err (hQUpd3.2.1 i) (h2.qWT1 i)
  have hS3QWT1Abs : ∀ i : Fin 16, |numerical32 ((s3.actionValues.get t1).weights.get i).value| ≤
      1 / 5 := fun i => by
    have hP : |c3 * numerical32 (z2.get i).value| ≤ 19 / 100 := by
      rw [abs_mul]
      exact q_mul_le_of_one hC3Abs (latentScalar_abs_le (z2.get i))
        (abs_nonneg _) (by decide +kernel)
    exact le_trans (plan_q_abs_le_of_sub (hS3QWT1 i) hP) (by decide +kernel)
  have hS3QWO : HeadZeroWeights (s3.actionValues.get (otherFin2 t1)) := fun i => by
    have hNE := hF3.2.2.2.2.2.2.2.1 (otherFin2 t1) (by rw [hQ3Act]; exact otherFin2_ne t1)
    change numerical32 ((s3.actionValues.get (otherFin2 t1)).weights.get i).value = 0
    rw [hNE]; exact h2.qWO i
  have hS3Shift : |numerical32 (s3.actionValues.get t1).bias.value -
      numerical32 (s2.actionValues.get t1).bias.value| ≤ 142 / 10000 := by
    rw [hS3T1Eq]
    exact le_trans (q_wc_shift hQUpd3.1 hDiff3) (by decide +kernel)
  have hS3BD := withCue_bias_step_diff (qAct := t1)
    (fun a hNeA => hF3.2.2.2.2.2.2.2.1 a (by rw [hQ3Act]; exact hNeA))
    hS3Shift h2.qRef h2.qDiff
  exact ⟨c3,
    (congrArg QuerySet.populatedCount hF3.2.2.2.2.2.1).trans (hNxt3.2.2.2.1.trans h2.pop),
    (congrArg (fun qs => qs.readCursor.val) hF3.2.2.2.2.2.1).trans
      (hNxt3.2.2.2.2.trans (by rw [h2.pop, h2.rc])),
    ((congrArg (fun qs => qs.entries.get ⟨0, Nat.zero_lt_succ 15⟩) hF3.2.2.2.2.2.1).trans
      (congrArg (fun v => v.get ⟨0, Nat.zero_lt_succ 15⟩) hNxt3.2.1)).trans h2.e0,
    fun a => by rw [hF3.1]; exact h2.tr a,
    fun o => by rw [hF3.2.1]; exact h2.opt o,
    hS3VW, hS3VB, hS3BD.1, hS3BD.2, hC3Le, hS3QWT1, hS3QWT1Abs, hS3QWO⟩

private theorem withCue_step4_eval
    (s3 : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions)
    (a0 t1 : Fin 2) (z0 z2 z4 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (hDot : (220 / 100 : ℚ) ≤ ((List.finRange 16).map fun i =>
      numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum)
    (refA : Fin 2 → ℚ) (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (c3 : ℚ) (h3 : WithCueS3Inv a0 t1 z0 z2 refA c3 s3) :
    let s4 := smdpDynaBackupStep s3 (v2OptionPolicy probeCfg mask3)
    (45 / 1000 : ℚ) ≤ numerical32 ((s4.actionValues.get (otherFin2 t1)).eval z4).value -
      numerical32 ((s4.actionValues.get t1).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((s4.actionValues.get a).eval z4).value| ≤ 5) := by
  intro s4
  have hPop3 : 0 < s3.queries.populatedCount := by rw [h3.pop]; exact Nat.zero_lt_succ 3
  have hNxt4 := querySet_next_eq s3.queries hPop3 ⟨0, Nat.zero_lt_succ 15⟩ (by rw [h3.pop, h3.rc])
  have hQ4Eq : (s3.queries.nextPopulatedQuery hPop3).2.1 = ⟨z0, a0⟩ := hNxt4.1.trans h3.e0
  have hB4 := withCue_zeroLatent_backup s3 mask3 t1 a0 z0 hPop3 hQ4Eq hZ0
    refA (29 / 100) 1 (189 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h3.tr h3.opt h3.vW h3.vB (fun a => le_trans (h3.qRef a) (by decide +kernel)) hRefAbs
    h3.qWT1Abs h3.qWO
  dsimp only at hB4
  have hS4BD := withCue_bias_step_diff hB4.2.2.2.2.2.2.2.1
    (le_trans hB4.2.2.2.2.2.2.2.2 (by decide +kernel : _ ≤ (16 / 1000 : ℚ))) h3.qRef h3.qDiff
  have hS4QWT1 : ∀ i : Fin 16, |numerical32 ((s4.actionValues.get t1).weights.get i).value -
      c3 * numerical32 (z2.get i).value| ≤ 2 / 30000 := fun i => by
    rw [hB4.2.2.2.2.2.1 t1 i]; exact h3.qWT1 i
  have hS4QWT1Abs : ∀ i : Fin 16,
      |numerical32 ((s4.actionValues.get t1).weights.get i).value| ≤ 1 / 5 := fun i => by
    rw [hB4.2.2.2.2.2.1 t1 i]; exact h3.qWT1Abs i
  have hS4QWO : HeadZeroWeights (s4.actionValues.get (otherFin2 t1)) :=
    fun i => (hB4.2.2.2.2.2.1 (otherFin2 t1) i).trans (h3.qWO i)
  have hS4EvO : numerical32 ((s4.actionValues.get (otherFin2 t1)).eval z4).value =
      numerical32 (s4.actionValues.get (otherFin2 t1)).bias.value :=
    linearHead_eval16_zeroWeights _ z4 hS4QWO
  have hS4T1B : |numerical32 (s4.actionValues.get t1).bias.value| ≤ 6 / 10 :=
    le_trans (plan_q_abs_le_of_sub (hS4BD.1 t1) (hRefAbs t1)) (by decide +kernel)
  have hS4EvT1Approx := linearHead_eval16_approx (s4.actionValues.get t1) z4 (1 / 5) (6 / 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hS4QWT1Abs hS4T1B
  have hDotT1 : ((List.finRange 16).map fun i =>
      numerical32 ((s4.actionValues.get t1).weights.get i).value *
        numerical32 (z4.get i).value).sum ≤ -(312 / 1000) := by
    have hDiffSum : |((List.finRange 16).map fun i =>
        numerical32 ((s4.actionValues.get t1).weights.get i).value *
          numerical32 (z4.get i).value).sum -
        c3 * ((List.finRange 16).map fun i =>
          numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum| ≤ 32 / 30000 :=
      q_list_sum16_sub_mul_abs_le (fun i => by
        rw [← mul_assoc c3, ← sub_mul, abs_mul]
        exact q_mul_le_of_one (hS4QWT1 i) (latentScalar_abs_le (z4.get i))
          (abs_nonneg _) (by decide +kernel)) (by decide +kernel)
    have hCProd : c3 * ((List.finRange 16).map fun i =>
        numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum ≤
        -(1424 / 10000) * (220 / 100) :=
      le_trans (mul_le_mul_of_nonpos_left hDot (le_trans h3.c3Le (by decide +kernel)))
        (mul_le_mul_of_nonneg_right h3.c3Le (by decide +kernel))
    have h1 := sub_le_iff_le_add.mp (abs_le.mp hDiffSum).2
    exact le_trans h1 (le_trans (add_le_add le_rfl hCProd) (by decide +kernel))
  refine ⟨?_, ?_⟩
  · rw [hS4EvO]
    exact q_eval_gap (abs_le.mp hS4EvT1Approx).2 hDotT1 hS4BD.2
  · intro a
    rcases fin2_eq_or_eq_other t1 a with hA | hA
    · rw [hA]
      have hSum := plan_list_sum16_abs_le (fun i =>
        numerical32 ((s4.actionValues.get t1).weights.get i).value *
          numerical32 (z4.get i).value) (1 / 5) (fun i => by
        rw [abs_mul]
        exact q_mul_le_of_one (hS4QWT1Abs i) (latentScalar_abs_le (z4.get i))
          (abs_nonneg _) (by decide +kernel))
      have hAdd := le_trans (abs_add_le _ _) (add_le_add hSum hS4T1B)
      exact le_trans (plan_q_abs_le_of_sub hS4EvT1Approx hAdd) (by decide +kernel)
    · rw [hA, hS4EvO]
      exact le_trans (plan_q_abs_le_of_sub (hS4BD.1 (otherFin2 t1)) (hRefAbs (otherFin2 t1)))
        (by decide +kernel)

private theorem withCue_backup_4steps
    (s0 : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions)
    (a0 a1 t1 : Fin 2) (z0 z1 z2 z4 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (hDot : (220 / 100 : ℚ) ≤ ((List.finRange 16).map fun i =>
      numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum)
    (refA : Fin 2 → ℚ) (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (deltaQ : ℚ) (hDQ : -(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1565 / 100))
    (h0 : WithCueS0Inv a0 a1 t1 z0 z1 z2 refA deltaQ s0) :
    let p4 := (runSmdpBackups 4 s0 (v2OptionPolicy probeCfg mask3)).1
    (45 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get (otherFin2 t1)).eval z4).value -
      numerical32 ((p4.actionValues.get t1).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 5) := by
  have hPop0 : 0 < s0.queries.populatedCount := by rw [h0.pop]; exact Nat.zero_lt_succ 3
  have h2 := withCue_step12 s0 mask3 a0 a1 t1 z0 z1 z2 hZ0 hZ1 refA hRefAbs deltaQ h0
  rcases withCue_step3 _ mask3 a0 t1 z0 z2 refA hRefAbs deltaQ hDQ h2 with ⟨c3, h3⟩
  rw [runSmdpBackups_4_eq s0 (v2OptionPolicy probeCfg mask3) hPop0]
  exact withCue_step4_eval _ mask3 a0 t1 z0 z2 z4 hZ0 hDot refA hRefAbs c3 h3

private theorem pushed_queries_p3_full (qs qs0 : QuerySet 16 2 16) (z0 z1 z2 : LatentVec 16)
    (a0 a1 t1 : Fin 2) (hEq : qs = qs0) (hPop : qs0.populatedCount = 3)
    (hRc : qs0.readCursor.val = 1)
    (hE0 : qs0.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩)
    (hE1 : qs0.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ = ⟨z0, a0⟩)
    (hE2 : qs0.entries.get ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ =
      ⟨z1, a1⟩) :
    let qs' := qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
    qs'.populatedCount = 4 ∧ qs'.readCursor.val = 1 ∧
    qs'.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩ ∧
    qs'.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ = ⟨z0, a0⟩ ∧
    qs'.entries.get ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ = ⟨z1, a1⟩ ∧
    qs'.entries.get
      ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12)))⟩ =
      ⟨z2, t1⟩ := by
  subst hEq
  have hPush := querySet_push_eq qs probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
    (by rw [hPop]
        exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12))))
  exact ⟨hPush.1.trans (by rw [hPop]), (congrArg Fin.val hPush.2.2.1).trans hRc,
    (hPush.2.2.2.2 ⟨0, Nat.zero_lt_succ 15⟩ (by rw [hPop]; exact Nat.zero_lt_succ 2)).trans hE0,
    (hPush.2.2.2.2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩
      (by rw [hPop]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 1))).trans hE1,
    (hPush.2.2.2.2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩
      (by rw [hPop]; exact Nat.lt_succ_self 2)).trans hE2,
    (congrArg (fun idx => (qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩).entries.get
      idx) (Fin.ext hPop)).symm.trans hPush.2.2.2.1⟩

theorem planner_t3_perceiving_withCue
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 z4 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (hDot : (220 / 100 : ℚ) ≤ ((List.finRange 16).map fun i =>
      numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum)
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
    (45 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get (otherFin2 t1)).eval z4).value -
      numerical32 ((p4.actionValues.get t1).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 5) := by
  intro inp3 p4
  have hML := smdpModelLearn_fields p3 inp3
  let learned := (smdpModelLearnCosted p3 inp3).val
  have hTrT1 := t3_model_trans_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3
    false (fun h => Bool.noConfusion h)
  dsimp only at hTrT1
  let refA : Fin 2 → ℚ := fun a =>
    if a = a0 then (if a0 = t1 then 137 / 1000 else -(3 / 10))
    else (if a1 = t1 then -(16 / 100) else 0)
  have hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10 := fun a => by
    rcases fin2_cases_ne hNe a with hA | hA
    · rw [hA]
      change |if a0 = a0 then (if a0 = t1 then 137 / 1000 else -(3 / 10)) else _| ≤ 3 / 10
      rw [ite_eq_left rfl]
      by_cases h : a0 = t1
      · rw [ite_eq_left h]; decide +kernel
      · rw [ite_eq_right h]; decide +kernel
    · rw [hA]
      change |if a1 = a0 then _ else (if a1 = t1 then -(16 / 100) else 0)| ≤ 3 / 10
      rw [ite_eq_right hNe]
      by_cases h : a1 = t1
      · rw [ite_eq_left h]; decide +kernel
      · rw [ite_eq_right h]; decide +kernel
  have hLTr : ∀ a : Fin 2,
      TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
        (learned.transitions.get a) ∧
      |numerical32 (learned.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000 := by
    intro a
    by_cases hEq : a = t1
    · subst hEq
      have hE : learned.transitions.get a =
          ((p3.transitions.get a).updateCosted defaultPlannerStepSize z2 z3 r3).val := hML.1
      rw [hE]; refine ⟨hTrT1.1, ?_⟩
      rcases fin2_cases_t1 hNe hS with ⟨hA0, _, _⟩ | ⟨_, hA1, _⟩
      · have h1 := hTrT1.2.2.1
        rw [ite_eq_left hA0] at h1
        change |numerical32 _ - (if a = a0 then (if a0 = a then _ else _) else _)| ≤ _
        rw [ite_eq_left hA0.symm, ite_eq_left hA0]
        exact h1
      · have h1 := hTrT1.2.2.1
        have hNe0 : a0 ≠ a := fun h => hNe (hA1.trans h.symm)
        rw [ite_eq_right hNe0] at h1
        change |numerical32 _ - (if a = a0 then _ else (if a1 = a then _ else _))| ≤ _
        rw [ite_eq_right hNe0.symm, ite_eq_left hA1]
        exact h1
    · rw [hML.2.1 a hEq]
      rcases fin2_cases_ne hNe a with hA | hA
      · rw [hA] at hEq ⊢
        have h1 := hP3.tr0B
        rcases fin2_cases_t1 hNe hS with ⟨hA0, _, _⟩ | ⟨_, _, rfl⟩
        · exact False.elim (hEq hA0)
        · change TransInv _ _ _ _ _ _ _ ∧
            |numerical32 _ - (if a0 = a0 then (if a0 = t1 then _ else _) else _)| ≤ _
          rw [ite_eq_left rfl, ite_eq_right hEq]
          rw [(by decide +kernel : (-1 : ℚ) * (30 / 100) = -(3 / 10))] at h1
          exact ⟨transInv_mono hP3.tr0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel),
            le_trans h1 (by decide +kernel)⟩
      · rw [hA] at hEq ⊢
        change TransInv _ _ _ _ _ _ _ ∧
          |numerical32 _ - (if a1 = a0 then _ else (if a1 = t1 then _ else _))| ≤ _
        rw [ite_eq_right hNe, ite_eq_right hEq, sub_zero]
        exact ⟨transInv_mono hP3.tr1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel),
          le_trans hP3.tr1B (by decide +kernel)⟩
  have hLOpt : ∀ o : Fin 4,
      OptRewardInv (18 / 100) (75 / 100) 1 2 (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p3.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt2.get o) beh2
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask3 z3).get o)
      z2 z3 t1 r3).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask3 z3 o]
    have hO3 : OptRewardInv (1 / 10000) (314 / 1000) (1 / 12000) (7 / 5) (p3.smdpOptions.get o) :=
      optRewardInv_mono (hP3.opt o) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    have hU := smdpOptionModel_update_reward_inv (p3.smdpOptions.get o)
      (p3.optionsGammaAligned o) mask3 o (optTgt2.get o) beh2 z2 z3 t1 r3 16 (1 / 10000)
      (314 / 1000) (1 / 12000) (7 / 5) 1 17 hO3 (by rw [hR3]; decide +kernel)
      (fun i => latentScalar_abs_le (z2.get i)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact optRewardInv_mono hU (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hReal := t3_real_q_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3 beh2 tgt2
  dsimp only at hReal
  let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
  let realRho := realTransitionWeight .retrace tgt2 beh2
  let realTgt := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
  let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p3.actionValues p3.actionValueTraces z2 t1 realTgt).val
  let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p3.stateValue p3.stateValueTrace z2 realTgt).val
  let deltaQ := numerical32 realTgt.value - numerical32 (p3.actionValues.get t1).bias.value
  have hQRef : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value - refA a| ≤ 15 / 100 :=
    fun a => by
      rcases fin2_cases_ne hNe a with hA | hA
      · rw [hA]
        change |numerical32 _ - (if a0 = a0 then _ else _)| ≤ _
        rw [ite_eq_left rfl]; exact hReal.2.2.2.1
      · rw [hA]
        change |numerical32 _ - (if a1 = a0 then _ else _)| ≤ _
        rw [ite_eq_right hNe]; exact hReal.2.2.2.2.1
  have hQWT1Le : ∀ i : Fin 16, |numerical32 ((qRes.1.get t1).weights.get i).value| ≤ 17 / 100 :=
    fun i => by
      have h1 := hReal.2.2.2.2.2.2.1 i
      have hD : |deltaQ| ≤ 1667 / 100 :=
        abs_le.mpr ⟨hReal.1.1, le_trans hReal.1.2 (by decide +kernel)⟩
      have hP : |(1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1667 / 10000 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100), mul_assoc]
        exact le_trans
          (mul_le_mul_of_nonneg_left
            (q_mul_le_of_one hD (latentScalar_abs_le (z2.get i))
              (abs_nonneg _) (by decide +kernel))
            (by decide +kernel)) (by decide +kernel)
      exact le_trans (plan_q_abs_le_of_sub h1 hP) (by decide +kernel)
  have hRWQDiff : ∀ i : Fin 16,
      |numerical32 ((learned.transitions.get t1).rewardWeights.get i).value -
        numerical32 ((qRes.1.get t1).weights.get i).value| ≤ 1 / 100 := by
    have hVNext : numerical32 (p3.stateValue.eval z3).value =
        numerical32 p3.stateValue.bias.value :=
      linearHead_eval16_zeroWeights p3.stateValue z3 hP3.vZW
    have hVB3 : |numerical32 p3.stateValue.bias.value| ≤ 335 / 1000 :=
      le_trans hP3.vB (by decide +kernel)
    have hRTApprox := bellmanTarget_approx r3 (p3.stateValue.eval z3)
      (by rw [hR3]; decide +kernel) (by rw [hVNext]; exact le_trans hVB3 (by decide +kernel))
    rw [hR3, hVNext] at hRTApprox
    have hQT1Abs : |numerical32 (p3.actionValues.get t1).bias.value| ≤ 332 / 1000 := by
      rcases fin2_cases_t1 hNe hS with ⟨rfl, _, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact le_trans (plan_q_abs_le_of_sub hP3.qB0
          (by decide +kernel : |(1 : ℚ) * (30 / 100)| ≤ 3 / 10)) (by decide +kernel)
      · exact le_trans hP3.qB1 (by decide +kernel)
    have hE : learned.transitions.get t1 =
        ((p3.transitions.get t1).updateCosted defaultPlannerStepSize z2 z3 r3).val := hML.1
    intro i; rw [hE]
    exact q_rw_q_diff (hTrT1.2.2.2 i) (hReal.2.2.2.2.2.2.1 i) hRTApprox hTrT1.2.1 hVB3 hQT1Abs
      rfl (latentScalar_abs_le (z2.get i))
  have hPQ := pushed_queries_p3_full learned.queries p3.queries z0 z1 z2 a0 a1 t1
    hML.2.2.2.1 hP3.pop hP3.rc hP3.e0 hP3.e1 hP3.e2
  have hLap : p4 = (runSmdpBackups 4 { learned with
        queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 } (v2OptionPolicy probeCfg mask3)).1 := by
    have hF := smdpLearnAndPlan_fields p3 (v2OptionPolicy probeCfg mask3) inp3
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  rw [hLap]
  exact withCue_backup_4steps _ mask3 a0 a1 t1 z0 z1 z2 z4 hZ0 hZ1 hDot refA hRefAbs deltaQ
    hReal.1
    ⟨hPQ.1, hPQ.2.1, hPQ.2.2.1, hPQ.2.2.2.1, hPQ.2.2.2.2.1, hPQ.2.2.2.2.2,
     hLTr, hLOpt, hReal.2.2.2.2.2.2.2.2.2.1, hReal.2.2.2.2.2.2.2.2.1, hQRef, hReal.2.2.1,
     hReal.2.2.2.2.2.2.1, hQWT1Le, hReal.2.2.2.2.2.1, hRWQDiff⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Plan
