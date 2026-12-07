module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix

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

private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_add_01_sub (b x : ℚ) :
    b + (1 / 100) * (x - b) = (99 / 100) * b + (1 / 100) * x := by
  ring

private theorem q_t1_vstep {a b a' b' u : ℚ} (hu : 0 ≤ u)
    (h1 : a + 1 / 100 ≤ a') (h2 : b + 1 / 10000 ≤ b') :
    (a * u + b) + (1 / 100) * u + 1 / 10000 ≤ a' * u + b' := by
  rw [show (a * u + b) + (1 / 100) * u + 1 / 10000 =
      (a + 1 / 100) * u + (b + 1 / 10000) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hu) h2

private theorem q_t1_qstep {c d a b c' d' u : ℚ} (hu : 0 ≤ u)
    (h1 : c + (1 / 100) * a ≤ c') (h2 : d + (1 / 100) * b + 1 / 15000 ≤ d') :
    (c * u + d) + (1 / 100) * (a * u + b) + 1 / 15000 ≤ c' * u + d' := by
  rw [show (c * u + d) + (1 / 100) * (a * u + b) + 1 / 15000 =
      (c + (1 / 100) * a) * u + (d + (1 / 100) * b + 1 / 15000) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hu) h2

private theorem q_aff_le_one {a b u : ℚ} (hu : u ≤ 3 / 10) (ha : 0 ≤ a)
    (h : a * (3 / 10) + b ≤ 1) : a * u + b ≤ 1 :=
  le_trans (add_le_add (mul_le_mul_of_nonneg_left hu ha) le_rfl) h

private theorem q_abs_le_of_sub_add {x y e B B' : ℚ}
    (hE : |x - y| ≤ e) (hB : |y| ≤ B) (hLe : B + e ≤ B') : |x| ≤ B' :=
  le_trans (plan_q_abs_le_of_sub hE hB) hLe

private theorem q_abs_add_le_const {x y A B C : ℚ}
    (hx : |x| ≤ A) (hy : |y| ≤ B) (hC : A + B ≤ C) : |x + y| ≤ C :=
  le_trans (abs_add_le x y) (le_trans (add_le_add hx hy) hC)

private theorem q_abs_sub_le_const {x y A B C : ℚ}
    (hx : |x| ≤ A) (hy : |y| ≤ B) (hC : A + B ≤ C) : |x - y| ≤ C :=
  le_trans (abs_sub x y) (le_trans (add_le_add hx hy) hC)

private theorem q_prim_approx {pt r v r0 e1 e2 e : ℚ}
    (h1 : |pt - (r + (127 / 128) * v)| ≤ e1) (h2 : |r - r0| ≤ e2) (he : e1 + e2 ≤ e) :
    |pt - (r0 + (127 / 128) * v)| ≤ e := by
  rw [show pt - (r0 + (127 / 128) * v) = (pt - (r + (127 / 128) * v)) + (r - r0) by ring]
  exact q_abs_add_le_const h1 h2 he

private theorem q_lin_le {u a1 b1 a2 b2 : ℚ} (hu : 1 / 100 ≤ u) (ha : a1 ≤ a2)
    (hC : a1 * (1 / 100) + b1 ≤ a2 * (1 / 100) + b2) : a1 * u + b1 ≤ a2 * u + b2 := by
  have hDiff : (a2 * u + b2) - (a1 * u + b1) =
      (a2 - a1) * (u - 1 / 100) + ((a2 * (1 / 100) + b2) - (a1 * (1 / 100) + b1)) := by ring
  exact sub_nonneg.mp (hDiff ▸ add_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)) (sub_nonneg.mpr hC))

private theorem q_v_step_abs {b' b pred jt VB M : ℚ}
    (hUB : |b' - (b + (1 / 100) * (jt - pred))| ≤ 1 / 30000) (hPred : pred = b)
    (hVB : |b| ≤ VB) (hJT : |jt| ≤ M + VB + 1 / 10000) :
    |b'| ≤ VB + (1 / 100) * M + 1 / 20000 := by
  rw [hPred] at hUB
  have hEx : |b + (1 / 100) * (jt - b)| ≤ VB + (1 / 100) * M + 1 / 1000000 := by
    rw [q_add_01_sub]
    have hTri := abs_add_le ((99 / 100) * b) ((1 / 100) * jt)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100),
      abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
    have hBnd := add_le_add
      (mul_le_mul_of_nonneg_left hVB (q_div_nn 99 100))
      (mul_le_mul_of_nonneg_left hJT (q_div_nn 1 100))
    exact le_trans hTri (le_trans hBnd (le_of_eq (by ring)))
  exact q_abs_le_of_sub_add hUB hEx (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))

private theorem q_q_step_diff {b' b pred pt r v ref dQ eR VB : ℚ}
    (hUB : |b' - (b + (1 / 100) * (pt - pred))| ≤ 1 / 30000) (hPred : pred = b)
    (hPA : |pt - (r + (127 / 128) * v)| ≤ 2 / 50000)
    (hDQ : |b - ref| ≤ dQ) (hER : |r - ref| ≤ eR) (hVB : |v| ≤ VB) :
    |b' - ref| ≤ dQ + (1 / 100) * (eR + VB) + 1 / 20000 := by
  rw [hPred] at hUB
  have hDQNN : 0 ≤ dQ := le_trans (abs_nonneg _) hDQ
  have hVBNN : 0 ≤ VB := le_trans (abs_nonneg _) hVB
  rw [show b' - ref = (b' - (b + (1 / 100) * (pt - b))) +
      ((99 / 100) * (b - ref) +
        (1 / 100) * ((pt - (r + (127 / 128) * v)) + ((r - ref) + (127 / 128) * v))) by ring]
  have hT4 : |(r - ref) + (127 / 128) * v| ≤ eR + VB := by
    refine le_trans (abs_add_le _ _) (add_le_add hER ?_)
    rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 127 / 128 from q_div_nn 127 128)]
    exact le_trans (mul_le_mul_of_nonneg_left hVB (q_div_nn 127 128))
      (mul_le_of_le_one_left hVBNN (by norm_num))
  have hT3 : |(pt - (r + (127 / 128) * v)) + ((r - ref) + (127 / 128) * v)| ≤
      2 / 50000 + (eR + VB) := le_trans (abs_add_le _ _) (add_le_add hPA hT4)
  have hT2 : |(99 / 100) * (b - ref) +
      (1 / 100) * ((pt - (r + (127 / 128) * v)) + ((r - ref) + (127 / 128) * v))| ≤
      dQ + (1 / 100) * (2 / 50000 + (eR + VB)) := by
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 99 / 100 from q_div_nn 99 100)]
      exact le_trans (mul_le_mul_of_nonneg_left hDQ (q_div_nn 99 100))
        (mul_le_of_le_one_left hDQNN (by norm_num))
    · rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100)]
      exact mul_le_mul_of_nonneg_left hT3 (q_div_nn 1 100)
  have h1 := le_trans (abs_add_le _ _) (add_le_add hUB hT2)
  rw [show (1 / 30000 : ℚ) + (dQ + (1 / 100) * (2 / 50000 + (eR + VB))) =
      dQ + (1 / 100) * (eR + VB) + ((1 / 100) * (2 / 50000) + 1 / 30000) by ring] at h1
  exact le_trans h1 (add_le_add le_rfl (by norm_num))

private theorem q_sub_zero_add {a s b e : ℚ} (h : |a - (s + b)| ≤ e) (hs : s = 0) :
    |a - b| ≤ e := by
  rwa [hs, zero_add] at h

private theorem q_sub_scaled_err {a p s R1 : ℚ}
    (hA : |a - (1 / 100) * (s * R1 - p)| ≤ 1 / 30000) (hP : |p| ≤ 1 / 50000) :
    |a - s * (R1 / 100)| ≤ 1 / 25000 := by
  rw [show a - s * (R1 / 100) = (a - (1 / 100) * (s * R1 - p)) - (1 / 100) * p by ring]
  have hTri := abs_sub (a - (1 / 100) * (s * R1 - p)) ((1 / 100) * p)
  rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100)] at hTri
  exact le_trans (le_trans hTri (add_le_add hA (mul_le_mul_of_nonneg_left hP (q_div_nn 1 100))))
    (by norm_num)

private theorem q_bellman_diff {rt r v s R1 : ℚ}
    (hRT : |rt - (r + (127 / 128) * v)| ≤ 1 / 50000) (hr : r = s * R1) (hv : |v| ≤ 1 / 4000) :
    |rt - s * R1| ≤ 1 / 3000 := by
  rw [show rt - s * R1 = (rt - (r + (127 / 128) * v)) + (127 / 128) * v by rw [hr]; ring]
  have hTri := abs_add_le (rt - (r + (127 / 128) * v)) ((127 / 128) * v)
  rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 127 / 128 from q_div_nn 127 128)] at hTri
  exact le_trans (le_trans hTri (add_le_add hRT (mul_le_mul_of_nonneg_left hv (q_div_nn 127 128))))
    (by norm_num)

private theorem q_qb0_real_diff {q' q rt s R1 : ℚ}
    (hA : |q' - (q + (1 / 100) * (rt - q))| ≤ 1 / 30000)
    (hQ : |q| ≤ 1 / 4000) (hRT : |rt - s * R1| ≤ 1 / 3000) :
    |q' - s * (R1 / 100)| ≤ 1 / 3000 := by
  rw [show q' - s * (R1 / 100) =
      (q' - (q + (1 / 100) * (rt - q))) + ((99 / 100) * q + (1 / 100) * (rt - s * R1)) by ring]
  have hT2 := abs_add_le ((99 / 100) * q) ((1 / 100) * (rt - s * R1))
  rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 99 / 100 from q_div_nn 99 100),
    abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100)] at hT2
  have h2 := le_trans hT2 (add_le_add (mul_le_mul_of_nonneg_left hQ (q_div_nn 99 100))
    (mul_le_mul_of_nonneg_left hRT (q_div_nn 1 100)))
  exact le_trans (le_trans (abs_add_le _ _) (add_le_add hA h2)) (by norm_num)

private theorem q_vb_real_abs {v' v pred rt tr R1 : ℚ}
    (hA : |v' - (v + (1 / 100) * (rt - pred) * tr)| ≤ 1 / 30000) (hPred : pred = v)
    (hV : |v| ≤ 1 / 4000) (hRT : |rt| ≤ R1 + 1 / 3000)
    (hTr : |tr| ≤ 1 + 1 / 50000) (hLo : 1 ≤ R1) (hHi : R1 ≤ 30) :
    |v'| ≤ R1 / 100 + 1 / 2000 := by
  rw [hPred] at hA
  have hDiff : |rt - v| ≤ R1 + 1 / 1500 :=
    q_abs_sub_le_const hRT hV (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))
  have hProd : |(1 / 100) * (rt - v) * tr| ≤ R1 / 100 + 1 / 5000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100), mul_assoc]
    have h1 := mul_le_mul hDiff hTr (abs_nonneg _)
      (add_nonneg (le_trans zero_le_one hLo) (q_div_nn 1 1500))
    have h2 : (R1 + 1 / 1500) * (1 + 1 / 50000) ≤ R1 + 1 / 50 := by
      rw [show (R1 + 1 / 1500) * (1 + 1 / 50000) =
          R1 + (R1 * (1 / 50000) + (1 / 1500) * (1 + 1 / 50000)) by ring]
      exact add_le_add le_rfl
        (le_trans (add_le_add (mul_le_mul_of_nonneg_right hHi (q_div_nn 1 50000)) le_rfl)
          (by norm_num))
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (q_div_nn 1 100))
      (le_of_eq (by ring))
  exact q_abs_le_of_sub_add hA (le_trans (abs_add_le _ _) (add_le_add hV hProd)) (by
    rw [show (1 / 4000 : ℚ) + (R1 / 100 + 1 / 5000) + 1 / 30000 =
        R1 / 100 + (1 / 4000 + 1 / 5000 + 1 / 30000) by ring]
    exact add_le_add le_rfl (by norm_num))

theorem headZeroWeights_abs_zero {h : LinearHead 16} (hz : HeadZeroWeights h) (i : Fin 16) :
    |numerical32 (h.weights.get i).value| ≤ 0 := by
  rw [hz i, abs_zero]

theorem traceZeroWeights_abs_zero {tr : LinearTrace 16} (hz : TraceZeroWeights tr) (i : Fin 16) :
    |numerical32 (tr.weights.get i).value| ≤ 0 := by
  rw [hz i, abs_zero]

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

theorem v2OptionNextPolicies_get (mask : ActionMask probeCfg.maxActions) (z : LatentVec 16)
    (o : Fin 4) :
    (v2OptionNextPolicies probeCfg mask z).get o = v2OptionPolicy probeCfg mask o z := by
  unfold v2OptionNextPolicies
  exact plan_vec_get_ofFn
    (fun opt : Fin probeCfg.optionCount => v2OptionPolicy probeCfg mask opt z) o

theorem v2OptionTermProbs_get (o : Fin 4) :
    (v2OptionTermProbs probeCfg).get o = defaultOptionTermProb := by
  unfold v2OptionTermProbs
  exact plan_vec_get_replicate defaultOptionTermProb o

theorem list_sum16_zero_right (w : Fin 16 → ℚ) (z : LatentVec 16) (hZ : ZeroLatentVec z) :
    ((List.finRange 16).map fun i => w i * numerical32 (z.get i).value).sum = 0 := by
  have hL : ∀ xs : List (Fin 16),
      (xs.map fun i => w i * numerical32 (z.get i).value).sum = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.sum_cons, hZ i, mul_zero, zero_add, ih]
  exact hL (List.finRange 16)

theorem querySet_push_eq {cap : Nat} (qs : QuerySet 16 2 cap) (hCap : 0 < cap)
    (q : LatentQuery 16 2) (hLt : qs.populatedCount < cap) :
    let qs' := qs.push hCap q
    qs'.populatedCount = qs.populatedCount + 1 ∧
    qs'.writeCursor.val = (qs.populatedCount + 1) % cap ∧
    qs'.readCursor = qs.readCursor ∧
    qs'.entries.get ⟨qs.populatedCount, hLt⟩ = q ∧
    (∀ i : Fin cap, i.val < qs.populatedCount → qs'.entries.get i = qs.entries.get i) := by
  intro qs'
  have hW : qs.writeCursor.val = qs.populatedCount := qs.writeCursorAligned hLt
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · change min (qs.populatedCount + 1) cap = qs.populatedCount + 1; omega
  · change (qs.writeCursor.val + 1) % cap = (qs.populatedCount + 1) % cap; rw [hW]
  · change (qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt).get
      ⟨qs.populatedCount, hLt⟩ = q
    exact plan_vec_get_set_eq qs.entries qs.writeCursor ⟨qs.populatedCount, hLt⟩ q hW.symm
  · intro i hi
    change (qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt).get i = qs.entries.get i
    exact plan_vec_get_set_ne qs.entries qs.writeCursor i q (by omega)

theorem querySet_next_eq {cap : Nat} (qs : QuerySet 16 2 cap)
    (hPop : 0 < qs.populatedCount) (slot : Fin cap)
    (hSlot : qs.readCursor.val % qs.populatedCount = slot.val) :
    let p := qs.nextPopulatedQuery hPop
    p.2.1 = qs.entries.get slot ∧
    p.2.2.entries = qs.entries ∧
    p.2.2.writeCursor = qs.writeCursor ∧
    p.2.2.populatedCount = qs.populatedCount ∧
    p.2.2.readCursor.val = (qs.readCursor.val + 1) % qs.populatedCount := by
  intro p
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  dsimp only [p, QuerySet.nextPopulatedQuery]
  congr 1; exact Fin.ext hSlot

private theorem q_tot_le_38 {M VB QB : ℚ} (hM : M ≤ 5) (hV : VB ≤ 5) (hQ : QB ≤ 5) :
    M + VB + 1 / 10000 + 16 * 0 + QB ≤ 38 :=
  le_trans (add_le_add (add_le_add (add_le_add (add_le_add hM hV) le_rfl) le_rfl) hQ) (by norm_num)

theorem zeroLatent_backup_step
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (mask : ActionMask probeCfg.maxActions)
    (hPop : 0 < state.queries.populatedCount)
    (hZQ : ZeroLatentVec (state.queries.nextPopulatedQuery hPop).2.1.latent)
    (DW RIn ROut B RW RB OW OB OTrW OTrB VB QB M refQ eR dQ : ℚ)
    (hTrans : TransInv DW RIn ROut B RW RB
      (state.transitions.get (state.queries.nextPopulatedQuery hPop).2.1.action))
    (hOpt : OptRewardInv OW OB OTrW OTrB
      (state.smdpOptions.get ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩))
    (hVZW : HeadZeroWeights state.stateValue)
    (hQZW : ∀ a : Fin 2, HeadZeroWeights (state.actionValues.get a))
    (hVB : |numerical32 state.stateValue.bias.value| ≤ VB)
    (hQB : ∀ a : Fin 2, |numerical32 (state.actionValues.get a).bias.value| ≤ QB)
    (hSmall : DW + (16 * RIn + 1 / 1000000) * ROut + B ≤ 3 / 50)
    (hRInLe : RIn ≤ 1 / 8) (hRWLe : RW ≤ 1) (hRBLe : RB ≤ 5)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1) (hOBLe : OB ≤ 5)
    (hVBLe : VB ≤ 5) (hQBLe : QB ≤ 5)
    (hRBM : 16 * RW + RB ≤ M) (hOM : 16 * OW + OB ≤ M) (hMLe : M ≤ 5)
    (hER : |numerical32
      (state.transitions.get (state.queries.nextPopulatedQuery hPop).2.1.action).rewardBias.value -
      refQ| ≤ eR)
    (hDQ : |numerical32
      (state.actionValues.get (state.queries.nextPopulatedQuery hPop).2.1.action).bias.value -
      refQ| ≤ dQ) :
    let next := smdpDynaBackupStep state (v2OptionPolicy probeCfg mask)
    let pulled := state.queries.nextPopulatedQuery hPop
    let q := pulled.2.1
    next.transitions = state.transitions ∧
    next.smdpOptions = state.smdpOptions ∧
    next.stateValueTrace = state.stateValueTrace ∧
    next.actionValueTraces = state.actionValueTraces ∧
    next.track = state.track ∧
    next.queries = pulled.2.2 ∧
    HeadZeroWeights next.stateValue ∧
    (∀ a : Fin 2, HeadZeroWeights (next.actionValues.get a)) ∧
    |numerical32 next.stateValue.bias.value| ≤ VB + (1 / 100) * M + 1 / 20000 ∧
    (∀ a : Fin 2, a ≠ q.action → next.actionValues.get a = state.actionValues.get a) ∧
    |numerical32 (next.actionValues.get q.action).bias.value - refQ| ≤
      dQ + (1 / 100) * (eR + VB) + 1 / 20000 := by
  intro next pulled q
  have hF := smdpDynaBackupStep_fields state (v2OptionPolicy probeCfg mask) hPop
  have hVW0 : ∀ i : Fin 16, |numerical32 (state.stateValue.weights.get i).value| ≤ 0 :=
    headZeroWeights_abs_zero hVZW
  have hTB := smdpDynaBackupStep_target_bounds state mask hPop DW RIn ROut B RW RB OW OB OTrW OTrB
    0 VB hTrans hOpt hVW0 hVB hSmall hRInLe hRWLe hRBLe hOWNN hOWLe hOBLe zero_le_one hVBLe
  dsimp only at hF hTB
  set primPred := ((state.transitions.get q.action).predictCosted q.latent).val
  set vNextPrim := state.stateValue.eval primPred.nextLatent
  set primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
  set opt : Fin 4 :=
    ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))⟩
  set optPred := ((state.smdpOptions.get opt).expectedPredictCosted q.latent
    (v2OptionPolicy probeCfg mask opt q.latent)).val
  set optTarget := (smdpBellmanTargetCosted state.stateValue optPred).val
  set jointTarget := maxValueScalar primTarget optTarget
  have hRewZ : |numerical32 primPred.reward.value -
      numerical32 (state.transitions.get q.action).rewardBias.value| ≤ 1 / 50000 :=
    q_sub_zero_add hTB.2.1 (list_sum16_zero_right _ q.latent hZQ)
  have hVN : numerical32 vNextPrim.value = numerical32 state.stateValue.bias.value :=
    linearHead_eval16_zeroWeights state.stateValue primPred.nextLatent hVZW
  have hPrimApprox : |numerical32 primTarget.value -
      (numerical32 (state.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 state.stateValue.bias.value)| ≤ 2 / 50000 := by
    have hP0 := hTB.2.2.2.2.1
    rw [hVN] at hP0
    exact q_prim_approx hP0 hRewZ (by norm_num)
  have hPrimAbs : |numerical32 primTarget.value| ≤ M + VB + 1 / 10000 := by
    have hRWNN : 0 ≤ RW := le_trans (abs_nonneg _)
      (hTrans.rewW ⟨0, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩)
    have hRBLeM : |numerical32 (state.transitions.get q.action).rewardBias.value| ≤ M :=
      le_trans hTrans.rewB
        (le_trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg 16) hRWNN)) hRBM)
    have hVSc : |(127 / 128) * numerical32 state.stateValue.bias.value| ≤ VB := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 127 / 128 from q_div_nn 127 128)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)) hVB
    exact q_abs_le_of_sub_add hPrimApprox (q_abs_add_le_const hRBLeM hVSc le_rfl)
      (add_le_add le_rfl (by norm_num))
  have hJointAbs : |numerical32 jointTarget.value| ≤ M + VB + 1 / 10000 := by
    have hOptLe : |numerical32 optTarget.value| ≤ M + VB + 1 / 10000 := by
      have hO : |numerical32 optTarget.value| ≤ (16 * OW + OB) + (16 * 0 + VB) + 1 / 10000 :=
        hTB.2.2.2.2.2.1
      rw [mul_zero, zero_add] at hO
      exact le_trans hO (add_le_add (add_le_add hOM le_rfl) le_rfl)
    exact maxValueScalar_abs_le primTarget optTarget _ hPrimAbs hOptLe
  have hQUpd := linearHead_update_bounds (state.actionValues.get q.action) q.latent primTarget
    0 QB (M + VB + 1 / 10000) (headZeroWeights_abs_zero (hQZW q.action)) (hQB q.action) hPrimAbs
    zero_le_two (le_trans hQBLe (by norm_num)) (q_tot_le_38 hMLe hVBLe hQBLe)
  have hVUpd := linearHead_update_bounds state.stateValue q.latent jointTarget
    0 VB (M + VB + 1 / 10000) hVW0 hVB hJointAbs
    zero_le_two (le_trans hVBLe (by norm_num)) (q_tot_le_38 hMLe hVBLe hVBLe)
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, ?_, ?_, ?_,
    hF.2.2.2.2.2.2.2.1, ?_⟩
  · intro i
    have hE := hF.2.2.2.2.2.2.2.2
    change numerical32 (next.stateValue.weights.get i).value = 0
    rw [hE]
    exact (hVUpd.2.2.1 hZQ i).trans (hVZW i)
  · intro a i
    by_cases hEq : a = q.action
    · subst hEq
      have hE := hF.2.2.2.2.2.2.1
      change numerical32 ((next.actionValues.get q.action).weights.get i).value = 0
      rw [hE]
      exact (hQUpd.2.2.1 hZQ i).trans (hQZW q.action i)
    · have hE := hF.2.2.2.2.2.2.2.1 a hEq
      change numerical32 ((next.actionValues.get a).weights.get i).value = 0
      rw [hE]; exact hQZW a i
  · rw [hF.2.2.2.2.2.2.2.2]
    exact q_v_step_abs hVUpd.1 (hVUpd.2.2.2.2 hVZW) hVB hJointAbs
  · rw [hF.2.2.2.2.2.2.1]
    exact q_q_step_diff hQUpd.1 (hQUpd.2.2.2.2 (hQZW q.action)) hPrimApprox hDQ hER hVB

structure PrefixP1 (a0 : Fin 2) (z0 : LatentVec 16)
    (p1 : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : p1.queries.populatedCount = 1
  wc : p1.queries.writeCursor.val = 1
  rc : p1.queries.readCursor.val = 0
  e0 : p1.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 0 0 0 (p1.transitions.get a)
  opt : ∀ o : Fin 4, OptRewardInv 0 0 0 0 (p1.smdpOptions.get o)
  vZW : HeadZeroWeights p1.stateValue
  vTZ : TraceZeroWeights p1.stateValueTrace
  vB : |numerical32 p1.stateValue.bias.value| ≤ 1 / 4000
  vTB : numerical32 p1.stateValueTrace.bias.value = 0
  qZW : ∀ a : Fin 2, HeadZeroWeights (p1.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (p1.actionValueTraces.get a)
  qB : ∀ a : Fin 2, |numerical32 (p1.actionValues.get a).bias.value| ≤ 1 / 4000
  qTB : ∀ a : Fin 2, numerical32 (p1.actionValueTraces.get a).bias.value = 0

structure PrefixP2 (a0 a1 : Fin 2) (z0 : LatentVec 16) (s R1 : ℚ)
    (p2 : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : p2.queries.populatedCount = 2
  wc : p2.queries.writeCursor.val = 2
  rc : p2.queries.readCursor.val = 0
  e0 : p2.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  e1 : p2.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (R1 / 100 + 1 / 10000) (p2.transitions.get a0)
  tr0B : |numerical32 (p2.transitions.get a0).rewardBias.value - s * (R1 / 100)| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 0 0 0 (p2.transitions.get a1)
  opt : ∀ o : Fin 4,
    OptRewardInv (1 / 25000) (R1 / 100 + 1 / 1000) (1 / 20000) (4 / 5) (p2.smdpOptions.get o)
  vZW : HeadZeroWeights p2.stateValue
  vTZ : TraceZeroWeights p2.stateValueTrace
  vB : |numerical32 p2.stateValue.bias.value| ≤ (104 / 100) * (R1 / 100) + 1 / 500
  vTBLo : -(1 / 1000) ≤ numerical32 p2.stateValueTrace.bias.value
  vTBHi : numerical32 p2.stateValueTrace.bias.value ≤ 1 + 1 / 50000
  qZW : ∀ a : Fin 2, HeadZeroWeights (p2.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (p2.actionValueTraces.get a)
  qB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (R1 / 100)| ≤
    (5 / 100) * (R1 / 100) + 1 / 1000
  qB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000
  qTB0 : numerical32 (p2.actionValueTraces.get a0).bias.value = 1
  qTB1 : numerical32 (p2.actionValueTraces.get a1).bias.value = 0

structure PrefixP3 (a0 a1 : Fin 2) (z0 z1 : LatentVec 16) (s R1 : ℚ)
    (p3 : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : p3.queries.populatedCount = 3
  wc : p3.queries.writeCursor.val = 3
  rc : p3.queries.readCursor.val = 1
  e0 : p3.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  e1 : p3.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩
  e2 : p3.queries.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (R1 / 100 + 1 / 10000) (p3.transitions.get a0)
  tr0B : |numerical32 (p3.transitions.get a0).rewardBias.value - s * (R1 / 100)| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000) (p3.transitions.get a1)
  tr1B : |numerical32 (p3.transitions.get a1).rewardBias.value| ≤ 1 / 20000
  opt : ∀ o : Fin 4, OptRewardInv (1 / 10000) ((104 / 100) * (R1 / 100) + 2 / 1000)
    (1 / 12000) (7 / 5) (p3.smdpOptions.get o)
  vZW : HeadZeroWeights p3.stateValue
  vTZ : TraceZeroWeights p3.stateValueTrace
  vB : |numerical32 p3.stateValue.bias.value| ≤ (11 / 10) * (R1 / 100) + 1 / 200
  vTBLo : -(1 / 1000) ≤ numerical32 p3.stateValueTrace.bias.value
  vTBHi : numerical32 p3.stateValueTrace.bias.value ≤ 9 / 5 + 1 / 1000
  qZW : ∀ a : Fin 2, HeadZeroWeights (p3.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (p3.actionValueTraces.get a)
  qB0 : |numerical32 (p3.actionValues.get a0).bias.value - s * (R1 / 100)| ≤
    (1 / 10) * (R1 / 100) + 2 / 1000
  qB1 : |numerical32 (p3.actionValues.get a1).bias.value| ≤
    (25 / 1000) * (R1 / 100) + 1 / 1000
  qTB0 : |numerical32 (p3.actionValueTraces.get a0).bias.value - (127 / 128) * (4 / 5)| ≤
    1 / 5000
  qTB1 : numerical32 (p3.actionValueTraces.get a1).bias.value = 1

theorem fin2_cases_ne {a0 a1 : Fin 2} (hNe : a1 ≠ a0) (a : Fin 2) : a = a0 ∨ a = a1 := by
  omega

private structure T0BkInv (a0 : Fin 2) (z0 : LatentVec 16) (B : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 1
  wc : st.queries.writeCursor.val = 1
  rc : st.queries.readCursor.val = 0
  e0 : st.queries.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩ = ⟨z0, a0⟩
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 0 0 0 (st.transitions.get a)
  opt : ∀ o : Fin 4, OptRewardInv 0 0 0 0 (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  vTZ : TraceZeroWeights st.stateValueTrace
  vB : |numerical32 st.stateValue.bias.value| ≤ B
  vTB : numerical32 st.stateValueTrace.bias.value = 0
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)
  qB : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ B
  qTB : ∀ a : Fin 2, numerical32 (st.actionValueTraces.get a).bias.value = 0

private theorem q_zero_small : (0 : ℚ) + (16 * (1 / 16) + 1 / 1000000) * 0 + 0 ≤ 3 / 50 := by
  rw [mul_zero, add_zero, zero_add]; exact q_div_nn 3 50

private theorem t0_backup_step (a0 : Fin 2) (z0 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (mask0 : ActionMask probeCfg.maxActions) (st : SmdpPlannerState probeCfg.plannerConfig)
    (B : ℚ) (hBLe : B ≤ 1 / 4000) (h : T0BkInv a0 z0 B st) :
    T0BkInv a0 z0 (B + 1 / 16000) (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask0)) := by
  let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask0)
  have hPopS : 0 < st.queries.populatedCount := by rw [h.pop]; exact Nat.zero_lt_one
  have hNxt := querySet_next_eq st.queries hPopS ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩
    (by rw [h.pop, h.rc])
  have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z0, a0⟩ := hNxt.1.trans h.e0
  have hZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
    rw [hQEq]; exact hZ0
  have hB5 : B ≤ 5 := le_trans hBLe (by norm_num)
  have hBk := zeroLatent_backup_step st mask0 hPopS hZ 0 (1 / 16) 0 0 0 0 0 0 0 0 B B 0 0 0 B
    (h.tr _) (h.opt _) h.vZW h.qZW h.vB h.qB
    q_zero_small (by norm_num) zero_le_one (Nat.cast_nonneg 5)
    le_rfl zero_le_one (Nat.cast_nonneg 5) hB5 hB5
    (by rw [mul_zero, add_zero]) (by rw [mul_zero, add_zero]) (Nat.cast_nonneg 5)
    (by rw [sub_zero]; exact (h.tr _).rewB) (by rw [sub_zero]; exact h.qB _)
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
  refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans h.pop),
    (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
      ((congrArg Fin.val hNxt.2.2.1).trans h.wc),
    (congrArg (fun qs => qs.readCursor.val) hQSt).trans
      (hNxt.2.2.2.2.trans (by rw [h.pop, h.rc])),
    (congrArg (fun qs => qs.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩) hNxt.2.1).trans
        h.e0),
    fun a => by rw [hBk.1]; exact h.tr a,
    fun o => by rw [hBk.2.1]; exact h.opt o,
    hBk.2.2.2.2.2.2.1, by rw [hBk.2.2.1]; exact h.vTZ,
    by have h1 : |numerical32 st'.stateValue.bias.value| ≤ B + (1 / 100) * 0 + 1 / 20000 :=
        hBk.2.2.2.2.2.2.2.2.1
       rw [mul_zero, add_zero] at h1
       exact le_trans h1 (add_le_add le_rfl (by norm_num)),
    by rw [hBk.2.2.1]; exact h.vTB, hBk.2.2.2.2.2.2.2.1,
    fun a => by rw [hBk.2.2.2.1]; exact h.qTZ a, fun a => ?_,
    fun a => by rw [hBk.2.2.2.1]; exact h.qTB a⟩
  by_cases hEq : a = (st.queries.nextPopulatedQuery hPopS).2.1.action
  · subst hEq
    have h1 : |numerical32 (st'.actionValues.get _).bias.value - 0| ≤
        B + (1 / 100) * (0 + B) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
    rw [sub_zero, zero_add, add_assoc] at h1
    exact le_trans h1 (add_le_add le_rfl
      (le_trans (add_le_add (mul_le_mul_of_nonneg_left hBLe (q_div_nn 1 100)) le_rfl)
        (by norm_num)))
  · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a hEq
    change |numerical32 (st'.actionValues.get a).bias.value| ≤ _
    rw [hNE]; exact le_trans (h.qB a) (le_add_of_nonneg_right (q_div_nn 1 16000))

private theorem t0_backup_4steps (a0 : Fin 2) (z0 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (mask0 : ActionMask probeCfg.maxActions) (st : SmdpPlannerState probeCfg.plannerConfig)
    (h0 : T0BkInv a0 z0 0 st) :
    PrefixP1 a0 z0 (runSmdpBackups 4 st (v2OptionPolicy probeCfg mask0)).1 := by
  have hPop : 0 < st.queries.populatedCount := by rw [h0.pop]; exact Nat.zero_lt_one
  have h1 := t0_backup_step a0 z0 hZ0 mask0 st 0 (by norm_num) h0
  have h2 := t0_backup_step a0 z0 hZ0 mask0 _ _ (by norm_num) h1
  have h3 := t0_backup_step a0 z0 hZ0 mask0 _ _ (by norm_num) h2
  have h4 := t0_backup_step a0 z0 hZ0 mask0 _ _ (by norm_num) h3
  have hB4 : ((((0 : ℚ) + 1 / 16000) + 1 / 16000) + 1 / 16000) + 1 / 16000 ≤ 1 / 4000 := by
    norm_num
  rw [runSmdpBackups_4_eq st (v2OptionPolicy probeCfg mask0) hPop]
  exact ⟨h4.pop, h4.wc, h4.rc, h4.e0, h4.tr, h4.opt, h4.vZW, h4.vTZ,
    le_trans h4.vB hB4, h4.vTB, h4.qZW, h4.qTZ,
    fun a => le_trans (h4.qB a) hB4, h4.qTB⟩

theorem planner_t0_step (a0 : Fin 2) (z0 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (mask0 : ActionMask probeCfg.maxActions) (tr : OptionTrack)
    (hTr : tr.Valid probeCfg.optionCount) :
    let p0 := SmdpPlannerState.initial probeCfg.plannerConfig
    let seeded : SmdpPlannerState probeCfg.plannerConfig :=
      { p0 with
        queries := p0.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
        track := tr
        trackValid := hTr }
    PrefixP1 a0 z0 (runSmdpBackups 4 seeded (v2OptionPolicy probeCfg mask0)).1 := by
  intro p0 seeded
  have hQ0 : p0.queries.writeCursor = ⟨0, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩ ∧
      p0.queries.readCursor = ⟨0, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩ ∧
      p0.queries.populatedCount = 0 :=
    QuerySet.initial_fields 16 2 16 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
      (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  have hPush := querySet_push_eq p0.queries probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
    (by rw [hQ0.2.2]; exact probeCfg.plannerConfig.queryCapacityPos)
  have hE0 : seeded.queries.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun idx => (p0.queries.push probeCfg.plannerConfig.queryCapacityPos
      ⟨z0, a0⟩).entries.get idx) (Fin.ext hQ0.2.2)).symm.trans hPush.2.2.2.1
  exact t0_backup_4steps a0 z0 hZ0 mask0 seeded
    ⟨hPush.1.trans (by rw [hQ0.2.2]),
     hPush.2.1.trans (by rw [hQ0.2.2]; rfl),
     (congrArg Fin.val hPush.2.2.1).trans (congrArg Fin.val hQ0.2.1), hE0,
     fun a => by
       change TransInv 0 (1 / 16) 0 0 0 0 ((Vector.replicate 2 (TransitionSlice.initial 16)).get a)
       rw [plan_vec_get_replicate]; exact transInv_initial,
     fun o => by
       change OptRewardInv 0 0 0 0
         ((Vector.replicate 4 (SmdpOptionModel.initial 16 2 defaultPlannerGamma)).get o)
       rw [plan_vec_get_replicate]; exact optRewardInv_initial,
     headZeroWeights_initial, traceZeroWeights_initial,
     by change |numerical32 (LinearHead.initial 16).bias.value| ≤ 0
        rw [linearHead_initial_bias_num, abs_zero],
     linearTrace_zero_bias_num,
     fun a => by
       change HeadZeroWeights ((Vector.replicate 2 (LinearHead.initial 16)).get a)
       rw [plan_vec_get_replicate]; exact headZeroWeights_initial,
     fun a => by
       change TraceZeroWeights ((Vector.replicate 2 (LinearTrace.zero 16)).get a)
       rw [plan_vec_get_replicate]; exact traceZeroWeights_initial,
     fun a => by
       change |numerical32 ((Vector.replicate 2 (LinearHead.initial 16)).get a).bias.value| ≤ 0
       rw [plan_vec_get_replicate, linearHead_initial_bias_num, abs_zero],
     fun a => by
       change numerical32 ((Vector.replicate 2 (LinearTrace.zero 16)).get a).bias.value = 0
       rw [plan_vec_get_replicate]; exact linearTrace_zero_bias_num⟩

private theorem cap_gt_1 : 1 < probeCfg.plannerConfig.queryCapacity :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private structure T1BkInv (a0 a1 : Fin 2) (z0 : LatentVec 16)
    (s u : ℚ) (rc : Nat) (VB dQ : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 2
  wc : st.queries.writeCursor.val = 2
  rcEq : st.queries.readCursor.val = rc
  e0 : st.queries.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩ = ⟨z0, a0⟩
  e1 : st.queries.entries.get ⟨1, cap_gt_1⟩ = ⟨z0, a0⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (st.transitions.get a0)
  tr0B : |numerical32 (st.transitions.get a0).rewardBias.value - s * u| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 0 0 0 (st.transitions.get a1)
  opt : ∀ o : Fin 4,
    OptRewardInv (1 / 25000) (u + 1 / 1000) (1 / 20000) (4 / 5) (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  vTZ : TraceZeroWeights st.stateValueTrace
  vB : |numerical32 st.stateValue.bias.value| ≤ VB
  vTBLo : -(1 / 1000) ≤ numerical32 st.stateValueTrace.bias.value
  vTBHi : numerical32 st.stateValueTrace.bias.value ≤ 1 + 1 / 50000
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)
  qB0 : |numerical32 (st.actionValues.get a0).bias.value - s * u| ≤ dQ
  qB1 : |numerical32 (st.actionValues.get a1).bias.value| ≤ 1 / 3000
  qTB0 : numerical32 (st.actionValueTraces.get a0).bias.value = 1
  qTB1 : numerical32 (st.actionValueTraces.get a1).bias.value = 0

private theorem t1_backup_step (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (mask1 : ActionMask probeCfg.maxActions)
    (s u : ℚ) (hSUAbs : |s * u| = u) (huHi : u ≤ 3 / 10)
    (st : SmdpPlannerState probeCfg.plannerConfig) (rc : Nat) (VB dQ VB' dQ' : ℚ)
    (hVBLe : VB ≤ 1) (hDQLe : dQ ≤ 1)
    (hVB' : VB + (1 / 100) * u + 1 / 10000 ≤ VB')
    (hDQ' : dQ + (1 / 100) * VB + 1 / 15000 ≤ dQ')
    (h : T1BkInv a0 a1 z0 s u rc VB dQ st) :
    T1BkInv a0 a1 z0 s u ((rc + 1) % 2) VB' dQ'
      (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask1)) := by
  let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask1)
  have hPopS : 0 < st.queries.populatedCount := by rw [h.pop]; exact Nat.zero_lt_two
  have hSlotLt : rc % 2 < 16 := by omega
  have hNxt := querySet_next_eq st.queries hPopS ⟨rc % 2, hSlotLt⟩ (by rw [h.pop, h.rcEq])
  have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z0, a0⟩ := by
    refine hNxt.1.trans ?_
    have hC : rc % 2 = 0 ∨ rc % 2 = 1 := by omega
    rcases hC with h0 | h1
    · exact (congrArg (fun idx => st.queries.entries.get idx) (Fin.ext h0)).trans h.e0
    · exact (congrArg (fun idx => st.queries.entries.get idx) (Fin.ext h1)).trans h.e1
  have hActEq : (st.queries.nextPopulatedQuery hPopS).2.1.action = a0 := by rw [hQEq]
  have hLatZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
    rw [hQEq]; exact hZ0
  have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 2 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact q_abs_le_of_sub_add h.qB0 (by rw [hSUAbs])
        (le_trans (add_le_add huHi hDQLe) (by norm_num))
    · exact le_trans h.qB1 (by norm_num)
  have hu5_1 : u + 1 / 10000 ≤ 5 := le_trans (add_le_add huHi le_rfl) (by norm_num)
  have hu5_2 : u + 1 / 1000 ≤ 5 := le_trans (add_le_add huHi le_rfl) (by norm_num)
  have hu5_3 : u + 1 / 500 ≤ 5 := le_trans (add_le_add huHi le_rfl) (by norm_num)
  have h16Opt : (16 : ℚ) * (1 / 25000) + (u + 1 / 1000) ≤ u + 1 / 500 := by
    rw [add_comm (16 * (1 / 25000 : ℚ)), add_assoc]; exact add_le_add le_rfl (by norm_num)
  have hBk := zeroLatent_backup_step st mask1 hPopS hLatZ 0 (1 / 16) 0 (1 / 80) 0
    (u + 1 / 10000) (1 / 25000) (u + 1 / 1000) (1 / 20000) (4 / 5) VB 2 (u + 1 / 500)
    (s * u) (1 / 25000) dQ
    (by rw [hActEq]; exact h.tr0) (h.opt _) h.vZW h.qZW h.vB hQBAll
    (by norm_num) (by norm_num) zero_le_one hu5_1
    (by norm_num) (by norm_num) hu5_2
    (le_trans hVBLe (by norm_num)) (by norm_num)
    (by rw [mul_zero, zero_add]; exact add_le_add le_rfl (by norm_num))
    h16Opt hu5_3 (by rw [hActEq]; exact h.tr0B) (by rw [hActEq]; exact h.qB0)
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
  refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans h.pop),
    (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
      ((congrArg Fin.val hNxt.2.2.1).trans h.wc),
    (congrArg (fun qs => qs.readCursor.val) hQSt).trans
      (hNxt.2.2.2.2.trans (by rw [h.pop, h.rcEq])),
    (congrArg (fun qs => qs.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩) hNxt.2.1).trans
        h.e0),
    (congrArg (fun qs => qs.entries.get ⟨1, cap_gt_1⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨1, cap_gt_1⟩) hNxt.2.1).trans h.e1),
    by rw [hBk.1]; exact h.tr0, by rw [hBk.1]; exact h.tr0B, by rw [hBk.1]; exact h.tr1,
    fun o => by rw [hBk.2.1]; exact h.opt o, hBk.2.2.2.2.2.2.1,
    by rw [hBk.2.2.1]; exact h.vTZ,
    by have h1 : |numerical32 st'.stateValue.bias.value| ≤
        VB + (1 / 100) * (u + 1 / 500) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.1
       rw [mul_add, ← add_assoc VB, add_assoc (VB + (1 / 100) * u)] at h1
       exact le_trans (le_trans h1 (add_le_add le_rfl (by norm_num))) hVB',
    by rw [hBk.2.2.1]; exact h.vTBLo, by rw [hBk.2.2.1]; exact h.vTBHi,
    hBk.2.2.2.2.2.2.2.1, fun a => by rw [hBk.2.2.2.1]; exact h.qTZ a, ?_, ?_,
    by rw [hBk.2.2.2.1]; exact h.qTB0, by rw [hBk.2.2.2.1]; exact h.qTB1⟩
  · have h1 : |numerical32 (st'.actionValues.get _).bias.value - s * u| ≤
        dQ + (1 / 100) * (1 / 25000 + VB) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
    rw [hActEq, add_comm (1 / 25000 : ℚ), mul_add, ← add_assoc dQ,
      add_assoc (dQ + (1 / 100) * VB)] at h1
    exact le_trans (le_trans h1 (add_le_add le_rfl (by norm_num))) hDQ'
  · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a1 (by rw [hActEq]; exact hNe)
    change |numerical32 (st'.actionValues.get a1).bias.value| ≤ _
    rw [hNE]; exact h.qB1

private theorem t1_backup_4steps (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (mask1 : ActionMask probeCfg.maxActions)
    (s R1 : ℚ) (hSUAbs : |s * (R1 / 100)| = R1 / 100)
    (huLo : 1 / 100 ≤ R1 / 100) (huHi : R1 / 100 ≤ 3 / 10)
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (h0 : T1BkInv a0 a1 z0 s (R1 / 100) 0 (R1 / 100 + 1 / 2000) (1 / 3000) st) :
    PrefixP2 a0 a1 z0 s R1 (runSmdpBackups 4 st (v2OptionPolicy probeCfg mask1)).1 := by
  let u := R1 / 100
  have huNN : 0 ≤ u := le_trans (q_div_nn 1 100) huLo
  have hPop : 0 < st.queries.populatedCount := by rw [h0.pop]; exact Nat.zero_lt_two
  have h1 := t1_backup_step a0 a1 hNe z0 hZ0 mask1 s u hSUAbs huHi st 0
    (u + 1 / 2000) (1 / 3000)
    ((101 / 100) * u + 6 / 10000) ((100 / 10000) * u + 406 / 1000000)
    (le_trans (add_le_add huHi le_rfl) (by norm_num)) (by norm_num)
    (by
      have h0' := q_t1_vstep (a := 1) (b := 1 / 2000) (a' := 101 / 100) (b' := 6 / 10000)
        huNN (by norm_num) (by norm_num)
      rwa [one_mul] at h0')
    (by
      have h0' := q_t1_qstep (c := 0) (d := 1 / 3000) (a := 1) (b := 1 / 2000)
        (c' := 100 / 10000) (d' := 406 / 1000000) huNN (by norm_num) (by norm_num)
      rwa [zero_mul, zero_add, one_mul] at h0')
    h0
  have h2 := t1_backup_step a0 a1 hNe z0 hZ0 mask1 s u hSUAbs huHi _ 1
    ((101 / 100) * u + 6 / 10000) ((100 / 10000) * u + 406 / 1000000)
    ((102 / 100) * u + 7 / 10000) ((201 / 10000) * u + 480 / 1000000)
    (q_aff_le_one huHi (by norm_num) (by norm_num))
    (q_aff_le_one huHi (by norm_num) (by norm_num))
    (q_t1_vstep huNN (by norm_num) (by norm_num))
    (q_t1_qstep huNN (by norm_num) (by norm_num)) h1
  have h3 := t1_backup_step a0 a1 hNe z0 hZ0 mask1 s u hSUAbs huHi _ 0
    ((102 / 100) * u + 7 / 10000) ((201 / 10000) * u + 480 / 1000000)
    ((103 / 100) * u + 8 / 10000) ((303 / 10000) * u + 555 / 1000000)
    (q_aff_le_one huHi (by norm_num) (by norm_num))
    (q_aff_le_one huHi (by norm_num) (by norm_num))
    (q_t1_vstep huNN (by norm_num) (by norm_num))
    (q_t1_qstep huNN (by norm_num) (by norm_num)) h2
  have h4 := t1_backup_step a0 a1 hNe z0 hZ0 mask1 s u hSUAbs huHi _ 1
    ((103 / 100) * u + 8 / 10000) ((303 / 10000) * u + 555 / 1000000)
    ((104 / 100) * u + 9 / 10000) ((406 / 10000) * u + 631 / 1000000)
    (q_aff_le_one huHi (by norm_num) (by norm_num))
    (q_aff_le_one huHi (by norm_num) (by norm_num))
    (q_t1_vstep huNN (by norm_num) (by norm_num))
    (q_t1_qstep huNN (by norm_num) (by norm_num)) h3
  rw [runSmdpBackups_4_eq st (v2OptionPolicy probeCfg mask1) hPop]
  exact ⟨h4.pop, h4.wc, h4.rcEq, h4.e0, h4.e1, h4.tr0, h4.tr0B, h4.tr1, h4.opt,
    h4.vZW, h4.vTZ,
    le_trans h4.vB (add_le_add le_rfl (by norm_num)),
    h4.vTBLo, h4.vTBHi, h4.qZW, h4.qTZ,
    le_trans h4.qB0 (q_lin_le huLo (by norm_num) (by norm_num)),
    h4.qB1, h4.qTB0, h4.qTB1⟩

private theorem pushed_queries_p1 (qs qs0 : QuerySet 16 2 16) (z0 : LatentVec 16) (a0 : Fin 2)
    (hEq : qs = qs0) (hPop : qs0.populatedCount = 1) (hRc : qs0.readCursor.val = 0)
    (hE0 : qs0.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩ = ⟨z0, a0⟩) :
    let qs' := qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
    qs'.populatedCount = 2 ∧ qs'.writeCursor.val = 2 ∧ qs'.readCursor.val = 0 ∧
    qs'.entries.get ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩ = ⟨z0, a0⟩ ∧
    qs'.entries.get ⟨1, cap_gt_1⟩ = ⟨z0, a0⟩ := by
  subst hEq
  have hPush := querySet_push_eq qs probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
    (by rw [hPop]; exact cap_gt_1)
  exact ⟨hPush.1.trans (by rw [hPop]), hPush.2.1.trans (by rw [hPop]),
    (congrArg Fin.val hPush.2.2.1).trans hRc,
    (hPush.2.2.2.2 ⟨0, probeCfg.plannerConfig.queryCapacityPos⟩
      (by rw [hPop]; exact Nat.zero_lt_one)).trans hE0,
    (congrArg (fun idx => (qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩).entries.get
      idx) (Fin.ext hPop)).symm.trans hPush.2.2.2.1⟩

private theorem planner_t1_opt_bounds (p1 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 : Fin 2) (z0 z1 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (hOpt : ∀ o : Fin 4, OptRewardInv 0 0 0 0 (p1.smdpOptions.get o))
    (mask1 : ActionMask probeCfg.maxActions) (r1 : ModelReward) (R1 : ℚ)
    (hR1Abs : |numerical32 r1.value| = R1) (hR1Hi : R1 ≤ 30)
    (beh0 : UnitProb) (optTgt0 : Vector UnitProb 4)
    (opts' : Vector (SmdpOptionModel 16 2) 4)
    (hUpd : ∀ o : Fin 4, opts'.get o = ((p1.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt0.get o) beh0
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask1 z1).get o)
      z0 z1 a0 r1).val) :
    ∀ o : Fin 4, OptRewardInv (1 / 25000) (R1 / 100 + 1 / 1000) (1 / 20000) (4 / 5)
      (opts'.get o) := by
  have hR1_40 : R1 + 1 / 1000 ≤ 40 := le_trans (add_le_add hR1Hi le_rfl) (by norm_num)
  have hOWM : (0 : ℚ) + (1 / 100) * (R1 + 1 / 1000) * (0 + 0 + 1 / 50000) + 1 / 35000 ≤
      1 / 25000 :=
    le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hR1Hi le_rfl) (q_div_nn 1 100))
      (by norm_num))) le_rfl) (by norm_num)
  have hOBM : (0 : ℚ) + (1 / 100) * (R1 + 1 / 1000) * (0 + 1 + 1 / 50000) + 1 / 35000 ≤
      R1 / 100 + 1 / 1000 := by
    rw [show (0 : ℚ) + (1 / 100) * (R1 + 1 / 1000) * (0 + 1 + 1 / 50000) + 1 / 35000 =
        R1 / 100 + (R1 * (1 / 5000000) + (1 / 100000) * (1 + 1 / 50000) + 1 / 35000) by ring]
    exact add_le_add le_rfl (le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hR1Hi (by norm_num)) le_rfl) le_rfl) (by norm_num))
  have hOTWM : (3 / 4 : ℚ) * (0 + 0 + 1 / 50000) + 1 / 50000 ≤ 1 / 20000 := by norm_num
  have hOTBM : (3 / 4 : ℚ) * (0 + 1 + 1 / 50000) + 1 / 50000 ≤ 4 / 5 := by norm_num
  intro o
  rw [hUpd o, v2OptionTermProbs_get o, v2OptionNextPolicies_get mask1 z1 o]
  have hU := smdpOptionModel_update_reward_inv (p1.smdpOptions.get o)
    (p1.optionsGammaAligned o) mask1 o (optTgt0.get o) beh0 z0 z1 a0 r1 R1 0 0 0 0 0
    (R1 + 1 / 1000) (hOpt o) (by rw [hR1Abs]) (fun i => by rw [hZ0 i, abs_zero])
    zero_le_one le_rfl zero_le_two (Nat.cast_nonneg 5) (Nat.cast_nonneg 3) (Nat.cast_nonneg 3)
    (by rw [mul_zero, add_zero, mul_zero, add_zero]) hR1_40
  exact optRewardInv_mono hU hOWM hOBM hOTWM hOTBM

theorem planner_t1_step
    (p1 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hP1 : PrefixP1 a0 z0 p1)
    (mask1 : ActionMask probeCfg.maxActions)
    (r1 : ModelReward) (s R1 : ℚ) (hS : s = 1 ∨ s = -1) (hR1Lo : 1 ≤ R1) (hR1Hi : R1 ≤ 30)
    (hR1Eq : numerical32 r1.value = s * R1)
    (beh0 tgt0 : UnitProb) (optTgt0 : Vector UnitProb 4) (ext0 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp1 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z0, a0, r1, z1, beh0, tgt0, optTgt0, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask1 z1, Vector.replicate 4 tgt0, ext0, trEv⟩
    PrefixP2 a0 a1 z0 s R1
      (smdpLearnAndPlanCosted p1 (v2OptionPolicy probeCfg mask1) inp1).val.1 := by
  intro inp1
  have hSAbs : |s| = 1 := by
    rcases hS with rfl | rfl
    · exact abs_one
    · rw [abs_neg, abs_one]
  have hR1Abs : |numerical32 r1.value| = R1 := by
    rw [hR1Eq, abs_mul, hSAbs, one_mul, abs_of_nonneg (le_trans zero_le_one hR1Lo)]
  have huLo : 1 / 100 ≤ R1 / 100 := div_le_div_of_nonneg_right hR1Lo (by norm_num)
  have huHi : R1 / 100 ≤ 3 / 10 :=
    le_trans (div_le_div_of_nonneg_right hR1Hi (by norm_num)) (by norm_num)
  have hSUAbs : |s * (R1 / 100)| = R1 / 100 := by
    rw [abs_mul, hSAbs, one_mul, abs_of_nonneg (le_trans (q_div_nn 1 100) huLo)]
  have hML := smdpModelLearn_fields p1 inp1
  let learned := (smdpModelLearnCosted p1 inp1).val
  have hTr0U := transitionSlice_update_bounds (p1.transitions.get a0) z0 z1 r1 0 (1 / 16) 0 0 0 0
    (hP1.tr a0) q_zero_small zero_le_one le_rfl (q_div_nn 1 20) zero_le_one zero_le_two
    (Nat.cast_nonneg 10)
    (by rw [hR1Abs, mul_zero, add_zero, add_zero]; exact le_trans hR1Hi (by norm_num))
    true (fun _ => hZ0)
  dsimp only at hTr0U
  have hPred0 : |numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value| ≤
      1 / 50000 := by
    have hTP := transitionSlice_predict_bounds (p1.transitions.get a0) z0 0 (1 / 16) 0 0 0 0
      (hP1.tr a0) q_zero_small (by norm_num) (Nat.cast_nonneg 3) (Nat.cast_nonneg 15)
    exact q_abs_le_of_sub_add (q_sub_zero_add hTP.2 (list_sum16_zero_right _ z0 hZ0))
      (hP1.tr a0).rewB (by rw [zero_add])
  have hLTr0Eq : learned.transitions.get a0 =
      ((p1.transitions.get a0).updateCosted defaultPlannerStepSize z0 z1 r1).val := hML.1
  have hLTr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (R1 / 100 + 1 / 10000)
      (learned.transitions.get a0) := by
    rw [hLTr0Eq]
    have hRB' : (0 : ℚ) + (1 / 100) * (|numerical32 r1.value| + 16 * 0 + 0 + 1 / 10000) +
        1 / 30000 ≤ R1 / 100 + 1 / 10000 := by
      rw [hR1Abs, mul_zero, add_zero, add_zero, zero_add, mul_add, one_div_mul_eq_div, add_assoc]
      exact add_le_add le_rfl (by norm_num)
    exact transInv_mono hTr0U.1 le_rfl le_rfl le_rfl (by rw [zero_add]) le_rfl hRB'
  have hLTr0B : |numerical32 (learned.transitions.get a0).rewardBias.value - s * (R1 / 100)| ≤
      1 / 25000 := by
    rw [hLTr0Eq]
    have hRB0 : numerical32 (p1.transitions.get a0).rewardBias.value = 0 :=
      abs_eq_zero.mp (le_antisymm (hP1.tr a0).rewB (abs_nonneg _))
    have hA := hTr0U.2.2.1
    rw [hRB0, zero_add, hR1Eq] at hA
    exact q_sub_scaled_err hA hPred0
  have hLTr1 : TransInv 0 (1 / 16) 0 0 0 0 (learned.transitions.get a1) := by
    rw [hML.2.1 a1 hNe]; exact hP1.tr a1
  have hLOpt := planner_t1_opt_bounds p1 a0 z0 z1 hZ0 hP1.opt mask1 r1 R1 hR1Abs hR1Hi beh0
    optTgt0 learned.smdpOptions hML.2.2.1
  let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt0 beh0
  let realRho := realTransitionWeight .retrace tgt0 beh0
  have hTcB := retraceWeight_default_bounds tgt0 beh0
  have hVNext : numerical32 (p1.stateValue.eval z1).value =
      numerical32 p1.stateValue.bias.value := linearHead_eval16_zeroWeights p1.stateValue z1 hP1.vZW
  let realTgt := bellmanTarget defaultPlannerGamma r1 (p1.stateValue.eval z1)
  have hRTApprox := bellmanTarget_approx r1 (p1.stateValue.eval z1)
    (by rw [hR1Abs]; exact le_trans hR1Hi (by norm_num))
    (by rw [hVNext]; exact le_trans hP1.vB (by norm_num))
  have hRTDiff : |numerical32 realTgt.value - s * R1| ≤ 1 / 3000 := by
    have hA := hRTApprox
    rw [hVNext] at hA
    exact q_bellman_diff hA hR1Eq hP1.vB
  have hRTAbs : |numerical32 realTgt.value| ≤ R1 + 1 / 3000 := by
    have hR1Le : |s * R1| ≤ R1 := by rw [← hR1Eq]; exact le_of_eq hR1Abs
    exact plan_q_abs_le_of_sub hRTDiff hR1Le
  let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p1.actionValues p1.actionValueTraces z0 a0 realTgt).val
  let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p1.stateValue p1.stateValueTrace z0 realTgt).val
  have hTot38 : R1 + 1 / 3000 + 16 * 0 + 1 / 4000 ≤ 38 :=
    le_trans (add_le_add (add_le_add (add_le_add hR1Hi le_rfl) le_rfl) le_rfl) (by norm_num)
  have hQU := updateRealActionValues_bounds realTc p1.actionValues p1.actionValueTraces z0 a0
    realTgt 0 (1 / 4000) 0 0 (R1 + 1 / 3000)
    (fun a => headZeroWeights_abs_zero (hP1.qZW a)) hP1.qB
    (fun a => traceZeroWeights_abs_zero (hP1.qTZ a))
    (fun a => by
      change |numerical32 (p1.actionValueTraces.get a).bias.value| ≤ 0
      rw [hP1.qTB a, abs_zero])
    hRTAbs zero_le_two (by norm_num) (Nat.cast_nonneg 3) (Nat.cast_nonneg 3) hTot38
  have hVU := updateRealStateValue_bounds realTc realRho p1.stateValue p1.stateValueTrace z0
    realTgt 0 (1 / 4000) 0 0 (R1 + 1 / 3000) hTcB.2
    (headZeroWeights_abs_zero hP1.vZW) hP1.vB
    (traceZeroWeights_abs_zero hP1.vTZ)
    (by rw [hP1.vTB]; exact neg_nonpos.mpr (q_div_nn 1 1000))
    (by rw [hP1.vTB]) le_rfl hRTAbs zero_le_two (by norm_num)
    (Nat.cast_nonneg 3) (Nat.cast_nonneg 4) hTot38
  have hQTB0 : numerical32 (qRes.2.get a0).bias.value = 1 := hQU.2.2.1 a0 (hP1.qTB a0) rfl
  have hQTB1 : numerical32 (qRes.2.get a1).bias.value = 0 := hQU.2.1 a1 (hP1.qTB a1) hNe
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hP1.qTZ a i) (Or.inr (hZ0 i))
  have hQZW : ∀ a : Fin 2, HeadZeroWeights (qRes.1.get a) := fun a i =>
    (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hP1.qZW a i)
  have hQB0 : |numerical32 (qRes.1.get a0).bias.value - s * (R1 / 100)| ≤ 1 / 3000 := by
    have hP0 : numerical32 ((p1.actionValues.get a0).eval z0).value =
        numerical32 (p1.actionValues.get a0).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hP1.qZW a0)
    have hA : |numerical32 (qRes.1.get a0).bias.value -
        (numerical32 (p1.actionValues.get a0).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p1.actionValues.get a0).eval z0).value) *
          numerical32 (qRes.2.get a0).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a0
    rw [hQTB0, mul_one, hP0] at hA
    exact q_qb0_real_diff hA (hP1.qB a0) hRTDiff
  have hQB1 : |numerical32 (qRes.1.get a1).bias.value| ≤ 1 / 3000 := by
    have hA : |numerical32 (qRes.1.get a1).bias.value -
        (numerical32 (p1.actionValues.get a1).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p1.actionValues.get a0).eval z0).value) *
          numerical32 (qRes.2.get a1).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a1
    rw [hQTB1, mul_zero, add_zero] at hA
    exact q_abs_le_of_sub_add hA (hP1.qB a1) (by norm_num)
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hP1.vTZ i) (hZ0 i)
  have hVZW : HeadZeroWeights vRes.1 := fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hP1.vZW i)
  have hVTBLo : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
  have hVTBHi : numerical32 vRes.2.bias.value ≤ 1 + 1 / 50000 := by
    have h1 := hVU.1.2; rw [mul_zero, zero_add] at h1; exact h1
  have hVB : |numerical32 vRes.1.bias.value| ≤ R1 / 100 + 1 / 2000 :=
    q_vb_real_abs hVU.2.2.2.1 (hVU.2.2.2.2.2.2.2 hP1.vZW) hP1.vB hRTAbs
      (abs_le.mpr ⟨le_trans (by norm_num) hVTBLo, hVTBHi⟩) hR1Lo hR1Hi
  have hPQ := pushed_queries_p1 learned.queries p1.queries z0 a0 hML.2.2.2.1 hP1.pop hP1.rc hP1.e0
  have hLap : (smdpLearnAndPlanCosted p1 (v2OptionPolicy probeCfg mask1) inp1).val.1 =
      (runSmdpBackups 4 { learned with
        queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 } (v2OptionPolicy probeCfg mask1)).1 := by
    have hF := smdpLearnAndPlan_fields p1 (v2OptionPolicy probeCfg mask1) inp1
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  rw [hLap]
  exact t1_backup_4steps a0 a1 hNe z0 hZ0 mask1 s R1 hSUAbs huLo huHi _
    ⟨hPQ.1, hPQ.2.1, hPQ.2.2.1, hPQ.2.2.2.1, hPQ.2.2.2.2,
     hLTr0, hLTr0B, hLTr1, hLOpt, hVZW, hVTZ, hVB, hVTBLo, hVTBHi,
     hQZW, hQTZ, hQB0, hQB1, hQTB0, hQTB1⟩

end AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
