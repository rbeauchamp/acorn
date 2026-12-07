module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2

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

private theorem q_abs_le_of_sub_add {x y e B B' : ℚ}
    (hE : |x - y| ≤ e) (hB : |y| ≤ B) (hLe : B + e ≤ B') : |x| ≤ B' :=
  le_trans (plan_q_abs_le_of_sub hE hB) hLe

private theorem q_sub_zero_add {a s b e : ℚ} (h : |a - (s + b)| ≤ e) (hs : s = 0) :
    |a - b| ≤ e := by
  rwa [hs, zero_add] at h

private theorem q_lin_u_hi {u a b m : ℚ} (hu : u ≤ 3 / 10)
    (ha : 0 ≤ a) (hm : a * (3 / 10) + b ≤ m) :
    a * u + b ≤ m :=
  le_trans (add_le_add (mul_le_mul_of_nonneg_left hu ha) le_rfl) hm

private theorem q_lin_le_of_coeff {u a b c d : ℚ} (hu : 0 ≤ u) (hac : a ≤ c) (hbd : b ≤ d) :
    a * u + b ≤ c * u + d :=
  add_le_add (mul_le_mul_of_nonneg_right hac hu) hbd

private theorem q_lin_add_lin {u a b c d : ℚ} :
    (a * u + b) + (c * u + d) = (a + c) * u + (b + d) := by
  rw [add_mul, add_assoc, ← add_assoc b (c * u) d, add_comm b (c * u),
    add_assoc (c * u) b d, ← add_assoc]

private theorem q_lin_mul_add {u k a b e : ℚ} :
    k * (a * u + b) + e = (k * a) * u + (k * b + e) := by
  rw [mul_add, ← mul_assoc, add_assoc]

private theorem q_lin_add_mul_add {u a b k c d e : ℚ} :
    (a * u + b) + k * (c * u + d) + e = (a + k * c) * u + (b + k * d + e) := by
  rw [add_assoc (a * u + b), q_lin_mul_add, q_lin_add_lin, add_assoc b]

private theorem q_mul_lin_mul {u k a b c : ℚ} :
    k * ((a * u + b) * c) = (k * (a * c)) * u + k * (b * c) := by
  rw [add_mul, mul_add, mul_right_comm a u c, ← mul_assoc]

private theorem q_t2_qtb0 {q tc prev delta : ℚ}
    (hA : |q - ((127 / 128) * tc * prev + delta)| ≤ 1 / 50000)
    (hPrev : prev = 1) (hDelta : delta = 0) (hL : |tc - 4 / 5| ≤ 1 / 1000000) :
    |q - (127 / 128) * (4 / 5)| ≤ 1 / 5000 := by
  rw [hPrev, mul_one, hDelta, add_zero] at hA
  have hId : q - (127 / 128) * (4 / 5) =
      (q - (127 / 128) * tc) + (127 / 128) * (tc - 4 / 5) := by
    rw [mul_sub, sub_add_sub_cancel]
  rw [hId]
  have hTri := abs_add_le (q - (127 / 128) * tc) ((127 / 128) * (tc - 4 / 5))
  rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 127 / 128)] at hTri
  exact le_trans hTri (le_trans
    (add_le_add hA (mul_le_mul_of_nonneg_left hL (by decide +kernel))) (by decide +kernel))

private theorem q_t2_qb0 {q' q su dt tr u : ℚ}
    (hA : |q' - (q + (1 / 100) * dt * tr)| ≤ 1 / 30000)
    (hQ : |q - su| ≤ (5 / 100) * u + 1 / 1000)
    (hD : |dt| ≤ (104 / 100) * u + 3 / 1000)
    (hT : |tr| ≤ 8 / 10) (huLo : 1 / 100 ≤ u) :
    |q' - su| ≤ (6 / 100) * u + 11 / 10000 := by
  have huNN : (0 : ℚ) ≤ u := le_trans (by decide +kernel) huLo
  have hProd : |(1 / 100) * dt * tr| ≤ (9 / 1000) * u + 3 / 100000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100), mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul hD hT (abs_nonneg _)
        (add_nonneg (mul_nonneg (by decide +kernel) huNN) (by decide +kernel)))
      (by decide +kernel : (0 : ℚ) ≤ 1 / 100)
    rw [q_mul_lin_mul] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel))
  have hId : q' - su =
      (q' - (q + (1 / 100) * dt * tr)) + ((q - su) + (1 / 100) * dt * tr) := by
    rw [add_comm (q - su), ← add_sub_assoc, add_comm ((1 / 100) * dt * tr) q,
      sub_add_sub_cancel]
  rw [hId]
  have hSum := le_trans (abs_add_le _ _) (add_le_add hA (le_trans (abs_add_le _ _)
    (add_le_add hQ hProd)))
  rw [q_lin_add_lin, add_comm (1 / 30000 : ℚ), add_assoc] at hSum
  exact le_trans hSum (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel))

private theorem q_t2_qb1 {q' q dt tr u : ℚ}
    (hA : |q' - (q + (1 / 100) * dt * tr)| ≤ 1 / 30000) (hTr : tr = 1)
    (hQ : |q| ≤ 1 / 3000) (hD : |dt| ≤ (104 / 100) * u + 3 / 1000) (huLo : 1 / 100 ≤ u) :
    |q'| ≤ (11 / 1000) * u + 45 / 100000 := by
  have huNN : (0 : ℚ) ≤ u := le_trans (by decide +kernel) huLo
  rw [hTr, mul_one] at hA
  have hTri := abs_add_le q ((1 / 100) * dt)
  rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100)] at hTri
  have hEx : |q + (1 / 100) * dt| ≤ (11 / 1000) * u + 37 / 100000 := by
    have h1 := le_trans hTri (add_le_add hQ (mul_le_mul_of_nonneg_left hD (by decide +kernel)))
    rw [add_comm (1 / 3000 : ℚ), q_lin_mul_add] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel))
  exact q_abs_le_of_sub_add hA hEx (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))

private theorem q_t2_vb {v' v rt tr u : ℚ}
    (hA : |v' - (v + (1 / 100) * (rt - v) * tr)| ≤ 1 / 30000)
    (hRT : |rt - (127 / 128) * v| ≤ 1 / 50000)
    (hV : |v| ≤ (104 / 100) * u + 1 / 500)
    (hTr : |tr| ≤ 2) (huLo : 1 / 100 ≤ u) :
    |v'| ≤ (105 / 100) * u + 22 / 10000 := by
  have huNN : (0 : ℚ) ≤ u := le_trans (by decide +kernel) huLo
  have hVDiff : |rt - v| ≤ (1 / 100) * u + 1 / 10000 := by
    have hId : rt - v = (rt - (127 / 128) * v) - (1 / 128) * v := by
      rw [sub_sub, ← add_mul, (by decide +kernel : (127 / 128 : ℚ) + 1 / 128 = 1), one_mul]
    rw [hId]
    have hTri := abs_sub (rt - (127 / 128) * v) ((1 / 128) * v)
    rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 128)] at hTri
    have h1 := le_trans hTri (add_le_add hRT (mul_le_mul_of_nonneg_left hV (by decide +kernel)))
    rw [add_comm (1 / 50000 : ℚ), q_lin_mul_add] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel))
  have hProd : |(1 / 100) * (rt - v) * tr| ≤ (1 / 1000) * u + 1 / 100000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100), mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul hVDiff hTr (abs_nonneg _)
        (add_nonneg (mul_nonneg (by decide +kernel) huNN) (by decide +kernel)))
      (by decide +kernel : (0 : ℚ) ≤ 1 / 100)
    rw [q_mul_lin_mul] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel))
  have hEx : |v + (1 / 100) * (rt - v) * tr| ≤ (105 / 100) * u + 21 / 10000 := by
    have h1 := le_trans (abs_add_le _ _) (add_le_add hV hProd)
    rw [q_lin_add_lin] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel))
  exact q_abs_le_of_sub_add hA hEx (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))

private structure T2BkInv (a0 a1 : Fin 2) (z0 z1 : LatentVec 16)
    (s u : ℚ) (rc : Nat) (vA vB q0A q0B q1A q1B : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 3
  wc : st.queries.writeCursor.val = 3
  rcEq : st.queries.readCursor.val = rc
  e0 : st.queries.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩
  e1 : st.queries.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ = ⟨z0, a0⟩
  e2 : st.queries.entries.get ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ =
    ⟨z1, a1⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (st.transitions.get a0)
  tr0B : |numerical32 (st.transitions.get a0).rewardBias.value - s * u| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000) (st.transitions.get a1)
  tr1B : |numerical32 (st.transitions.get a1).rewardBias.value| ≤ 1 / 20000
  opt : ∀ o : Fin 4, OptRewardInv (1 / 10000) ((104 / 100) * u + 2 / 1000)
    (1 / 12000) (7 / 5) (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  vTZ : TraceZeroWeights st.stateValueTrace
  vB : |numerical32 st.stateValue.bias.value| ≤ vA * u + vB
  vTBLo : -(1 / 1000) ≤ numerical32 st.stateValueTrace.bias.value
  vTBHi : numerical32 st.stateValueTrace.bias.value ≤ 9 / 5 + 1 / 1000
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)
  qB0 : |numerical32 (st.actionValues.get a0).bias.value - s * u| ≤ q0A * u + q0B
  qB1 : |numerical32 (st.actionValues.get a1).bias.value| ≤ q1A * u + q1B
  qTB0 : |numerical32 (st.actionValueTraces.get a0).bias.value - (127 / 128) * (4 / 5)| ≤
    1 / 5000
  qTB1 : numerical32 (st.actionValueTraces.get a1).bias.value = 1

private theorem t2_backup_step_a1
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 : LatentVec 16) (hZ1 : ZeroLatentVec z1)
    (mask2 : ActionMask probeCfg.maxActions)
    (s u : ℚ) (hSUAbs : |s * u| = u) (huLo : 1 / 100 ≤ u) (huHi : u ≤ 3 / 10)
    (vA vB q0A q0B q1A q1B vA' vB' q1A' q1B' : ℚ)
    (hChk :
      0 ≤ vA ∧ vA * (3 / 10) + vB ≤ 1 ∧
      0 ≤ q0A ∧ q0A * (3 / 10) + q0B ≤ 1 ∧
      0 ≤ q1A ∧ q1A * (3 / 10) + q1B ≤ 1 ∧
      vA + 104 / 10000 ≤ vA' ∧ vB + 9 / 100000 ≤ vB' ∧
      q1A + (1 / 100) * vA ≤ q1A' ∧ q1B + (1 / 100) * vB + 101 / 2000000 ≤ q1B')
    (hInv : T2BkInv a0 a1 z0 z1 s u 2 vA vB q0A q0B q1A q1B st) :
    T2BkInv a0 a1 z0 z1 s u 0 vA' vB' q0A q0B q1A' q1B'
      (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask2)) := by
  let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask2)
  have huNN : (0 : ℚ) ≤ u := le_trans (by decide +kernel) huLo
  have hVBLe : vA * u + vB ≤ 1 := q_lin_u_hi huHi hChk.1 hChk.2.1
  have hDQ0Le : q0A * u + q0B ≤ 1 := q_lin_u_hi huHi hChk.2.2.1 hChk.2.2.2.1
  have hDQ1Le : q1A * u + q1B ≤ 1 := q_lin_u_hi huHi hChk.2.2.2.2.1 hChk.2.2.2.2.2.1
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.pop]; exact Nat.zero_lt_succ 2
  have hNxt := querySet_next_eq st.queries hPopS
    ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ (by rw [hInv.pop, hInv.rcEq])
  have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z1, a1⟩ := hNxt.1.trans hInv.e2
  have hActEq : (st.queries.nextPopulatedQuery hPopS).2.1.action = a1 := by rw [hQEq]
  have hLatZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
    rw [hQEq]; exact hZ1
  have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 2 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact q_abs_le_of_sub_add hInv.qB0 (by rw [hSUAbs])
        (le_trans (add_le_add huHi hDQ0Le) (by decide +kernel))
    · exact le_trans hInv.qB1 (le_trans hDQ1Le (by decide +kernel))
  have hBk := zeroLatent_backup_step st mask2 hPopS hLatZ 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000)
    (1 / 10000) ((104 / 100) * u + 2 / 1000) (1 / 12000) (7 / 5) (vA * u + vB) 2
    ((104 / 100) * u + 4 / 1000) 0 (1 / 20000) (q1A * u + q1B)
    (by rw [hActEq]; exact hInv.tr1) (hInv.opt _) hInv.vZW hInv.qZW hInv.vB hQBAll
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
    (le_trans hVBLe (by decide +kernel)) (by decide +kernel)
    (le_trans (by decide +kernel)
      (add_le_add (mul_le_mul_of_nonneg_left huLo (by decide +kernel)) le_rfl))
    (by rw [add_comm (16 * (1 / 10000 : ℚ)), add_assoc]
        exact add_le_add le_rfl (by decide +kernel))
    (q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
    (by rw [hActEq, sub_zero]; exact hInv.tr1B) (by rw [hActEq, sub_zero]; exact hInv.qB1)
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
  refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.pop),
    (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
      ((congrArg Fin.val hNxt.2.2.1).trans hInv.wc),
    (congrArg (fun qs => qs.readCursor.val) hQSt).trans
      (hNxt.2.2.2.2.trans (by rw [hInv.pop, hInv.rcEq])),
    (congrArg (fun qs => qs.entries.get ⟨0, Nat.zero_lt_succ 15⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨0, Nat.zero_lt_succ 15⟩) hNxt.2.1).trans hInv.e0),
    (congrArg (fun qs => qs.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩)
        hNxt.2.1).trans hInv.e1),
    (congrArg (fun qs => qs.entries.get
        ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩) hQSt).trans
      ((congrArg (fun v => v.get
        ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩) hNxt.2.1).trans hInv.e2),
    by rw [hBk.1]; exact hInv.tr0, by rw [hBk.1]; exact hInv.tr0B,
    by rw [hBk.1]; exact hInv.tr1, by rw [hBk.1]; exact hInv.tr1B,
    fun o => by rw [hBk.2.1]; exact hInv.opt o, hBk.2.2.2.2.2.2.1,
    by rw [hBk.2.2.1]; exact hInv.vTZ, ?_,
    by rw [hBk.2.2.1]; exact hInv.vTBLo, by rw [hBk.2.2.1]; exact hInv.vTBHi,
    hBk.2.2.2.2.2.2.2.1, fun a => by rw [hBk.2.2.2.1]; exact hInv.qTZ a, ?_, ?_,
    by rw [hBk.2.2.2.1]; exact hInv.qTB0, by rw [hBk.2.2.2.1]; exact hInv.qTB1⟩
  · have h1 : |numerical32 st'.stateValue.bias.value| ≤
        (vA * u + vB) + (1 / 100) * ((104 / 100) * u + 4 / 1000) + 1 / 20000 :=
      hBk.2.2.2.2.2.2.2.2.1
    rw [q_lin_add_mul_add] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN
      (le_trans (add_le_add le_rfl (by decide +kernel)) hChk.2.2.2.2.2.2.1)
      (le_trans (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))
        hChk.2.2.2.2.2.2.2.1))
  · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a0 (by rw [hActEq]; exact fun h => hNe h.symm)
    change |numerical32 (st'.actionValues.get a0).bias.value - s * u| ≤ _
    rw [hNE]; exact hInv.qB0
  · have h1 : |numerical32 (st'.actionValues.get _).bias.value - 0| ≤
        (q1A * u + q1B) + (1 / 100) * (1 / 20000 + (vA * u + vB)) + 1 / 20000 :=
      hBk.2.2.2.2.2.2.2.2.2.2
    rw [hActEq, sub_zero, add_comm (1 / 20000 : ℚ), add_assoc (vA * u), q_lin_add_mul_add] at h1
    refine le_trans h1 (q_lin_le_of_coeff huNN hChk.2.2.2.2.2.2.2.2.1 ?_)
    rw [mul_add, ← add_assoc, add_assoc (q1B + (1 / 100) * vB)]
    exact le_trans (add_le_add le_rfl (by decide +kernel)) hChk.2.2.2.2.2.2.2.2.2

private theorem t2_backup_step_a0
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (mask2 : ActionMask probeCfg.maxActions)
    (s u : ℚ) (hSUAbs : |s * u| = u) (huLo : 1 / 100 ≤ u) (huHi : u ≤ 3 / 10)
    (rc : Nat) (hRc : rc = 0 ∨ rc = 1)
    (vA vB q0A q0B q1A q1B vA' vB' q0A' q0B' : ℚ)
    (hChk :
      0 ≤ vA ∧ vA * (3 / 10) + vB ≤ 1 ∧
      0 ≤ q0A ∧ q0A * (3 / 10) + q0B ≤ 1 ∧
      0 ≤ q1A ∧ q1A * (3 / 10) + q1B ≤ 1 ∧
      vA + 104 / 10000 ≤ vA' ∧ vB + 9 / 100000 ≤ vB' ∧
      q0A + (1 / 100) * vA ≤ q0A' ∧ q0B + (1 / 100) * vB + 126 / 2500000 ≤ q0B')
    (hInv : T2BkInv a0 a1 z0 z1 s u rc vA vB q0A q0B q1A q1B st) :
    T2BkInv a0 a1 z0 z1 s u (rc + 1) vA' vB' q0A' q0B' q1A q1B
      (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask2)) := by
  let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask2)
  have huNN : (0 : ℚ) ≤ u := le_trans (by decide +kernel) huLo
  have hVBLe : vA * u + vB ≤ 1 := q_lin_u_hi huHi hChk.1 hChk.2.1
  have hDQ0Le : q0A * u + q0B ≤ 1 := q_lin_u_hi huHi hChk.2.2.1 hChk.2.2.2.1
  have hDQ1Le : q1A * u + q1B ≤ 1 := q_lin_u_hi huHi hChk.2.2.2.2.1 hChk.2.2.2.2.2.1
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.pop]; exact Nat.zero_lt_succ 2
  have hSlotLt : rc < 16 :=
    hRc.elim (fun h => h ▸ Nat.zero_lt_succ 15)
      (fun h => h ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 14))
  have hMod : rc % 3 = rc := by rcases hRc with rfl | rfl <;> rfl
  have hMod1 : (rc + 1) % 3 = rc + 1 := by rcases hRc with rfl | rfl <;> rfl
  have hNxt := querySet_next_eq st.queries hPopS ⟨rc, hSlotLt⟩
    (by rw [hInv.pop, hInv.rcEq, hMod])
  have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z0, a0⟩ := by
    refine hNxt.1.trans ?_
    rcases hRc with rfl | rfl
    · exact hInv.e0
    · exact hInv.e1
  have hActEq : (st.queries.nextPopulatedQuery hPopS).2.1.action = a0 := by rw [hQEq]
  have hLatZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
    rw [hQEq]; exact hZ0
  have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 2 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact q_abs_le_of_sub_add hInv.qB0 (by rw [hSUAbs])
        (le_trans (add_le_add huHi hDQ0Le) (by decide +kernel))
    · exact le_trans hInv.qB1 (le_trans hDQ1Le (by decide +kernel))
  have hBk := zeroLatent_backup_step st mask2 hPopS hLatZ 0 (1 / 16) 0 (1 / 80) 0
    (u + 1 / 10000) (1 / 10000) ((104 / 100) * u + 2 / 1000) (1 / 12000) (7 / 5) (vA * u + vB) 2
    ((104 / 100) * u + 4 / 1000) (s * u) (1 / 25000) (q0A * u + q0B)
    (by rw [hActEq]; exact hInv.tr0) (hInv.opt _) hInv.vZW hInv.qZW hInv.vB hQBAll
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (le_trans (add_le_add huHi le_rfl) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
    (q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
    (le_trans hVBLe (by decide +kernel)) (by decide +kernel)
    (by rw [mul_zero, zero_add]
        have h1 := q_lin_le_of_coeff (a := 1) (b := 1 / 10000) (c := 104 / 100) (d := 4 / 1000)
          huNN (by decide +kernel) (by decide +kernel)
        rwa [one_mul] at h1)
    (by rw [add_comm (16 * (1 / 10000 : ℚ)), add_assoc]
        exact add_le_add le_rfl (by decide +kernel))
    (q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
    (by rw [hActEq]; exact hInv.tr0B) (by rw [hActEq]; exact hInv.qB0)
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
  refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.pop),
    (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
      ((congrArg Fin.val hNxt.2.2.1).trans hInv.wc),
    (congrArg (fun qs => qs.readCursor.val) hQSt).trans
      (hNxt.2.2.2.2.trans (by rw [hInv.pop, hInv.rcEq, hMod1])),
    (congrArg (fun qs => qs.entries.get ⟨0, Nat.zero_lt_succ 15⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨0, Nat.zero_lt_succ 15⟩) hNxt.2.1).trans hInv.e0),
    (congrArg (fun qs => qs.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩) hQSt).trans
      ((congrArg (fun v => v.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩)
        hNxt.2.1).trans hInv.e1),
    (congrArg (fun qs => qs.entries.get
        ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩) hQSt).trans
      ((congrArg (fun v => v.get
        ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩) hNxt.2.1).trans hInv.e2),
    by rw [hBk.1]; exact hInv.tr0, by rw [hBk.1]; exact hInv.tr0B,
    by rw [hBk.1]; exact hInv.tr1, by rw [hBk.1]; exact hInv.tr1B,
    fun o => by rw [hBk.2.1]; exact hInv.opt o, hBk.2.2.2.2.2.2.1,
    by rw [hBk.2.2.1]; exact hInv.vTZ, ?_,
    by rw [hBk.2.2.1]; exact hInv.vTBLo, by rw [hBk.2.2.1]; exact hInv.vTBHi,
    hBk.2.2.2.2.2.2.2.1, fun a => by rw [hBk.2.2.2.1]; exact hInv.qTZ a, ?_, ?_,
    by rw [hBk.2.2.2.1]; exact hInv.qTB0, by rw [hBk.2.2.2.1]; exact hInv.qTB1⟩
  · have h1 : |numerical32 st'.stateValue.bias.value| ≤
        (vA * u + vB) + (1 / 100) * ((104 / 100) * u + 4 / 1000) + 1 / 20000 :=
      hBk.2.2.2.2.2.2.2.2.1
    rw [q_lin_add_mul_add] at h1
    exact le_trans h1 (q_lin_le_of_coeff huNN
      (le_trans (add_le_add le_rfl (by decide +kernel)) hChk.2.2.2.2.2.2.1)
      (le_trans (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))
        hChk.2.2.2.2.2.2.2.1))
  · have h1 : |numerical32 (st'.actionValues.get _).bias.value - s * u| ≤
        (q0A * u + q0B) + (1 / 100) * (1 / 25000 + (vA * u + vB)) + 1 / 20000 :=
      hBk.2.2.2.2.2.2.2.2.2.2
    rw [hActEq, add_comm (1 / 25000 : ℚ), add_assoc (vA * u), q_lin_add_mul_add] at h1
    refine le_trans h1 (q_lin_le_of_coeff huNN hChk.2.2.2.2.2.2.2.2.1 ?_)
    rw [mul_add, ← add_assoc, add_assoc (q0B + (1 / 100) * vB)]
    exact le_trans (add_le_add le_rfl (by decide +kernel)) hChk.2.2.2.2.2.2.2.2.2
  · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a1 (by rw [hActEq]; exact hNe)
    change |numerical32 (st'.actionValues.get a1).bias.value| ≤ _
    rw [hNE]; exact hInv.qB1

private theorem t2_backup_4steps
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (mask2 : ActionMask probeCfg.maxActions)
    (s R1 : ℚ) (hSUAbs : |s * (R1 / 100)| = R1 / 100)
    (huLo : 1 / 100 ≤ R1 / 100) (huHi : R1 / 100 ≤ 3 / 10)
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (h0 : T2BkInv a0 a1 z0 z1 s (R1 / 100) 0
      (105 / 100) (22 / 10000) (6 / 100) (11 / 10000) (11 / 1000) (45 / 100000) st) :
    PrefixP3 a0 a1 z0 z1 s R1 (runSmdpBackups 4 st (v2OptionPolicy probeCfg mask2)).1 := by
  have huNN : (0 : ℚ) ≤ R1 / 100 := le_trans (by decide +kernel) huLo
  have hPop : 0 < st.queries.populatedCount := by rw [h0.pop]; exact Nat.zero_lt_succ 2
  have h1 := t2_backup_step_a0 st a0 a1 hNe z0 z1 hZ0 mask2 s (R1 / 100) hSUAbs huLo huHi
    0 (Or.inl rfl) (105 / 100) (22 / 10000) (6 / 100) (11 / 10000) (11 / 1000) (45 / 100000)
    (1061 / 1000) (23 / 10000) (71 / 1000) (12 / 10000) (by decide +kernel) h0
  have h2 := t2_backup_step_a0 _ a0 a1 hNe z0 z1 hZ0 mask2 s (R1 / 100) hSUAbs huLo huHi
    1 (Or.inr rfl) (1061 / 1000) (23 / 10000) (71 / 1000) (12 / 10000) (11 / 1000) (45 / 100000)
    (1072 / 1000) (24 / 10000) (82 / 1000) (13 / 10000) (by decide +kernel) h1
  have h3 := t2_backup_step_a1 _ a0 a1 hNe z0 z1 hZ1 mask2 s (R1 / 100) hSUAbs huLo huHi
    (1072 / 1000) (24 / 10000) (82 / 1000) (13 / 10000) (11 / 1000) (45 / 100000)
    (1083 / 1000) (25 / 10000) (22 / 1000) (55 / 100000) (by decide +kernel) h2
  have h4 := t2_backup_step_a0 _ a0 a1 hNe z0 z1 hZ0 mask2 s (R1 / 100) hSUAbs huLo huHi
    0 (Or.inl rfl) (1083 / 1000) (25 / 10000) (82 / 1000) (13 / 10000) (22 / 1000) (55 / 100000)
    (1094 / 1000) (26 / 10000) (93 / 1000) (14 / 10000) (by decide +kernel) h3
  rw [runSmdpBackups_4_eq st (v2OptionPolicy probeCfg mask2) hPop]
  exact ⟨h4.pop, h4.wc, h4.rcEq, h4.e0, h4.e1, h4.e2, h4.tr0, h4.tr0B, h4.tr1, h4.tr1B,
    h4.opt, h4.vZW, h4.vTZ,
    le_trans h4.vB (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel)),
    h4.vTBLo, h4.vTBHi, h4.qZW, h4.qTZ,
    le_trans h4.qB0 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel)),
    le_trans h4.qB1 (q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel)),
    h4.qTB0, h4.qTB1⟩

private theorem pushed_queries_p2 (qs qs0 : QuerySet 16 2 16) (z0 z1 : LatentVec 16)
    (a0 a1 : Fin 2) (hEq : qs = qs0) (hPop : qs0.populatedCount = 2) (hRc : qs0.readCursor.val = 0)
    (hE0 : qs0.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩)
    (hE1 : qs0.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ = ⟨z0, a0⟩) :
    let qs' := qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩
    qs'.populatedCount = 3 ∧ qs'.writeCursor.val = 3 ∧ qs'.readCursor.val = 0 ∧
    qs'.entries.get ⟨0, Nat.zero_lt_succ 15⟩ = ⟨z0, a0⟩ ∧
    qs'.entries.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩ = ⟨z0, a0⟩ ∧
    qs'.entries.get ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13))⟩ = ⟨z1, a1⟩ := by
  subst hEq
  have hPush := querySet_push_eq qs probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩
    (by rw [hPop]; exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 13)))
  exact ⟨hPush.1.trans (by rw [hPop]), hPush.2.1.trans (by rw [hPop]),
    (congrArg Fin.val hPush.2.2.1).trans hRc,
    (hPush.2.2.2.2 ⟨0, Nat.zero_lt_succ 15⟩ (by rw [hPop]; exact Nat.zero_lt_succ 1)).trans hE0,
    (hPush.2.2.2.2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 14)⟩
      (by rw [hPop]; exact Nat.lt_succ_self 1)).trans hE1,
    (congrArg (fun idx => (qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩).entries.get
      idx) (Fin.ext hPop)).symm.trans hPush.2.2.2.1⟩

theorem planner_t2_step
    (p2 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (s R1 : ℚ) (hS : s = 1 ∨ s = -1) (hR1Lo : 1 ≤ R1) (hR1Hi : R1 ≤ 30)
    (hP2 : PrefixP2 a0 a1 z0 s R1 p2)
    (mask2 : ActionMask probeCfg.maxActions)
    (r2 : ModelReward) (hR2Eq : numerical32 r2.value = 0)
    (optTgt1 : Vector UnitProb 4) (ext1 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp2 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z1, a1, r2, z2, oneUnit, oneUnit, optTgt1, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask2 z2, Vector.replicate 4 oneUnit, ext1, trEv⟩
    PrefixP3 a0 a1 z0 z1 s R1
      (smdpLearnAndPlanCosted p2 (v2OptionPolicy probeCfg mask2) inp2).val.1 := by
  intro inp2
  have hSAbs : |s| = 1 := by rcases hS with rfl | rfl <;> decide +kernel
  have huLo : 1 / 100 ≤ R1 / 100 := div_le_div_of_nonneg_right hR1Lo (by decide +kernel)
  have huNN : (0 : ℚ) ≤ R1 / 100 := le_trans (by decide +kernel) huLo
  have huHi : R1 / 100 ≤ 3 / 10 :=
    le_trans (div_le_div_of_nonneg_right hR1Hi (by decide +kernel)) (by decide +kernel)
  have hSUAbs : |s * (R1 / 100)| = R1 / 100 := by
    rw [abs_mul, hSAbs, one_mul, abs_of_nonneg huNN]
  have hP2VB : |numerical32 p2.stateValue.bias.value| ≤ (104 / 100) * (R1 / 100) + 1 / 500 := hP2.vB
  have hP2QB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (R1 / 100)| ≤
      (5 / 100) * (R1 / 100) + 1 / 1000 := hP2.qB0
  have hML := smdpModelLearn_fields p2 inp2
  let learned := (smdpModelLearnCosted p2 inp2).val
  have hTr1U := transitionSlice_update_bounds (p2.transitions.get a1) z1 z2 r2 0 (1 / 16) 0 0 0 0
    hP2.tr1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [hR2Eq, abs_zero]; decide +kernel) true (fun _ => hZ1)
  dsimp only at hTr1U
  have hPred1 : |numerical32 ((p2.transitions.get a1).predictCosted z1).val.reward.value| ≤
      1 / 50000 := by
    have hTP := transitionSlice_predict_bounds (p2.transitions.get a1) z1 0 (1 / 16) 0 0 0 0
      hP2.tr1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact q_abs_le_of_sub_add (q_sub_zero_add hTP.2 (list_sum16_zero_right _ z1 hZ1))
      hP2.tr1.rewB (by rw [zero_add])
  have hLTr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (R1 / 100 + 1 / 10000)
      (learned.transitions.get a0) := by
    rw [hML.2.1 a0 (fun h => hNe h.symm)]; exact hP2.tr0
  have hLTr0B : |numerical32 (learned.transitions.get a0).rewardBias.value - s * (R1 / 100)| ≤
      1 / 25000 := by rw [hML.2.1 a0 (fun h => hNe h.symm)]; exact hP2.tr0B
  have hLTr1Eq : learned.transitions.get a1 =
      ((p2.transitions.get a1).updateCosted defaultPlannerStepSize z1 z2 r2).val := hML.1
  have hLTr1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000) (learned.transitions.get a1) := by
    rw [hLTr1Eq]
    exact transInv_mono hTr1U.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by rw [ite_eq_left rfl])
      (by rw [hR2Eq, abs_zero]; decide +kernel)
  have hLTr1B : |numerical32 (learned.transitions.get a1).rewardBias.value| ≤ 1 / 20000 := by
    rw [hLTr1Eq]
    have hRB1 : numerical32 (p2.transitions.get a1).rewardBias.value = 0 :=
      abs_eq_zero.mp (le_antisymm hP2.tr1.rewB (abs_nonneg _))
    have hA := hTr1U.2.2.1
    rw [hRB1, zero_add, hR2Eq, zero_sub] at hA
    have hEx : |(1 / 100) * (-numerical32
        ((p2.transitions.get a1).predictCosted z1).val.reward.value)| ≤ 1 / 5000000 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 1 / 100)]
      exact le_trans (mul_le_mul_of_nonneg_left hPred1 (by decide +kernel)) (by decide +kernel)
    exact q_abs_le_of_sub_add hA hEx (by decide +kernel)
  have hLOpt : ∀ o : Fin 4, OptRewardInv (1 / 10000) ((104 / 100) * (R1 / 100) + 2 / 1000)
      (1 / 12000) (7 / 5) (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p2.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt1.get o) oneUnit
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask2 z2).get o)
      z1 z2 a1 r2).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask2 z2 o]
    have hU := smdpOptionModel_update_reward_inv (p2.smdpOptions.get o)
      (p2.optionsGammaAligned o) mask2 o (optTgt1.get o) oneUnit z1 z2 a1 r2 0 (1 / 25000)
      (R1 / 100 + 1 / 1000) (1 / 20000) (4 / 5) 0 (2 * (R1 / 100) + 1 / 100) (hP2.opt o)
      (by rw [hR2Eq, abs_zero]) (fun i => by rw [hZ1 i, abs_zero])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (le_trans (add_le_add huHi le_rfl) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
      (by rw [zero_add, add_comm (16 * (1 / 25000 : ℚ)), add_assoc (R1 / 100), mul_add, add_assoc]
          exact add_le_add le_rfl (by decide +kernel))
      (q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
    refine optRewardInv_mono hU ?_ ?_ (by decide +kernel) (by decide +kernel)
    · rw [mul_right_comm (1 / 100 : ℚ), add_comm (1 / 25000 : ℚ), add_assoc _ (1 / 25000 : ℚ),
        q_lin_mul_add]
      exact q_lin_u_hi huHi (by decide +kernel) (by decide +kernel)
    · rw [mul_right_comm (1 / 100 : ℚ)]
      have h1 : ((1 : ℚ) * (R1 / 100) + 1 / 1000) +
          (1 / 100) * (4 / 5 + 1 + 1 / 50000) * (2 * (R1 / 100) + 1 / 100) + 1 / 35000 ≤
          (104 / 100) * (R1 / 100) + 2 / 1000 := by
        rw [q_lin_add_mul_add]
        exact q_lin_le_of_coeff huNN (by decide +kernel) (by decide +kernel)
      rwa [one_mul] at h1
  let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit
  let realRho := realTransitionWeight .retrace oneUnit oneUnit
  have hTcEq : realTc = defaultPlannerLambda := retraceWeight_default_one_one
  have hTcB := retraceWeight_default_bounds oneUnit oneUnit
  have hVNext : numerical32 (p2.stateValue.eval z2).value =
      numerical32 p2.stateValue.bias.value := linearHead_eval16_zeroWeights p2.stateValue z2 hP2.vZW
  let realTgt := bellmanTarget defaultPlannerGamma r2 (p2.stateValue.eval z2)
  have hP2VBLe1 : |numerical32 p2.stateValue.bias.value| ≤ 1 :=
    le_trans hP2VB (q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
  have hRTApprox := bellmanTarget_approx r2 (p2.stateValue.eval z2)
    (by rw [hR2Eq, abs_zero]; decide +kernel)
    (by rw [hVNext]; exact le_trans hP2VBLe1 (by decide +kernel))
  have hRTZero : |numerical32 realTgt.value - (127 / 128) * numerical32 p2.stateValue.bias.value| ≤
      1 / 50000 := by
    have h1 := hRTApprox; rw [hR2Eq, zero_add, hVNext] at h1; exact h1
  have hRTAbs : |numerical32 realTgt.value| ≤ (104 / 100) * (R1 / 100) + 1 / 400 := by
    have hEx : |(127 / 128) * numerical32 p2.stateValue.bias.value| ≤
        (104 / 100) * (R1 / 100) + 1 / 500 := by
      rw [abs_mul, abs_of_nonneg (by decide +kernel : (0 : ℚ) ≤ 127 / 128)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by decide +kernel)) hP2VB
    exact q_abs_le_of_sub_add hRTZero hEx
      (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))
  have hQBAll2 : ∀ a : Fin 2, |numerical32 (p2.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · refine q_abs_le_of_sub_add hP2QB0 (by rw [hSUAbs]) ?_
      have h1 : ((1 : ℚ) * (R1 / 100) + 0) + ((5 / 100) * (R1 / 100) + 1 / 1000) ≤ 1 := by
        rw [q_lin_add_lin]
        exact q_lin_u_hi huHi (by decide +kernel) (by decide +kernel)
      rwa [one_mul, add_zero] at h1
    · exact le_trans hP2.qB1 (by decide +kernel)
  have hQTBAll2 : ∀ a : Fin 2, |numerical32 (p2.actionValueTraces.get a).bias.value| ≤ 1 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · rw [hP2.qTB0]; decide +kernel
      · rw [hP2.qTB1, abs_zero]; decide +kernel
  let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p2.actionValues p2.actionValueTraces z1 a1 realTgt).val
  let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p2.stateValue p2.stateValueTrace z1 realTgt).val
  have hQU := updateRealActionValues_bounds realTc p2.actionValues p2.actionValueTraces z1 a1
    realTgt 0 1 0 1 ((104 / 100) * (R1 / 100) + 1 / 400)
    (fun a => headZeroWeights_abs_zero (hP2.qZW a)) hQBAll2
    (fun a => traceZeroWeights_abs_zero (hP2.qTZ a)) hQTBAll2 hRTAbs
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [mul_zero, add_zero, add_assoc]
        exact q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
  have hVU := updateRealStateValue_bounds realTc realRho p2.stateValue p2.stateValueTrace z1
    realTgt 0 1 0 (1 + 1 / 50000) ((104 / 100) * (R1 / 100) + 1 / 400) hTcB.2
    (headZeroWeights_abs_zero hP2.vZW) hP2VBLe1
    (traceZeroWeights_abs_zero hP2.vTZ) hP2.vTBLo hP2.vTBHi (by decide +kernel) hRTAbs
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [mul_zero, add_zero, add_assoc]
        exact q_lin_u_hi huHi (by decide +kernel) (by decide +kernel))
  have hQTB0 : |numerical32 (qRes.2.get a0).bias.value - (127 / 128) * (4 / 5)| ≤ 1 / 5000 :=
    q_t2_qtb0 (hQU.1 a0) hP2.qTB0 (ite_eq_right (fun h => hNe h.symm))
      (hTcEq ▸ defaultPlannerLambda_approx)
  have hQTB1 : numerical32 (qRes.2.get a1).bias.value = 1 := hQU.2.2.1 a1 hP2.qTB1 rfl
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hP2.qTZ a i) (Or.inr (hZ1 i))
  have hQZW : ∀ a : Fin 2, HeadZeroWeights (qRes.1.get a) := fun a i =>
    (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hP2.qZW a i)
  have hDeltaQ2 : |numerical32 realTgt.value -
      numerical32 ((p2.actionValues.get a1).eval z1).value| ≤
      (104 / 100) * (R1 / 100) + 3 / 1000 := by
    have hP1E : numerical32 ((p2.actionValues.get a1).eval z1).value =
        numerical32 (p2.actionValues.get a1).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hP2.qZW a1)
    rw [hP1E]
    have hSum := le_trans (abs_sub _ _) (add_le_add hRTAbs hP2.qB1)
    rw [add_assoc] at hSum
    exact le_trans hSum (add_le_add le_rfl (by decide +kernel))
  have hQB0 : |numerical32 (qRes.1.get a0).bias.value - s * (R1 / 100)| ≤
      (6 / 100) * (R1 / 100) + 11 / 10000 :=
    q_t2_qb0 (hQU.2.2.2.2.2.1 a0) hP2QB0 hDeltaQ2
      (q_abs_le_of_sub_add hQTB0 (by decide +kernel : |(127 / 128 : ℚ) * (4 / 5)| ≤ 795 / 1000)
        (by decide +kernel)) huLo
  have hQB1 : |numerical32 (qRes.1.get a1).bias.value| ≤
      (11 / 1000) * (R1 / 100) + 45 / 100000 :=
    q_t2_qb1 (hQU.2.2.2.2.2.1 a1) hQTB1 hP2.qB1 hDeltaQ2 huLo
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hP2.vTZ i) (hZ1 i)
  have hVZW : HeadZeroWeights vRes.1 := fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hP2.vZW i)
  have hVTBLo : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
  have hVTBHi : numerical32 vRes.2.bias.value ≤ 9 / 5 + 1 / 1000 :=
    le_trans hVU.1.2 (by decide +kernel)
  have hVB : |numerical32 vRes.1.bias.value| ≤ (105 / 100) * (R1 / 100) + 22 / 10000 := by
    have hVP2 : numerical32 (p2.stateValue.eval z1).value =
        numerical32 p2.stateValue.bias.value := hVU.2.2.2.2.2.2.2 hP2.vZW
    exact q_t2_vb (hVP2 ▸ hVU.2.2.2.1) hRTZero hP2VB
      (abs_le.mpr ⟨le_trans (by decide +kernel) hVTBLo, le_trans hVTBHi (by decide +kernel)⟩) huLo
  have hPQ := pushed_queries_p2 learned.queries p2.queries z0 z1 a0 a1
    hML.2.2.2.1 hP2.pop hP2.rc hP2.e0 hP2.e1
  have hLap : (smdpLearnAndPlanCosted p2 (v2OptionPolicy probeCfg mask2) inp2).val.1 =
      (runSmdpBackups 4 { learned with
        queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 } (v2OptionPolicy probeCfg mask2)).1 := by
    have hF := smdpLearnAndPlan_fields p2 (v2OptionPolicy probeCfg mask2) inp2
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  rw [hLap]
  exact t2_backup_4steps a0 a1 hNe z0 z1 hZ0 hZ1 mask2 s R1 hSUAbs huLo huHi _
    ⟨hPQ.1, hPQ.2.1, hPQ.2.2.1, hPQ.2.2.2.1, hPQ.2.2.2.2.1, hPQ.2.2.2.2.2,
     hLTr0, hLTr0B, hLTr1, hLTr1B, hLOpt, hVZW, hVTZ, hVB, hVTBLo, hVTBHi,
     hQZW, hQTZ, hQB0, hQB1, hQTB0, hQTB1⟩

end AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2
