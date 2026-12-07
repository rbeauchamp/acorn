module

public import AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
public import AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityRegimeShiftPlan

open Acorn Acorn.Poly Acorn.Wire Acorn.RealSwiftTd Acorn.V2.Agent Acorn.V2.LatentActionModel
  Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner AcornVerif.CurrentFloat
  AcornVerif.CurrentArithmetic AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
  AcornVerif.V2.AgentV2Frame2Float AcornVerif.V2.AgentV2PerceivingFrame2Control
  AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
  AcornVerif.V2.AgentV2PerceivingFrame2PlanAux AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
  AcornVerif.V2.AgentV2PerceivingFrame2PlanStep AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup
  AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase
  AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

def b32_inv128 : Binary32 := ⟨0x3c000000⟩

def b32_negInv128 : Binary32 := ⟨0xbc000000⟩

theorem b32_inv128_finite : b32_inv128.Finite := by decide

theorem b32_negInv128_finite : b32_negInv128.Finite := by decide

theorem b32_inv128_num : numerical32 b32_inv128 = 1 / 128 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = 1 / 128; norm_num

theorem b32_negInv128_num : numerical32 b32_negInv128 = -(1 / 128) := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = -(1 / 128); norm_num

private theorem sarsa_step_true_hold
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩)
    (input : ControlStepInput 17 ⟨2, by decide⟩)
    (hF : FeatsZeroLatent input.features)
    (Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi'
      Wb' Zb' Hb' Pb' VOld' VDel' : ℚ) (useWide : Bool)
    (hInv : SarsaInv true 0 0 0 0 Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R)
    (hChk : R ≤ 35 ∧ R + Wb + VOld + 1 / 5000 ≤ D ∧ D ≤ 40 ∧
      0 ≤ Wb ∧ 0 ≤ Zb ∧ 0 ≤ Hb ∧ Wb ≤ 1 / 20 ∧ Zb ≤ 1 / 1000 ∧
      Hb ≤ 1 / 10 ∧ Pb ≤ 1 / 50 ∧ VOld ≤ 1 / 10 ∧ 0 ≤ VDel ∧ VDel ≤ 1 / 10 ∧
      1 / 66000 ≤ ALo ∧
      βLo' ≤ βLo - (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ∧
      βHi + (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ≤ βHi' ∧
      -(87 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(73 / 8 : ℚ) ∧
      0 ≤ ALo' ∧ AHi' ≤ 1 / 5000 ∧
      (if useWide then ALo' ≤ 1 / 66000 ∧ 1 / 8000 ≤ AHi'
        else
          -(83 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(39 / 4 : ℚ) ∧
          ALo' ≤ 1 / 35000 ∧ 1 / 15000 ≤ AHi') ∧
      Wb + (D + VDel) * Zb + 5 / 1000000 ≤ Wb' ∧
      (Zb + 1 / 1000000) + (101 / 100) * AHi' + 5 / 1000000 ≤ Zb' ∧
      (Hb + (D + VDel) * Zb + 5 / 1000000) +
        (Hb + (D + VDel) * Zb + 5 / 1000000) * ((Zb + 1 / 1000000) + 3 * AHi') +
        1 / 100000 ≤ Hb' ∧
      (Pb + 1 / 1000000) + (Hb + (D + VDel) * Zb + 5 / 1000000) + 5 / 1000000 ≤ Pb' ∧
      Wb + 1 / 30000 ≤ VOld' ∧
      2 * (Wb + (D + VDel) * Zb + 5 / 1000000) + 1 / 30000 ≤ VDel') :
    SarsaInv true 0 0 0 0 Wb' Zb' Hb' Pb' βLo' βHi' ALo' AHi' VOld' VDel' (st.step input).1 := by
  rcases hChk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, hAlC, hM1, hM2, hM3, hM4, hM5, hM6⟩
  have hAlpha : ∀ b : Binary32, b.Finite → βLo' ≤ numerical32 b → numerical32 b ≤ βHi' →
      ALo' ≤ numerical32 (Portable.exp b) ∧ numerical32 (Portable.exp b) ≤ AHi' :=
    fun b hbF hLo hHi => by
    cases useWide
    · simp only [Bool.false_eq_true, ↓reduceIte] at hAlC
      have h := beta_interval_alpha_bounds b hbF (le_trans hAlC.1 hLo) (le_trans hHi hAlC.2.1)
      exact ⟨le_trans hAlC.2.2.1 h.2.1, le_trans h.2.2 hAlC.2.2.2⟩
    · simp only [↓reduceIte] at hAlC
      have h := beta_wide_alpha_bounds b hbF (le_trans h17 hLo) (le_trans hHi h18)
      exact ⟨le_trans hAlC.1 h.2.1, le_trans h.2.2 hAlC.2⟩
  have hRaw := sarsa_step_from_zeroLatent st input true hF
    Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi'
    hInv hRF hRB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⟨h15, h16⟩ ⟨h17, h18⟩
    hAlpha h19 h20 (fun h => Bool.noConfusion h)
  exact sarsaInv_mono_true hRaw hM1 hM2 hM3 hM4 hM5 hM6

private theorem sarsa_step_weights_hold
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩)
    (input : ControlStepInput 17 ⟨2, by decide⟩)
    (hFeats : FeatsBounded input.features)
    (latZero : Bool) (Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D WlOut WbOut : ℚ)
    (hInv : SarsaInv latZero Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R)
    (hChk : R ≤ 35 ∧ R + Wl + Wb + VOld + 1 / 5000 ≤ D ∧ D ≤ 40 ∧
      0 ≤ Wl ∧ 0 ≤ Zl ∧ 0 ≤ Wb ∧ Wl ≤ 1 / 10 ∧ Zl ≤ 1 / 100 ∧
      Wb ≤ 1 / 10 ∧ Zb ≤ 1 / 100 ∧ VOld ≤ 1 / 10 ∧ VDel ≤ 1 / 10 ∧
      Wl + (D + VDel) * Zl + 1 / 50000 ≤ WlOut ∧
      Wb + (D + VDel) * Zb + 1 / 50000 ≤ WbOut) :
    (∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32
        (((st.step input).1.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value| ≤ WlOut) ∧
    (∀ a : Fin 2,
      |numerical32 (((st.step input).1.heads.get a).slots.get ⟨16, by decide⟩).weight.value| ≤
        WbOut) := by
  rcases hChk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hO1, hO2⟩
  have h := sarsa_step_weights_only st input hFeats latZero Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi
    ALo AHi VOld VDel R D hInv hRF hRB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨fun a j => le_trans (h.1 a j) hO1, fun a => le_trans (h.2 a) hO2⟩

private theorem sarsa_predict_zeroLatent_bound
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩)
    (Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel B : ℚ)
    (hInv : SarsaInv true 0 0 0 0 Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hWb0 : 0 ≤ Wb) (hWb30 : Wb ≤ 30) (hB : Wb + 1 / 30000 ≤ B)
    (feats : Vector Binary32 17) (hFB : FeatsBounded feats) (a : Fin 2) :
    ((st.predictAllCosted feats).val.get a).Finite ∧
    |numerical32 ((st.predictAllCosted feats).val.get a)| ≤ B := by
  have hP := sarsa_predictAll_bounds st feats hFB 0 Wb le_rfl hWb0
    (by rw [zero_add]; exact hWb30)
    (fun b j => by rw [(sarsaInv_zeroLatentWeights hInv b j).2, abs_zero])
    (fun b => (hInv.biasSlot b).1) a
  exact ⟨hP.1, hP.2.trans (by rw [zero_add]; exact hB)⟩

theorem regimeShiftHold_sarsa_t0_to_t6
    (inp0 inp1 inp2 inp3 inp4 inp5 : ControlStepInput 17 ⟨2, by decide⟩)
    (hF0 : FeatsZeroLatent inp0.features) (hF1 : FeatsZeroLatent inp1.features)
    (hF2 : FeatsZeroLatent inp2.features) (hF3 : FeatsZeroLatent inp3.features)
    (hF4 : FeatsZeroLatent inp4.features) (hF5 : FeatsZeroLatent inp5.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hR1F : inp1.reward.Finite) (hR1 : |numerical32 inp1.reward| ≤ 1)
    (hR2F : inp2.reward.Finite) (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hR3F : inp3.reward.Finite) (hR3 : |numerical32 inp3.reward| ≤ 16)
    (hR4F : inp4.reward.Finite) (hR4 : |numerical32 inp4.reward| ≤ 0)
    (hR5F : inp5.reward.Finite) (hR5 : |numerical32 inp5.reward| ≤ 1 / 128) :
    let st0 := RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩
    let st1 := (st0.step inp0).1
    let st2 := (st1.step inp1).1
    let st3 := (st2.step inp2).1
    let st4 := (st3.step inp3).1
    let st5 := (st4.step inp4).1
    let st6 := (st5.step inp5).1
    (∀ st ∈ [st0, st1, st2, st3, st4, st5], ∀ a : Fin 2, ∀ j : Fin 16,
      let w := ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st2.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st2.predictAllCosted feats).val.get a)| ≤ 3 / 10000) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st4.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st4.predictAllCosted feats).val.get a)| ≤ 5 / 1000) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st6.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st6.predictAllCosted feats).val.get a)| ≤ 5 / 1000) := by
  intro st0 st1 st2 st3 st4 st5 st6
  have h0 : SarsaInv true 0 0 0 0 0 0 0 0 (-(100 / 10)) (-(99 / 10))
      (1 / 35000) (1 / 15000) 0 0 st0 := sarsa_initial_inv
  have h1 := sarsa_step_true_hold st0 inp0 hF0
    0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) 0 0
    0 (1 / 1000) (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000)
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000) (1 / 30000) (5 / 100000)
    false h0 hR0F hR0 (by norm_num)
  have h2 := sarsa_step_true_hold st1 inp1 hF1
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
    (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
    1 2 (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000)
    (18 / 100000) (16 / 100000) (20 / 100000) (21 / 100000) (4 / 100000) (38 / 100000)
    false h1 hR1F hR1 (by norm_num)
  have h3 := sarsa_step_true_hold st2 inp2 hF2
    (18 / 100000) (16 / 100000) (20 / 100000) (21 / 100000)
    (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (38 / 100000)
    0 (1 / 1000) (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000)
    (19 / 100000) (24 / 100000) (22 / 100000) (43 / 100000) (22 / 100000) (41 / 100000)
    false h2 hR2F hR2 (by norm_num)
  have h4 := sarsa_step_true_hold st3 inp3 hF3
    (19 / 100000) (24 / 100000) (22 / 100000) (43 / 100000)
    (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000) (22 / 100000) (41 / 100000)
    16 17 (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000)
    (43 / 10000) (38 / 100000) (44 / 10000) (48 / 10000) (23 / 100000) (86 / 10000)
    true h3 hR3F hR3 (by norm_num)
  have h5 := sarsa_step_true_hold st4 inp4 hF4
    (43 / 10000) (38 / 100000) (44 / 10000) (48 / 10000)
    (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000) (23 / 100000) (86 / 10000)
    0 (1 / 100) (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000)
    (44 / 10000) (52 / 100000) (45 / 10000) (93 / 10000) (44 / 10000) (87 / 10000)
    true h4 hR4F hR4 (by norm_num)
  have h6 := sarsa_step_weights_hold st5 inp5 (featsZeroLatent_bounded hF5) true
    0 0 0 0 (44 / 10000) (52 / 100000) (45 / 10000) (93 / 10000)
    (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000) (44 / 10000) (87 / 10000)
    (1 / 128) (2 / 100) (1 / 50000) (45 / 10000) h5 hR5F hR5 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sarsaInv_zeroLatentWeights h0
    · exact sarsaInv_zeroLatentWeights h1
    · exact sarsaInv_zeroLatentWeights h2
    · exact sarsaInv_zeroLatentWeights h3
    · exact sarsaInv_zeroLatentWeights h4
    · exact sarsaInv_zeroLatentWeights h5
  · exact sarsa_predict_zeroLatent_bound st2 _ _ _ _ _ _ _ _ _ _ (3 / 10000) h2
      (by norm_num) (by norm_num) (by norm_num)
  · exact sarsa_predict_zeroLatent_bound st4 _ _ _ _ _ _ _ _ _ _ (5 / 1000) h4
      (by norm_num) (by norm_num) (by norm_num)
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st6 feats hFB (1 / 50000) (45 / 10000)
      (by norm_num) (by norm_num) (by norm_num) h6.1 h6.2 a
    exact ⟨hP.1, hP.2.trans (by norm_num)⟩

theorem q_sgn_abs {s : ℚ} (hS : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hS with rfl | rfl
  · exact abs_one
  · rw [abs_neg, abs_one]

theorem q_sgn_sq {s : ℚ} (hS : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hS with rfl | rfl
  · exact one_mul 1
  · rw [neg_mul_neg, one_mul]

theorem q_abs_mul_sgn {s x : ℚ} (hS : s = 1 ∨ s = -1) : |s * x| = |x| := by
  rw [abs_mul, q_sgn_abs hS, one_mul]

theorem q_abs_sub_sgn {s x y e : ℚ} (hS : s = 1 ∨ s = -1) (h : |x - y| ≤ e) :
    |s * x - s * y| ≤ e := by
  rw [← mul_sub, q_abs_mul_sgn hS]; exact h

theorem q_abs_of_sgn_bounds {s x lo hi B : ℚ} (hS : s = 1 ∨ s = -1)
    (hLo : -lo ≤ s * x) (hHi : s * x ≤ hi) (hLoB : lo ≤ B) (hHiB : hi ≤ B) : |x| ≤ B := by
  rw [← q_abs_mul_sgn hS]
  exact abs_le.mpr ⟨(neg_le_neg hLoB).trans hLo, hHi.trans hHiB⟩

theorem q_lower_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

theorem q_upper_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e := by
  have h1 := sub_le_iff_le_add.mp (abs_le.mp h).2
  rwa [add_comm] at h1

theorem q_mul_bounds_pos_hi {a b aLo aHi bHi : ℚ}
    (ha0 : 0 ≤ aLo) (ha1 : aLo ≤ a) (ha2 : a ≤ aHi) (hb2 : b ≤ bHi) (hbHi0 : 0 ≤ bHi) :
    a * b ≤ aHi * bHi := by
  have haNN : 0 ≤ a := ha0.trans ha1
  exact (mul_le_mul_of_nonneg_left hb2 haNN).trans (mul_le_mul_of_nonneg_right ha2 hbHi0)

theorem q_mul_bounds_pos_lo_neg {a b aLo aHi bNeg : ℚ}
    (ha0 : 0 ≤ aLo) (ha1 : aLo ≤ a) (ha2 : a ≤ aHi) (hb1 : -bNeg ≤ b) (hbN0 : 0 ≤ bNeg) :
    -(aHi * bNeg) ≤ a * b := by
  have haNN : 0 ≤ a := ha0.trans ha1
  have h1 : -(a * bNeg) ≤ a * b := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hb1 haNN
  exact (neg_le_neg (mul_le_mul_of_nonneg_right ha2 hbN0)).trans h1

theorem q_rb_contract_small {u r B e : ℚ}
    (hU : |u - (99 / 100) * r| ≤ e) (hR : |r| ≤ B) (hC : e ≤ (1 / 100) * B) : |u| ≤ B := by
  have h99 : |(99 / 100 : ℚ) * r| ≤ (99 / 100) * B := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  have hS := plan_q_abs_le_of_sub hU h99
  have h1 : (99 / 100 : ℚ) * B + e ≤ (99 / 100) * B + (1 / 100) * B := add_le_add_right hC _
  rw [← add_mul, show (99 / 100 : ℚ) + 1 / 100 = 1 by norm_num, one_mul] at h1
  exact hS.trans h1

theorem q_sgn_upper_shift {s a b B e : ℚ} (hS : s = 1 ∨ s = -1)
    (hShift : |a - b| ≤ e) (hB : s * b ≤ B) : s * a ≤ B + e := by
  have h1 := sub_le_iff_le_add.mp (abs_le.mp (q_abs_sub_sgn hS hShift)).2
  rw [add_comm] at h1
  exact h1.trans (add_le_add_left hB _)

theorem q_sgn_lower_shift {s a b B e : ℚ} (hS : s = 1 ∨ s = -1)
    (hShift : |a - b| ≤ e) (hB : -B ≤ s * b) : -(B + e) ≤ s * a := by
  have h1 : s * b - e ≤ s * a :=
    sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp (q_abs_sub_sgn hS hShift)).1)
  have h2 : -(B + e) = -B - e := by rw [neg_add, ← sub_eq_add_neg]
  exact (h2 ▸ sub_le_sub_right hB e).trans h1

theorem q_shift_of_upd {u a d t e B : ℚ}
    (hA : |u - (a + (1 / 100) * d * t)| ≤ e)
    (hP : |(1 / 100) * d * t| ≤ B) : |u - a| ≤ B + e := by
  have hId : u - a = (u - (a + (1 / 100) * d * t)) + (1 / 100) * d * t := by
    rw [sub_add_eq_sub_sub, sub_add_cancel]
  rw [hId, add_comm B e]
  exact (abs_add_le _ _).trans (add_le_add hA hP)

private theorem t3_rewBias_bounds {s3 rNew rOld pred : ℚ} (hS3 : s3 = 1 ∨ s3 = -1)
    (hU : |rNew - (rOld + (1 / 100) * (s3 * 16 - pred))| ≤ 1 / 30000)
    (hOld : |rOld| ≤ 11 / 1000) (hPred : |pred| ≤ 12 / 1000) :
    148 / 1000 ≤ s3 * rNew ∧ s3 * rNew ≤ 18 / 100 := by
  have hS := q_abs_sub_sgn hS3 hU
  rw [mul_add, mul_left_comm s3 (1 / 100), mul_sub, ← mul_assoc, q_sgn_sq hS3, one_mul] at hS
  have hRB := abs_le.mp (show |s3 * rOld| ≤ 11 / 1000 by rw [q_abs_mul_sgn hS3]; exact hOld)
  have hPr := abs_le.mp (show |s3 * pred| ≤ 12 / 1000 by rw [q_abs_mul_sgn hS3]; exact hPred)
  have hSubLo : (15988 / 1000 : ℚ) ≤ 16 - s3 * pred :=
    (by norm_num : (15988 / 1000 : ℚ) ≤ 16 - 12 / 1000).trans (sub_le_sub_left hPr.2 16)
  have hSubHi : 16 - s3 * pred ≤ 16012 / 1000 :=
    (sub_le_sub_left hPr.1 16).trans (by norm_num)
  have hMLo : (15988 / 100000 : ℚ) ≤ (1 / 100) * (16 - s3 * pred) :=
    (by norm_num : (15988 / 100000 : ℚ) ≤ (1 / 100) * (15988 / 1000)).trans
      (mul_le_mul_of_nonneg_left hSubLo (by norm_num))
  have hMHi : (1 / 100) * (16 - s3 * pred) ≤ 16012 / 100000 :=
    (mul_le_mul_of_nonneg_left hSubHi (by norm_num)).trans (by norm_num)
  have hLo : (148 / 1000 : ℚ) ≤ s3 * rOld + (1 / 100) * (16 - s3 * pred) - 1 / 30000 :=
    (by norm_num : (148 / 1000 : ℚ) ≤ -(11 / 1000) + 15988 / 100000 - 1 / 30000).trans
      (sub_le_sub_right (add_le_add hRB.1 hMLo) _)
  have hHi : s3 * rOld + (1 / 100) * (16 - s3 * pred) + 1 / 30000 ≤ 18 / 100 :=
    (add_le_add_left (add_le_add hRB.2 hMHi) _).trans (by norm_num)
  exact ⟨hLo.trans (q_lower_of_abs hS), (q_upper_of_abs hS).trans hHi⟩

private theorem t3_qTrace_bounds {g eA eO tA tO : ℚ}
    (hgLo : 0 ≤ g) (hgHi : g ≤ 795 / 1000)
    (heA : 7935 / 10000 ≤ eA ∧ eA ≤ 1) (heO : 7935 / 10000 ≤ eO ∧ eO ≤ 1)
    (htA : |tA - (g * eA + 1)| ≤ 1 / 50000) (htO : |tO - g * eO| ≤ 1 / 50000) :
    (9999 / 10000 ≤ tA ∧ tA ≤ 180 / 100) ∧
    (-(1 / 1000) ≤ tO ∧ tO ≤ 80 / 100) ∧
    (835 / 1000 ≤ tA - tO ∧ tA - tO ≤ 117 / 100) := by
  have heANN : 0 ≤ eA := (by norm_num : (0 : ℚ) ≤ 7935 / 10000).trans heA.1
  have heONN : 0 ≤ eO := (by norm_num : (0 : ℚ) ≤ 7935 / 10000).trans heO.1
  have hALo : 0 ≤ g * eA := mul_nonneg hgLo heANN
  have hAHi : g * eA ≤ 795 / 1000 :=
    (mul_le_mul hgHi heA.2 heANN (by norm_num)).trans (by rw [mul_one])
  have hOLo : 0 ≤ g * eO := mul_nonneg hgLo heONN
  have hOHi : g * eO ≤ 795 / 1000 :=
    (mul_le_mul hgHi heO.2 heONN (by norm_num)).trans (by rw [mul_one])
  have hTA : 9999 / 10000 ≤ tA ∧ tA ≤ 180 / 100 :=
    ⟨((by norm_num : (9999 / 10000 : ℚ) ≤ 0 + 1 - 1 / 50000).trans
        (sub_le_sub_right (add_le_add_left hALo 1) _)).trans (q_lower_of_abs htA),
     (q_upper_of_abs htA).trans
        ((add_le_add_left (add_le_add_left hAHi 1) _).trans (by norm_num))⟩
  have hTO : -(1 / 1000) ≤ tO ∧ tO ≤ 80 / 100 :=
    ⟨((by norm_num : -(1 / 1000 : ℚ) ≤ 0 - 1 / 50000).trans
        (sub_le_sub_right hOLo _)).trans (q_lower_of_abs htO),
     (q_upper_of_abs htO).trans ((add_le_add_left hOHi _).trans (by norm_num))⟩
  have hDiff : 835 / 1000 ≤ tA - tO ∧ tA - tO ≤ 117 / 100 := by
    have hDLo : -(2065 / 10000 : ℚ) ≤ eA - eO :=
      (by norm_num : -(2065 / 10000 : ℚ) ≤ 7935 / 10000 - 1).trans (sub_le_sub heA.1 heO.2)
    have hDHi : eA - eO ≤ 2065 / 10000 :=
      (sub_le_sub heA.2 heO.1).trans (by norm_num)
    have hPAbs : |g * (eA - eO)| ≤ 1642 / 10000 := by
      rw [abs_mul, abs_of_nonneg hgLo]
      exact (mul_le_mul hgHi (abs_le.mpr ⟨hDLo, hDHi⟩) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hPA := abs_le.mp hPAbs
    have hPSub : (g * eA + 1) - g * eO = g * (eA - eO) + 1 := by
      rw [add_sub_right_comm, ← mul_sub]
    have hLo1 := sub_le_sub (q_lower_of_abs htA) (q_upper_of_abs htO)
    rw [sub_add_eq_sub_sub, sub_right_comm _ (1 / 50000), sub_sub, hPSub] at hLo1
    have hHi1 := sub_le_sub (q_upper_of_abs htA) (q_lower_of_abs htO)
    rw [sub_sub_eq_add_sub, add_assoc (g * eA + 1), add_sub_right_comm (g * eA + 1), hPSub] at hHi1
    exact ⟨((by norm_num : (835 / 1000 : ℚ) ≤ -(1642 / 10000) + 1 - (1 / 50000 + 1 / 50000)).trans
        (sub_le_sub_right (add_le_add_left hPA.1 1) _)).trans hLo1,
      hHi1.trans ((add_le_add_left (add_le_add_left hPA.2 1) _).trans (by norm_num))⟩
  exact ⟨hTA, hTO, hDiff⟩

private theorem t3_qMain_bounds {s3 dq qA qO qA' qO' tA' tO' : ℚ} (hS3 : s3 = 1 ∨ s3 = -1)
    (hU1 : |qA' - (qA + (1 / 100) * dq * tA')| ≤ 1 / 30000)
    (hU2 : |qO' - (qO + (1 / 100) * dq * tO')| ≤ 1 / 30000)
    (hQA : |qA| ≤ 13 / 1000) (hQO : |qO| ≤ 13 / 1000) (hDQ : |dq - s3 * 16| ≤ 30 / 1000)
    (hTA : 9999 / 10000 ≤ tA' ∧ tA' ≤ 180 / 100)
    (hTO : -(1 / 1000) ≤ tO' ∧ tO' ≤ 80 / 100)
    (hTDiff : 835 / 1000 ≤ tA' - tO') :
    s3 * qA' ≤ 302 / 1000 ∧ -(15 / 1000) ≤ s3 * qA' ∧
    s3 * qO' ≤ 142 / 1000 ∧ -(15 / 1000) ≤ s3 * qO' ∧
    107 / 1000 ≤ s3 * (qA' - qO') := by
  have hS3U1 := q_abs_sub_sgn hS3 hU1
  rw [mul_add, mul_assoc (1 / 100 : ℚ), mul_left_comm s3 (1 / 100), ← mul_assoc s3] at hS3U1
  have hS3U2 := q_abs_sub_sgn hS3 hU2
  rw [mul_add, mul_assoc (1 / 100 : ℚ), mul_left_comm s3 (1 / 100), ← mul_assoc s3] at hS3U2
  have hB1 := abs_le.mp (show |s3 * qA| ≤ 13 / 1000 by rw [q_abs_mul_sgn hS3]; exact hQA)
  have hB2 := abs_le.mp (show |s3 * qO| ≤ 13 / 1000 by rw [q_abs_mul_sgn hS3]; exact hQO)
  have hS3D : 1597 / 100 ≤ s3 * dq ∧ s3 * dq ≤ 1603 / 100 := by
    have h1 := q_abs_sub_sgn hS3 hDQ
    rw [← mul_assoc, q_sgn_sq hS3, one_mul] at h1
    exact ⟨(by norm_num : (1597 / 100 : ℚ) ≤ 16 - 30 / 1000).trans (q_lower_of_abs h1),
      (q_upper_of_abs h1).trans (by norm_num)⟩
  have hdNN : 0 ≤ s3 * dq := (by norm_num : (0 : ℚ) ≤ 1597 / 100).trans hS3D.1
  have hP1Hi : (1 / 100 : ℚ) * ((s3 * dq) * tA') ≤ 2886 / 10000 :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hS3D.2 hTA.2 ((by norm_num : (0 : ℚ) ≤ 9999 / 10000).trans hTA.1) (by norm_num))
      (by norm_num)).trans (by norm_num)
  have hP1Lo : (159 / 1000 : ℚ) ≤ (1 / 100) * ((s3 * dq) * tA') :=
    (by norm_num : (159 / 1000 : ℚ) ≤ (1 / 100) * ((1597 / 100) * (9999 / 10000))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hS3D.1 hTA.1 (by norm_num) hdNN) (by norm_num))
  have hP2Hi : (1 / 100 : ℚ) * ((s3 * dq) * tO') ≤ 1283 / 10000 :=
    (mul_le_mul_of_nonneg_left
      (q_mul_bounds_pos_hi (by norm_num) hS3D.1 hS3D.2 hTO.2 (by norm_num))
      (by norm_num)).trans (by norm_num)
  have hP2Lo : -(17 / 100000 : ℚ) ≤ (1 / 100) * ((s3 * dq) * tO') :=
    (by norm_num : -(17 / 100000 : ℚ) ≤ (1 / 100) * -((1603 / 100) * (1 / 1000))).trans
      (mul_le_mul_of_nonneg_left
        (q_mul_bounds_pos_lo_neg (by norm_num) hS3D.1 hS3D.2 hTO.1 (by norm_num)) (by norm_num))
  have hPDiff : (1333 / 10000 : ℚ) ≤ (1 / 100) * ((s3 * dq) * (tA' - tO')) :=
    (by norm_num : (1333 / 10000 : ℚ) ≤ (1 / 100) * ((1597 / 100) * (835 / 1000))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hS3D.1 hTDiff (by norm_num) hdNN) (by norm_num))
  have hG1 : s3 * qA' ≤ 302 / 1000 :=
    (q_upper_of_abs hS3U1).trans ((add_le_add_left (add_le_add hB1.2 hP1Hi) _).trans (by norm_num))
  have hG2 : -(15 / 1000) ≤ s3 * qA' :=
    ((by norm_num : -(15 / 1000 : ℚ) ≤ -(13 / 1000) + 159 / 1000 - 1 / 30000).trans
      (sub_le_sub_right (add_le_add hB1.1 hP1Lo) _)).trans (q_lower_of_abs hS3U1)
  have hG3 : s3 * qO' ≤ 142 / 1000 :=
    (q_upper_of_abs hS3U2).trans ((add_le_add_left (add_le_add hB2.2 hP2Hi) _).trans (by norm_num))
  have hG4 : -(15 / 1000) ≤ s3 * qO' :=
    ((by norm_num : -(15 / 1000 : ℚ) ≤ -(13 / 1000) + -(17 / 100000) - 1 / 30000).trans
      (sub_le_sub_right (add_le_add hB2.1 hP2Lo) _)).trans (q_lower_of_abs hS3U2)
  have hG5 : 107 / 1000 ≤ s3 * (qA' - qO') := by
    rw [mul_sub]
    have hSub := sub_le_sub (q_lower_of_abs hS3U1) (q_upper_of_abs hS3U2)
    rw [sub_add_eq_sub_sub, sub_right_comm _ (1 / 30000), sub_sub, add_sub_add_comm] at hSub
    have hTSub : (1333 / 10000 : ℚ) ≤
        (1 / 100) * ((s3 * dq) * tA') - (1 / 100) * ((s3 * dq) * tO') := by
      rw [← mul_sub, ← mul_sub]; exact hPDiff
    have hBSub : -(26 / 1000 : ℚ) ≤ s3 * qA - s3 * qO :=
      (by norm_num : -(26 / 1000 : ℚ) ≤ -(13 / 1000) - 13 / 1000).trans (sub_le_sub hB1.1 hB2.2)
    exact ((by norm_num : (107 / 1000 : ℚ) ≤
        -(26 / 1000) + 1333 / 10000 - (1 / 30000 + 1 / 30000)).trans
      (sub_le_sub_right (add_le_add hBSub hTSub) _)).trans hSub
  exact ⟨hG1, hG2, hG3, hG4, hG5⟩

private theorem t3_vMain_bounds {s3 rt v v' vt' : ℚ} (hS3 : s3 = 1 ∨ s3 = -1)
    (hA : |v' - (v + (1 / 100) * (rt - v) * vt')| ≤ 1 / 30000)
    (hVB : |v| ≤ 16 / 1000) (hRT : |rt - s3 * 16| ≤ 17 / 1000)
    (hTL : -(1 / 1000) ≤ vt') (hTH : vt' ≤ 2441 / 1000) :
    |v'| ≤ 409 / 1000 ∧ -(17 / 1000) ≤ s3 * v' := by
  have hS3A := q_abs_sub_sgn hS3 hA
  rw [mul_add, mul_assoc (1 / 100 : ℚ), mul_left_comm s3 (1 / 100), ← mul_assoc s3] at hS3A
  have hV := abs_le.mp (show |s3 * v| ≤ 16 / 1000 by rw [q_abs_mul_sgn hS3]; exact hVB)
  have hS3DV : 1596 / 100 ≤ s3 * (rt - v) ∧ s3 * (rt - v) ≤ 1604 / 100 := by
    have hDV : |(rt - v) - s3 * 16| ≤ 33 / 1000 := by
      rw [sub_right_comm]
      exact (abs_sub _ _).trans ((add_le_add hRT hVB).trans (by norm_num))
    have h1 := q_abs_sub_sgn hS3 hDV
    rw [← mul_assoc, q_sgn_sq hS3, one_mul] at h1
    exact ⟨(by norm_num : (1596 / 100 : ℚ) ≤ 16 - 33 / 1000).trans (q_lower_of_abs h1),
      (q_upper_of_abs h1).trans (by norm_num)⟩
  have hPVLo : -(17 / 100000 : ℚ) ≤ (1 / 100) * ((s3 * (rt - v)) * vt') :=
    (by norm_num : -(17 / 100000 : ℚ) ≤ (1 / 100) * -((1604 / 100) * (1 / 1000))).trans
      (mul_le_mul_of_nonneg_left
        (q_mul_bounds_pos_lo_neg (by norm_num) hS3DV.1 hS3DV.2 hTL (by norm_num)) (by norm_num))
  have hPVHi : (1 / 100 : ℚ) * ((s3 * (rt - v)) * vt') ≤ 392 / 1000 :=
    (mul_le_mul_of_nonneg_left
      (q_mul_bounds_pos_hi (by norm_num) hS3DV.1 hS3DV.2 hTH (by norm_num))
      (by norm_num)).trans (by norm_num)
  have hVLo : -(17 / 1000) ≤ s3 * v' :=
    ((by norm_num : -(17 / 1000 : ℚ) ≤ -(16 / 1000) + -(17 / 100000) - 1 / 30000).trans
      (sub_le_sub_right (add_le_add hV.1 hPVLo) _)).trans (q_lower_of_abs hS3A)
  have hVHi : s3 * v' ≤ 409 / 1000 :=
    (q_upper_of_abs hS3A).trans ((add_le_add_left (add_le_add hV.2 hPVHi) _).trans (by norm_num))
  exact ⟨q_abs_of_sgn_bounds hS3 hVLo hVHi (by norm_num) le_rfl, hVLo⟩

private theorem regime_t3_backups_hold
    (al3 : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions) (a2 : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (hInv30 : RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (409 / 1000) (17 / 1000) (302 / 1000) (15 / 1000) (107 / 1000) (245 / 100)
      (180 / 100) (117 / 100) al3) :
    RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100)
      (180 / 100) (117 / 100)
      (runSmdpBackups 4 al3 (v2OptionPolicy probeCfg mask3)).1 := by
  have hB34 := regime_backup_4 al3 mask3 a2 s3 hS3Or 4 (by decide) (by decide)
    (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000) (181 / 100)
    (409 / 1000) (17 / 1000) (302 / 1000) (15 / 1000) (107 / 1000)
    (245 / 100) (180 / 100) (117 / 100)
    (44 / 100) (5 / 1000) (9 / 1000) (65 / 10000) (1 / 1000) (47 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hInv30
  rw [runSmdpBackups_4_eq al3 (v2OptionPolicy probeCfg mask3) (by rw [hInv30.popEq]; decide)]
  exact regimeInv_mono hB34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem regime_t3_step_hold
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 a2 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1) (hZ2 : ZeroLatentVec z2)
    (s1 s3 : ℚ) (hS1 : s1 = 1 ∨ s1 = -1) (hS3Or : s3 = 1 ∨ s3 = -1)
    (hP3 : PrefixP3 a0 a1 z0 z1 s1 1 p3)
    (mask3 : ActionMask probeCfg.maxActions)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = s3 * 16)
    (beh2 tgt2 : UnitProb) (optTgt2 : Vector UnitProb 4) (ext2 : Vector LatentScalar 4)
    (trEv2 : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp3 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z2, a2, r3, z3, beh2, tgt2, optTgt2, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask3 z3, Vector.replicate 4 tgt2, ext2, trEv2⟩
    let p4 := (smdpLearnAndPlanCosted p3 (v2OptionPolicy probeCfg mask3) inp3).val.1
    RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100)
      (180 / 100) (117 / 100) p4 := by
  intro inp3 p4
  have hR3Abs : |numerical32 r3.value| = 16 := by
    rw [hR3, q_abs_mul_sgn hS3Or]; norm_num
  have hVB3 : |numerical32 p3.stateValue.bias.value| ≤ 16 / 1000 :=
    hP3.vB.trans (by norm_num)
  have hQB3 : ∀ a : Fin 2, |numerical32 (p3.actionValues.get a).bias.value| ≤ 13 / 1000 := fun a =>
    by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · have hS1B : |s1 * (1 / 100)| ≤ 1 / 100 := by rw [q_abs_mul_sgn hS1]; norm_num
      exact (plan_q_abs_le_of_sub hP3.qB0 hS1B).trans (by norm_num)
    · exact hP3.qB1.trans (by norm_num)
  have hTr3 : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (1 / 80) 0 (11 / 1000) (p3.transitions.get a) :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · exact transInv_mono hP3.tr0 le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num)
      · exact transInv_mono hP3.tr1 le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num)
  have hML3 := smdpModelLearn_fields p3 inp3
  let learned3 := (smdpModelLearnCosted p3 inp3).val
  let trA2 : TransitionSlice 16 := p3.transitions.get a2
  have hSmall3 : (0 : ℚ) + (16 * (1 / 16) + 1 / 1000000) * 0 + 1 / 80 ≤ 3 / 50 := by norm_num
  have hTr3U := transitionSlice_update_bounds trA2 z2 z3 r3 0 (1 / 16) 0
    (1 / 80) 0 (11 / 1000) (hTr3 a2) hSmall3 zero_le_one le_rfl (by norm_num)
    (by norm_num) zero_le_two (by norm_num) (by rw [hR3Abs]; norm_num) true (fun _ => hZ2)
  dsimp only at hTr3U
  have hPred3Abs : |numerical32 (trA2.predictCosted z2).val.reward.value| ≤ 12 / 1000 := by
    have hTP := transitionSlice_predict_bounds trA2 z2 0 (1 / 16) 0 (1 / 80) 0
      (11 / 1000) (hTr3 a2) hSmall3 (by norm_num) (by norm_num) (by norm_num)
    have h1 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 (trA2.rewardWeights.get i).value *
          numerical32 (z2.get i).value).sum = 0 :=
      list_sum16_zero_right (fun i => numerical32 (trA2.rewardWeights.get i).value) z2 hZ2
    rw [hS0, zero_add] at h1
    exact (plan_q_abs_le_of_sub h1 (hTr3 a2).rewB).trans (by norm_num)
  have hLTr3 : ∀ a : Fin 2,
      TransInv 0 (1 / 16) 0 (2 / 80) 0 (2 / 10) (learned3.transitions.get a) := fun a => by
      by_cases hEq : a = a2
      · rw [hEq]; dsimp only [learned3]; rw [hML3.1]
        have h1 := hTr3U.1; simp only [↓reduceIte, hR3Abs] at h1
        exact transInv_mono h1 le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
      · dsimp only [learned3]; rw [hML3.2.1 a hEq]
        exact transInv_mono (hTr3 a) le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
  have hLTr3A2 : 148 / 1000 ≤ s3 * numerical32 (learned3.transitions.get a2).rewardBias.value ∧
      s3 * numerical32 (learned3.transitions.get a2).rewardBias.value ≤ 18 / 100 := by
    dsimp only [learned3]; rw [hML3.1]
    have hU :
        |numerical32 (trA2.updateCosted defaultPlannerStepSize z2 z3 r3).val.rewardBias.value -
          (numerical32 trA2.rewardBias.value + (1 / 100) * (s3 * 16 -
            numerical32 (trA2.predictCosted z2).val.reward.value))| ≤ 1 / 30000 := by
      rw [← hR3]; exact hTr3U.2.2.1
    exact t3_rewBias_bounds hS3Or hU (hTr3 a2).rewB hPred3Abs
  have hLTr3Oth : |numerical32 (learned3.transitions.get (otherFin2 a2)).rewardBias.value| ≤
      15 / 1000 := by
    dsimp only [learned3]; rw [hML3.2.1 (otherFin2 a2) (otherFin2_ne a2)]
    exact (hTr3 (otherFin2 a2)).rewB.trans (by norm_num)
  have hLOpt3 : ∀ o : Fin 4, OptRewardInv (1 / 5000) (43 / 100) (1 / 5000) (181 / 100)
      (learned3.smdpOptions.get o) := by
    intro o; dsimp only [learned3]; rw [hML3.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p3.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt2.get o) beh2
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask3 z3).get o)
      z2 z3 a2 r3).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask3 z3 o]
    have hO3 : OptRewardInv (1 / 10000) (13 / 1000) (1 / 12000) (7 / 5) (p3.smdpOptions.get o) :=
      optRewardInv_mono (hP3.opt o) le_rfl (by norm_num) le_rfl le_rfl
    have hU := smdpOptionModel_update_reward_inv (p3.smdpOptions.get o)
      (p3.optionsGammaAligned o) mask3 o (optTgt2.get o) beh2 z2 z3 a2 r3 16 (1 / 10000)
      (13 / 1000) (1 / 12000) (7 / 5) 0 17 hO3 (by rw [hR3Abs])
      (fun i => by rw [hZ2 i, abs_zero]) zero_le_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact optRewardInv_mono hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let realTc3 := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
  let realRho3 := realTransitionWeight .retrace tgt2 beh2
  let realTgt3 := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
  let qRes3 := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc3
    p3.actionValues p3.actionValueTraces z2 a2 realTgt3).val
  let vRes3 := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc3
    realRho3 p3.stateValue p3.stateValueTrace z2 realTgt3).val
  have hTcB3 : 0 ≤ numerical32 realTc3.value ∧ numerical32 realTc3.value ≤ 801 / 1000 :=
    retraceWeight_default_bounds tgt2 beh2
  have hVN3 : numerical32 (p3.stateValue.eval z3).value = numerical32 p3.stateValue.bias.value :=
    linearHead_eval16_zeroWeights p3.stateValue z3 hP3.vZW
  have hRT3A := bellmanTarget_approx r3 (p3.stateValue.eval z3)
    (by rw [hR3Abs]; norm_num) (by rw [hVN3]; exact hVB3.trans (by norm_num))
  have hRT3Diff : |numerical32 realTgt3.value - s3 * 16| ≤ 17 / 1000 := by
    rw [hR3, hVN3] at hRT3A
    have hId : numerical32 realTgt3.value - s3 * 16 =
        (numerical32 realTgt3.value -
          (s3 * 16 + (127 / 128) * numerical32 p3.stateValue.bias.value)) +
        (127 / 128) * numerical32 p3.stateValue.bias.value := by
      rw [sub_add_eq_sub_sub, sub_add_cancel]
    rw [hId]
    have h127 : |(127 / 128 : ℚ) * numerical32 p3.stateValue.bias.value| ≤
        (127 / 128) * (16 / 1000) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hVB3 (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hRT3A h127).trans (by norm_num))
  have hRT3Abs : |numerical32 realTgt3.value| ≤ 1602 / 100 := by
    have hS316 : |s3 * 16| ≤ 16 := by rw [q_abs_mul_sgn hS3Or]; norm_num
    exact (plan_q_abs_le_of_sub hRT3Diff hS316).trans (by norm_num)
  have hQTB3A : ∀ a : Fin 2, |numerical32 (p3.actionValueTraces.get a).bias.value| ≤ 1 := fun a =>
    by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact (plan_q_abs_le_of_sub hP3.qTB0
        (by norm_num : |(127 / 128 : ℚ) * (4 / 5)| ≤ 795 / 1000)).trans (by norm_num)
    · rw [hP3.qTB1, abs_one]
  have hQU3 := updateRealActionValues_bounds realTc3 p3.actionValues p3.actionValueTraces z2 a2
    realTgt3 0 1 0 1 (1602 / 100)
    (fun a => headZeroWeights_abs_zero (hP3.qZW a))
    (fun a => (hQB3 a).trans (by norm_num))
    (fun a => traceZeroWeights_abs_zero (hP3.qTZ a)) hQTB3A hRT3Abs
    zero_le_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hVU3 := updateRealStateValue_bounds realTc3 realRho3 p3.stateValue p3.stateValueTrace z2
    realTgt3 0 1 0 (9 / 5 + 1 / 1000) (1602 / 100) hTcB3.2
    (headZeroWeights_abs_zero hP3.vZW) (hVB3.trans (by norm_num))
    (traceZeroWeights_abs_zero hP3.vTZ) hP3.vTBLo hP3.vTBHi
    (by norm_num) hRT3Abs zero_le_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hQU3 hVU3
  have hQPred3 : numerical32 ((p3.actionValues.get a2).eval z2).value =
      numerical32 (p3.actionValues.get a2).bias.value := hQU3.2.2.2.2.2.2.2.2.2 (hP3.qZW a2)
  have hVPred3 : numerical32 (p3.stateValue.eval z2).value = numerical32 p3.stateValue.bias.value :=
    hVU3.2.2.2.2.2.2.2 hP3.vZW
  let deltaQ3 := numerical32 realTgt3.value - numerical32 (p3.actionValues.get a2).bias.value
  have hDQ3 : |deltaQ3 - s3 * 16| ≤ 30 / 1000 := by
    have hId : deltaQ3 - s3 * 16 =
        (numerical32 realTgt3.value - s3 * 16) -
          numerical32 (p3.actionValues.get a2).bias.value := sub_right_comm _ _ _
    rw [hId]
    exact (abs_sub _ _).trans ((add_le_add hRT3Diff (hQB3 a2)).trans (by norm_num))
  have hE3Bounds : ∀ a : Fin 2,
      7935 / 10000 ≤ numerical32 (p3.actionValueTraces.get a).bias.value ∧
      numerical32 (p3.actionValueTraces.get a).bias.value ≤ 1 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact ⟨(by norm_num : (7935 / 10000 : ℚ) ≤ (127 / 128) * (4 / 5) - 1 / 5000).trans
          (q_lower_of_abs hP3.qTB0),
        (q_upper_of_abs hP3.qTB0).trans (by norm_num)⟩
    · rw [hP3.qTB1]; exact ⟨by norm_num, le_rfl⟩
  have hGTc3 : 0 ≤ (127 / 128) * numerical32 realTc3.value ∧
      (127 / 128) * numerical32 realTc3.value ≤ 795 / 1000 :=
    ⟨mul_nonneg (by norm_num) hTcB3.1,
     (mul_le_mul_of_nonneg_left hTcB3.2 (by norm_num)).trans (by norm_num)⟩
  have hQUB3 : ∀ a : Fin 2, |numerical32 (qRes3.2.get a).bias.value -
      ((127 / 128) * numerical32 realTc3.value *
        numerical32 (p3.actionValueTraces.get a).bias.value +
        if a = a2 then 1 else 0)| ≤ 1 / 50000 := hQU3.1
  have hT3 := t3_qTrace_bounds hGTc3.1 hGTc3.2 (hE3Bounds a2) (hE3Bounds (otherFin2 a2))
    (by have h := hQUB3 a2; simp only [↓reduceIte] at h; exact h)
    (by have h := hQUB3 (otherFin2 a2)
        simp only [otherFin2_ne a2, ↓reduceIte, add_zero] at h; exact h)
  have hQ3Main := t3_qMain_bounds hS3Or
    (by
      have h1 : |numerical32 (qRes3.1.get a2).bias.value -
          (numerical32 (p3.actionValues.get a2).bias.value +
            (1 / 100) * (numerical32 realTgt3.value -
              numerical32 ((p3.actionValues.get a2).eval z2).value) *
              numerical32 (qRes3.2.get a2).bias.value)| ≤ 1 / 30000 := hQU3.2.2.2.2.2.1 a2
      rw [hQPred3] at h1; exact h1)
    (by
      have h1 : |numerical32 (qRes3.1.get (otherFin2 a2)).bias.value -
          (numerical32 (p3.actionValues.get (otherFin2 a2)).bias.value +
            (1 / 100) * (numerical32 realTgt3.value -
              numerical32 ((p3.actionValues.get a2).eval z2).value) *
              numerical32 (qRes3.2.get (otherFin2 a2)).bias.value)| ≤ 1 / 30000 :=
        hQU3.2.2.2.2.2.1 (otherFin2 a2)
      rw [hQPred3] at h1; exact h1)
    (hQB3 a2) (hQB3 (otherFin2 a2)) hDQ3 hT3.1 hT3.2.1 hT3.2.2.1
  have hVT2441 : numerical32 vRes3.2.bias.value ≤ 2441 / 1000 := hVU3.1.2.trans (by norm_num)
  have hV3Main := t3_vMain_bounds hS3Or
    (by
      have h1 : |numerical32 vRes3.1.bias.value - (numerical32 p3.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt3.value - numerical32 (p3.stateValue.eval z2).value) *
            numerical32 vRes3.2.bias.value)| ≤ 1 / 30000 := hVU3.2.2.2.1
      rw [hVPred3] at h1; exact h1)
    hVB3 hRT3Diff hVU3.1.1 hVT2441
  have hPush3 := querySet_push_eq p3.queries probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩
    (by rw [hP3.pop]; decide)
  let al3 : SmdpPlannerState probeCfg.plannerConfig :=
    { learned3 with
      queries := learned3.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩
      stateValue := vRes3.1
      stateValueTrace := vRes3.2
      actionValues := qRes3.1
      actionValueTraces := qRes3.2 }
  have hAL3Q : al3.queries =
      p3.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩) hML3.2.2.2.1
  have hAL3Pop : al3.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hAL3Q).trans (hPush3.1.trans (by rw [hP3.pop]))
  have hAL3Ent :
      ∀ k : Fin 16, k.val < 4 → ZeroLatentVec (al3.queries.entries.get k).latent := by
    intro k hk
    match hkv : k.val with
    | 0 =>
      have hE : al3.queries.entries.get k = ⟨z0, a0⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((hPush3.2.2.2.2 k (by rw [hP3.pop, hkv]; decide)).trans
            ((congrArg (fun idx => p3.queries.entries.get idx) (Fin.ext hkv)).trans hP3.e0))
      rw [hE]; exact hZ0
    | 1 =>
      have hE : al3.queries.entries.get k = ⟨z0, a0⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((hPush3.2.2.2.2 k (by rw [hP3.pop, hkv]; decide)).trans
            ((congrArg (fun idx => p3.queries.entries.get idx) (Fin.ext hkv)).trans hP3.e1))
      rw [hE]; exact hZ0
    | 2 =>
      have hE : al3.queries.entries.get k = ⟨z1, a1⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((hPush3.2.2.2.2 k (by rw [hP3.pop, hkv]; decide)).trans
            ((congrArg (fun idx => p3.queries.entries.get idx) (Fin.ext hkv)).trans hP3.e2))
      rw [hE]; exact hZ1
    | 3 =>
      have hK3 : k.val = p3.queries.populatedCount := hkv.trans hP3.pop.symm
      have hE : al3.queries.entries.get k = ⟨z2, a2⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((congrArg (fun idx => (p3.queries.push probeCfg.plannerConfig.queryCapacityPos
            ⟨z2, a2⟩).entries.get idx) (Fin.ext hK3)).trans hPush3.2.2.2.1)
      rw [hE]; exact hZ2
    | n + 4 =>
      rw [hkv] at hk
      exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 4 n))
  have hQTZ3 : ∀ a : Fin 2, TraceZeroWeights (qRes3.2.get a) := fun a i =>
    hQU3.2.2.2.1 a i (hP3.qTZ a i) (Or.inr (hZ2 i))
  have hVTZ3 : TraceZeroWeights vRes3.2 := fun i => hVU3.2.2.1 i (hP3.vTZ i) (hZ2 i)
  have hInv30 : RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (409 / 1000) (17 / 1000) (302 / 1000) (15 / 1000) (107 / 1000) (245 / 100)
      (180 / 100) (117 / 100) al3 :=
    ⟨hAL3Pop, hAL3Ent, hLTr3, hLTr3A2.1, hLTr3A2.2, hLTr3Oth, hLOpt3,
     fun i => (hVU3.2.2.2.2.2.1 i (hVTZ3 i)).trans (hP3.vZW i), hVTZ3,
     hV3Main.1, hV3Main.2, hVU3.1.1, hVT2441.trans (by norm_num),
     fun a i => (hQU3.2.2.2.2.2.2.2.1 a i (hQTZ3 a i)).trans (hP3.qZW a i), hQTZ3,
     hQ3Main.1, hQ3Main.2.1, hQ3Main.2.2.1.trans (by norm_num),
     hQ3Main.2.2.2.1, hQ3Main.2.2.2.2,
     fun a => by rcases fin2_eq_or_eq_other a2 a with rfl | rfl
                 · exact (by norm_num : -(1 / 1000 : ℚ) ≤ 9999 / 10000).trans hT3.1.1
                 · exact hT3.2.1.1,
     fun a => by rcases fin2_eq_or_eq_other a2 a with rfl | rfl
                 · exact hT3.1.2
                 · exact hT3.2.1.2.trans (by norm_num),
     abs_le.mpr ⟨(by norm_num : -(117 / 100 : ℚ) ≤ 835 / 1000).trans hT3.2.2.1, hT3.2.2.2⟩⟩
  have hp4Eq : p4 = (runSmdpBackupsCosted 4 al3 (v2OptionPolicy probeCfg mask3)).val.1 := by
    have hF := smdpLearnAndPlan_fields p3 (v2OptionPolicy probeCfg mask3) inp3
    dsimp only at hF
    rw [hML3.2.2.2.2.1, hML3.2.2.2.2.2.1, hML3.2.2.2.2.2.2.1, hML3.2.2.2.2.2.2.2.1] at hF
    exact hF
  rw [hp4Eq]
  exact regime_t3_backups_hold al3 mask3 a2 s3 hS3Or hInv30

theorem regime_t4_step_hold
    (p4 : SmdpPlannerState probeCfg.plannerConfig)
    (a2 a3 : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (z3 z4 : LatentVec 16) (hZ3 : ZeroLatentVec z3)
    (mask4 : ActionMask probeCfg.maxActions) (r4 : ModelReward) (hR4 : numerical32 r4.value = 0)
    (beh3 tgt3 : UnitProb) (optTgt3 : Vector UnitProb 4) (ext3 : Vector LatentScalar 4)
    (trEv3 : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (hInv4 : RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100)
      (180 / 100) (117 / 100) p4) :
    let inp4 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z3, a3, r4, z4, beh3, tgt3, optTgt3, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask4 z4, Vector.replicate 4 tgt3, ext3, trEv3⟩
    RegimeInv a2 s3 5 (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000)
      (212 / 100) (450 / 1000) (92 / 1000) (365 / 1000) (35 / 1000) (59 / 1000) (297 / 100)
      (245 / 100) (194 / 100)
      (smdpLearnAndPlanCosted p4 (v2OptionPolicy probeCfg mask4) inp4).val.1 := by
  intro inp4
  have hStep4 := regime_zeroReward_step p4 a2 a3 s3 hS3Or z3 z4 hZ3 mask4 r4 hR4 beh3 tgt3
    optTgt3 ext3 trEv3 4 (by decide)
    (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000) (181 / 100)
    (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100) (180 / 100)
    (117 / 100)
    (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000) (212 / 100)
    (430 / 1000) (54 / 1000) (339 / 1000) (30 / 1000) (79 / 1000) (297 / 100) (245 / 100)
    (194 / 100)
    (48 / 100) (5 / 1000) (95 / 10000) (65 / 10000) (12 / 10000) (5 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hInv4
  exact regimeInv_mono hStep4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AcornVerif.V2.AgentV2CapacityRegimeShiftPlan
