module

public import AcornVerif.V2.AgentV2SensitivityColdSteps

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdStart

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOperations
open AcornVerif.V2.AgentV2Sensitivity
open AcornVerif.V2.AgentV2SensitivityColdFloat AcornVerif.V2.AgentV2SensitivityColdCtrl
open AcornVerif.V2.AgentV2SensitivityColdSteps

private theorem lt4_of_le6 {n : Nat} (h6 : 6 ≤ n) : 4 < n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 4)) h6

private theorem lt5_of_le6 {n : Nat} (h6 : 6 ≤ n) : 5 < n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) h6

private theorem maskPair45_mem {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat)
    (a : Fin maxActions.word.toNat) :
    (maskPair45 h6).allowed[a] = true ↔ a.val = 4 ∨ a.val = 5 := by
  change (Vector.ofFn (fun x : Fin maxActions.word.toNat =>
    x.val == 4 || x.val == 5))[a.val]'a.isLt = true ↔ _
  rw [Vector.getElem_ofFn, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

private theorem predictAll_get_eq {sarsaCfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig}
    {n : Nat} {m : Word.Count} (ctrl : Acorn.RealSwiftTd.RealSwiftSarsaState sarsaCfg n m)
    (feats : Vector Binary32 n) (a : Fin m.word.toNat) :
    (ctrl.predictAllCosted feats).val.get a =
      ((ctrl.heads.get a).predictCosted feats).val := by
  unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
  rw [CostedWith.mapVector_val]
  exact Vector.getElem_map _ a.isLt

private theorem half_add_zero_of_zero {x : Binary32} (hF : x.Finite) (hN : numerical32 x = 0) :
    Conversion.narrow (half64.mul ((Conversion.widen x).add (Conversion.widen Binary32.zero))) =
      Binary32.zero := by
  rcases b32_zero_or_negZero x hF hN with rfl | rfl <;> rfl

private theorem q_neg_one_ne_one : (-1 : ℚ) ≠ 1 := by decide +kernel

private theorem neg_mul_ge_to_le {a x : ℚ} (h : a ≤ -1 * x) : x ≤ -a := by
  rw [neg_one_mul] at h
  exact le_neg.mp h

private theorem bool_eq_false_of_not_eq_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

private theorem filter_finRange_eq_pair45 : ∀ (d : Nat) (p : Fin (6 + d) → Bool),
    (∀ a, p a = true ↔ a.val = 4 ∨ a.val = 5) →
    (List.finRange (6 + d)).filter p =
      [⟨4, Nat.lt_add_right d (Nat.lt_succ_of_lt (Nat.lt_succ_self 4))⟩,
       ⟨5, Nat.lt_add_right d (Nat.lt_succ_self 5)⟩]
  | 0, p, hp => by
    have hF : ∀ (a : Fin 6), a.val ≠ 4 → a.val ≠ 5 → p a = false := fun a h4 h5 =>
      bool_eq_false_of_not_eq_true fun ht => ((hp a).mp ht).elim h4 h5
    have h0 : p ⟨0, Nat.zero_lt_succ 5⟩ = false := hF _ (by decide) (by decide)
    have h1 : p ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩ = false := hF _ (by decide) (by decide)
    have h2 : p ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩ = false :=
      hF _ (by decide) (by decide)
    have h3 : p ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩ =
      false := hF _ (by decide) (by decide)
    have h4 : p ⟨4, Nat.lt_succ_of_lt (Nat.lt_succ_self 4)⟩ = true := (hp _).mpr (Or.inl rfl)
    have h5 : p ⟨5, Nat.lt_succ_self 5⟩ = true := (hp _).mpr (Or.inr rfl)
    change ([⟨0, Nat.zero_lt_succ 5⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩,
      ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩,
      ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩,
      ⟨4, Nat.lt_succ_of_lt (Nat.lt_succ_self 4)⟩, ⟨5, Nat.lt_succ_self 5⟩] : List (Fin 6)).filter p
      = [⟨4, Nat.lt_succ_of_lt (Nat.lt_succ_self 4)⟩, ⟨5, Nat.lt_succ_self 5⟩]
    rw [List.filter_cons, h0, List.filter_cons, h1, List.filter_cons, h2, List.filter_cons, h3,
      List.filter_cons, h4, List.filter_cons, h5, List.filter_nil]
    rfl
  | d + 1, p, hp => by
    change (List.finRange ((6 + d) + 1)).filter p = _
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    have hIH := filter_finRange_eq_pair45 d (p ∘ Fin.castSucc) (fun a => hp a.castSucc)
    have hLast : p (Fin.last (6 + d)) = false := by
      apply bool_eq_false_of_not_eq_true
      intro ht
      rcases (hp (Fin.last (6 + d))).mp ht with h4 | h5
      · change 6 + d = 4 at h4
        have hLe : 6 ≤ 4 := h4 ▸ Nat.le_add_right 6 d
        exact (by decide : ¬ (6 ≤ 4)) hLe
      · change 6 + d = 5 at h5
        have hLe : 6 ≤ 5 := h5 ▸ Nat.le_add_right 6 d
        exact (by decide : ¬ (6 ≤ 5)) hLe
    rw [hIH, List.filter_cons, hLast, List.filter_nil]
    rfl

private theorem legalActions_maskPair45 {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat) :
    Acorn.RealSwiftTd.legalActions (maskPair45 h6) = [⟨4, lt4_of_le6 h6⟩, ⟨5, lt5_of_le6 h6⟩] := by
  rw [Acorn.RealSwiftTd.legalActions_def]
  have hAux : ∀ (n : Nat) (h6' : 6 ≤ n) (p : Fin n → Bool),
      (∀ a, p a = true ↔ a.val = 4 ∨ a.val = 5) →
      (List.finRange n).filter p = [⟨4, lt4_of_le6 h6'⟩, ⟨5, lt5_of_le6 h6'⟩] := by
    intro n h6' p hp
    rcases Nat.exists_eq_add_of_le h6' with ⟨d, rfl⟩
    exact filter_finRange_eq_pair45 d p hp
  exact hAux maxActions.word.toNat h6 (fun a => (maskPair45 h6).allowed[a]) (maskPair45_mem h6)

private theorem maskedCandidates_zero_pair45 {maxActions : Word.Count}
    (h6 : 6 ≤ maxActions.word.toNat)
    (vals : Vector Binary32 maxActions.word.toNat)
    (h4 : vals.get ⟨4, lt4_of_le6 h6⟩ = Binary32.zero)
    (h5 : vals.get ⟨5, lt5_of_le6 h6⟩ = Binary32.zero) :
    (Acorn.RealSwiftTd.maskedCandidatesCosted vals
      [⟨4, lt4_of_le6 h6⟩, ⟨5, lt5_of_le6 h6⟩]).val =
      [⟨4, lt4_of_le6 h6⟩, ⟨5, lt5_of_le6 h6⟩] := by
  unfold Acorn.RealSwiftTd.maskedCandidatesCosted Acorn.RealSwiftTd.maskedBestCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val,
    CostedWith.filter_val, Acorn.RealSwiftTd.firstOfLegal, List.foldl_cons, List.foldl_nil,
    List.filter_cons, List.filter_nil, h4, h5]
  rfl

private theorem foldl_rng_pad_fst {n : Nat} (maxActions : Word.Count) :
    ∀ (xs : List Nat) (p : Fin n × Rng.Xoshiro256),
      (xs.foldl (fun acc _ => (acc.1, (acc.2.nextBelow maxActions).2)) p).1 = p.1
  | [], _ => rfl
  | _ :: rest, _ => foldl_rng_pad_fst maxActions rest _

private theorem coldStart_query_same (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (reward : Binary32)
    (signals : Vector Binary32 w.iface.signalCount)
    (sPos sNeg : WireState w)
    (hPosRtu : RtuZeroHidden sPos.rtuState) (hPosTrk : TrunkZeroBias sPos.trunk)
    (hPosCtrl : ColdStartCtrlInv w sPos.control)
    (hPosAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      sPos.planner.actionValues.get a = LinearHead.initial 16)
    (hNegRtu : RtuZeroHidden sNeg.rtuState) (hNegTrk : TrunkZeroBias sNeg.trunk)
    (hNegCtrl : ColdStartCtrlInv w sNeg.control)
    (hNegAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      sNeg.planner.actionValues.get a = LinearHead.initial 16)
    (hRngEq : sPos.controlRng = sNeg.controlRng) :
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    (v2WireFactory.step w sPos pQuery).1 = (v2WireFactory.step w sNeg pQuery).1 := by
  intro pQuery
  let cfg := AgentConfig.forWire w
  let obs := emptyObs w.iface.maxTokens w.iface.maxScalars
  let mask := maskPair45 hAct6
  have hP := choose_actionBonus_and_blend_eq cfg sPos obs reward mask signals
  have hN := choose_actionBonus_and_blend_eq cfg sNeg obs reward mask signals
  have hFwdP := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    cfg rfl sPos hPosRtu hPosTrk obs rfl
  have hFwdN := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    cfg rfl sNeg hNegRtu hNegTrk obs rfl
  have hPAct : (v2WireFactory.step w sPos pQuery).1 =
      (step cfg sPos obs reward mask signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  have hNAct : (v2WireFactory.step w sNeg pQuery).1 =
      (step cfg sNeg obs reward mask signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  rw [hPAct, hNAct, hP.2.2, hN.2.2]
  have hZeroOn45 : ∀ (st : WireState w),
      (encodeAndForwardCosted cfg st obs).val.zLatent = Vector.replicate 16 zeroLatent →
      (encodeAndForwardCosted cfg st obs).val.controlFeats = zeroBiasFeatures cfg →
      (∀ a : Fin cfg.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
        ((st.control.heads.get a).predictCosted (zeroBiasFeatures cfg)).val.Finite ∧
        numerical32 ((st.control.heads.get a).predictCosted (zeroBiasFeatures cfg)).val = 0 ∧
        st.planner.actionValues.get a = LinearHead.initial 16) →
      ∀ a : Fin cfg.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
        (blendActionValuesCosted
          (st.control.predictAllCosted (encodeAndForwardCosted cfg st obs).val.controlFeats).val
          (plannerActionValuesCosted cfg st.planner
            (encodeAndForwardCosted cfg st obs).val.zLatent).val
          (defaultActionBonusCosted cfg st.planner
            (encodeAndForwardCosted cfg st obs).val.zLatent mask).val).val.get a =
          Binary32.zero := by
    intro st hZ hCF hU a ha
    have hGa := (choose_actionBonus_and_blend_eq cfg st obs reward mask signals).2.1 a
    have hPl0 : (plannerActionValuesCosted cfg st.planner
        (encodeAndForwardCosted cfg st obs).val.zLatent).val.get a = Binary32.zero := by
      rw [hZ]
      exact (plannerActionValues_get cfg st.planner (Vector.replicate 16 zeroLatent) a).trans
        ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
          (hU a ha).2.2).trans initialLinearHead16_eval_zero)
    have hSG : (st.control.predictAllCosted
        (encodeAndForwardCosted cfg st obs).val.controlFeats).val.get a =
        ((st.control.heads.get a).predictCosted (zeroBiasFeatures cfg)).val := by
      rw [hCF]; exact predictAll_get_eq st.control (zeroBiasFeatures cfg) a
    have hRhs : Conversion.narrow (half64.mul
        ((Conversion.widen ((st.control.predictAllCosted
          (encodeAndForwardCosted cfg st obs).val.controlFeats).val.get a)).add
        (Conversion.widen ((plannerActionValuesCosted cfg st.planner
          (encodeAndForwardCosted cfg st obs).val.zLatent).val.get a)))) =
        Binary32.zero := by
      rw [hSG, hPl0]
      exact half_add_zero_of_zero (hU a ha).1 (hU a ha).2.1
    exact hGa.trans hRhs
  have hNe0Of45 : ∀ {a : Fin cfg.maxActions.word.toNat}, a.val = 4 ∨ a.val = 5 → a.val ≠ 0 := by
    intro a ha
    rcases ha with h4 | h5
    · rw [h4]; exact Nat.succ_ne_zero 3
    · rw [h5]; exact Nat.succ_ne_zero 4
  have hP0 := hZeroOn45 sPos hFwdP.1 hFwdP.2.1 (fun a ha =>
    let hS := sarsa_predict_of_zeroSlots cfg _ (hPosCtrl.2.1 a (hNe0Of45 ha))
    ⟨hS.1, hS.2, hPosAV a (hNe0Of45 ha)⟩)
  have hN0 := hZeroOn45 sNeg hFwdN.1 hFwdN.2.1 (fun a ha =>
    let hS := sarsa_predict_of_zeroSlots cfg _ (hNegCtrl.2.1 a (hNe0Of45 ha))
    ⟨hS.1, hS.2, hNegAV a (hNe0Of45 ha)⟩)
  have hSelEq : ∀ (v1 v2 : Vector Binary32 w.iface.maxActions.word.toNat),
      v1.get ⟨4, lt4_of_le6 hAct6⟩ = Binary32.zero →
      v1.get ⟨5, lt5_of_le6 hAct6⟩ = Binary32.zero →
      v2.get ⟨4, lt4_of_le6 hAct6⟩ = Binary32.zero →
      v2.get ⟨5, lt5_of_le6 hAct6⟩ = Binary32.zero →
      (Acorn.RealSwiftTd.selectMaskedAction v1 mask sPos.control.epsilon
        cfg.sarsaCfg.targetEpsilon sPos.controlRng.val).1.action =
      (Acorn.RealSwiftTd.selectMaskedAction v2 mask sNeg.control.epsilon
        cfg.sarsaCfg.targetEpsilon sNeg.controlRng.val).1.action := by
    intro v1 v2 h14 h15 h24 h25
    have hEpsE : sPos.control.epsilon = sNeg.control.epsilon :=
      hPosCtrl.1.trans hNegCtrl.1.symm
    have hRngV : sPos.controlRng.val = sNeg.controlRng.val := congrArg Subtype.val hRngEq
    rw [hEpsE, hRngV]
    unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
      CostedWith.range_val, CostedWith.foldl_val]
    change ((List.range _).foldl _ (Acorn.RealSwiftTd.reservoir
      (if _ then Acorn.RealSwiftTd.legalActions mask
        else (Acorn.RealSwiftTd.maskedCandidatesCosted v1
          (Acorn.RealSwiftTd.legalActions mask)).val) _ _ _)).1 =
      ((List.range _).foldl _ (Acorn.RealSwiftTd.reservoir
        (if _ then Acorn.RealSwiftTd.legalActions mask
          else (Acorn.RealSwiftTd.maskedCandidatesCosted v2
            (Acorn.RealSwiftTd.legalActions mask)).val) _ _ _)).1
    rw [legalActions_maskPair45 hAct6, maskedCandidates_zero_pair45 hAct6 v1 h14 h15,
      maskedCandidates_zero_pair45 hAct6 v2 h24 h25,
      foldl_rng_pad_fst w.iface.maxActions, foldl_rng_pad_fst w.iface.maxActions]
  exact hSelEq _ _
    (hP0 ⟨4, lt4_of_le6 hAct6⟩ (Or.inl rfl)) (hP0 ⟨5, lt5_of_le6 hAct6⟩ (Or.inr rfl))
    (hN0 ⟨4, lt4_of_le6 hAct6⟩ (Or.inl rfl)) (hN0 ⟨5, lt5_of_le6 hAct6⟩ (Or.inr rfl))

private theorem v2WireStep_action_idle_invariant (w : WireInterface) (st : WireState w)
    (p : PolyPercept w.iface) :
    let sIdle : WireState w :=
      { st with planner := { st.planner with track := .idle, trackValid := trivial } }
    (v2WireFactory.step w st p).1 = (v2WireFactory.step w sIdle p).1 := by
  intro sIdle
  have hEq : sIdle = { st with
      planner := { st.planner with
        track := .idle, trackValid := trivial, optionValues := st.planner.optionValues } } := rfl
  rw [v2WireFactory_step_eq, v2WireStep_eq_step, v2WireFactory_step_eq, v2WireStep_eq_step, hEq]
  exact (choose_step_action_track_invariant (AgentConfig.forWire w) st p.obs
    p.reward p.available p.signals .idle trivial st.planner.optionValues).symm

theorem coldStart_optionValues_no_oddStep_hijack (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
    (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount) :
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let pPos : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.one, signals⟩
    let pNeg : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.one.negate, signals⟩
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
    let s2Pos := (v2WireFactory.step w (v2WireFactory.step w s0 pPos).2 pPos).2
    let s2Neg := (v2WireFactory.step w (v2WireFactory.step w s0 pNeg).2 pNeg).2
    let sIdlePos : WireState w :=
      { s2Pos with planner := { s2Pos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState w :=
      { s2Neg with planner := { s2Neg.planner with track := .idle, trackValid := trivial } }
    (∃ optPos : Fin 4, s2Pos.planner.track = .executing optPos.val ∧
      (1 / 65536 : ℚ) ≤ numerical32
        ((s2Pos.planner.optionValues.get optPos).eval (Vector.replicate 16 zeroLatent)).value) ∧
    (∃ optNeg : Fin 4, s2Neg.planner.track = .executing optNeg.val ∧
      numerical32
        ((s2Neg.planner.optionValues.get optNeg).eval (Vector.replicate 16 zeroLatent)).value ≤
        -(1 / 65536 : ℚ)) ∧
    s2Pos.controlRng = s2Neg.controlRng ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
      numerical32 ((s2Pos.control.heads.get a).predictCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
      numerical32 ((s2Neg.control.heads.get a).predictCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
      s2Pos.planner.actionValues.get a = LinearHead.initial 16 ∧
      s2Neg.planner.actionValues.get a = LinearHead.initial 16) ∧
    (v2WireFactory.step w s2Pos pQuery).1 = (v2WireFactory.step w s2Neg pQuery).1 ∧
    (v2WireFactory.step w s2Pos pQuery).1 = (v2WireFactory.step w sIdlePos pQuery).1 ∧
    (v2WireFactory.step w s2Neg pQuery).1 = (v2WireFactory.step w sIdleNeg pQuery).1 := by
  intro p0 pPos pNeg pQuery s0 s2Pos s2Neg sIdlePos sIdleNeg
  have hPos := coldStart_step2_inv w seed 1 (Or.inl rfl) signals
  have hNeg := coldStart_step2_inv w seed (-1) (Or.inr rfl) signals
  rw [ite_eq_left rfl] at hPos
  rw [ite_eq_right q_neg_one_ne_one] at hNeg
  rcases hPos with ⟨hPosRtu, hPosTrk, hPosCtrl, hPosOpt, hPosAV, ⟨optPos, hPosExec⟩, hPosRng⟩
  rcases hNeg with ⟨hNegRtu, hNegTrk, hNegCtrl, hNegOpt, hNegAV, ⟨optNeg, hNegExec⟩, hNegRng⟩
  have hRngEq : s2Pos.controlRng = s2Neg.controlRng := Subtype.ext (hPosRng.trans hNegRng.symm)
  have hSame := coldStart_query_same w hAct6 reward signals s2Pos s2Neg
    hPosRtu hPosTrk hPosCtrl hPosAV hNegRtu hNegTrk hNegCtrl hNegAV hRngEq
  have hPosEv : (1 / 65536 : ℚ) ≤ numerical32 ((s2Pos.planner.optionValues.get optPos).eval
      (Vector.replicate 16 zeroLatent)).value := by
    have hEv := linearHead_eval_zero_num (s2Pos.planner.optionValues.get optPos)
    have h1 := (hPosOpt optPos).1
    rw [one_mul] at h1
    exact hEv.symm ▸ h1
  have hNegEv : numerical32 ((s2Neg.planner.optionValues.get optNeg).eval
      (Vector.replicate 16 zeroLatent)).value ≤ -(1 / 65536 : ℚ) := by
    have hEv := linearHead_eval_zero_num (s2Neg.planner.optionValues.get optNeg)
    exact hEv.symm ▸ neg_mul_ge_to_le (hNegOpt optNeg).1
  have hPosIdle : (v2WireFactory.step w s2Pos pQuery).1 =
      (v2WireFactory.step w sIdlePos pQuery).1 :=
    v2WireStep_action_idle_invariant w s2Pos pQuery
  have hNegIdle : (v2WireFactory.step w s2Neg pQuery).1 =
      (v2WireFactory.step w sIdleNeg pQuery).1 :=
    v2WireStep_action_idle_invariant w s2Neg pQuery
  refine ⟨⟨optPos, hPosExec, hPosEv⟩, ⟨optNeg, hNegExec, hNegEv⟩, hRngEq,
    fun a ha => ?_, hSame, hPosIdle, hNegIdle⟩
  have hNe0 : a.val ≠ 0 := by
    rcases ha with h4 | h5
    · rw [h4]; exact Nat.succ_ne_zero 3
    · rw [h5]; exact Nat.succ_ne_zero 4
  exact ⟨(sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hPosCtrl.2.1 a hNe0)).2,
    (sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hNegCtrl.2.1 a hNe0)).2,
    hPosAV a hNe0, hNegAV a hNe0⟩

def sixActionInterface : PolyInterface := ⟨⟨6, by decide⟩, 0, 0, 0⟩

def sixActionWireInterface : WireInterface :=
  ⟨sixActionInterface, by decide, by decide, by decide, by decide⟩

theorem coldStart_sixAction_no_hijack_witness (reward : Binary32) :
    let p0 : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.zero, #v[]⟩
    let pPos : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.one, #v[]⟩
    let pNeg : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.one.negate, #v[]⟩
    let pQuery : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskPair45 (by decide), reward, #v[]⟩
    let s0 := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.init sixActionWireInterface 0) p0).2
    let s2Pos := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.step sixActionWireInterface s0 pPos).2 pPos).2
    let s2Neg := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.step sixActionWireInterface s0 pNeg).2 pNeg).2
    let sIdlePos : WireState sixActionWireInterface :=
      { s2Pos with planner := { s2Pos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState sixActionWireInterface :=
      { s2Neg with planner := { s2Neg.planner with track := .idle, trackValid := trivial } }
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1 =
      (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1 ∧
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1 =
      (v2WireFactory.step sixActionWireInterface sIdlePos pQuery).1 ∧
    (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1 =
      (v2WireFactory.step sixActionWireInterface sIdleNeg pQuery).1 := by
  have h := coldStart_optionValues_no_oddStep_hijack sixActionWireInterface (by decide) 0
    reward #v[]
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end AcornVerif.V2.AgentV2SensitivityColdStart
