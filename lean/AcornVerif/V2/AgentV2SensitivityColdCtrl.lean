module

public import AcornVerif.V2.AgentV2Sensitivity
public import AcornVerif.V2.AgentV2SensitivityColdFloat

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdCtrl

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2SensitivityColdFloat


def maskOnly0 {maxActions : Word.Count} : ActionMask maxActions where
  allowed := Vector.ofFn fun a : Fin maxActions.word.toNat => a.val == 0
  nonempty := ⟨⟨0, maxActions.positive⟩, by
    change (Vector.ofFn fun a : Fin maxActions.word.toNat => a.val == 0)[0]'maxActions.positive =
      true
    rw [Vector.getElem_ofFn]; rfl⟩
def maskPair45 {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat) :
    ActionMask maxActions where
  allowed := Vector.ofFn fun a : Fin maxActions.word.toNat => a.val == 4 || a.val == 5
  nonempty := ⟨⟨4, by omega⟩, by
    change (Vector.ofFn fun a : Fin maxActions.word.toNat =>
      a.val == 4 || a.val == 5)[4]'(by omega) = true
    rw [Vector.getElem_ofFn]; rfl⟩
def advanceRngSingleton (maxActions : Word.Count) (rng : Rng.Xoshiro256) : Rng.Xoshiro256 :=
  let c := (rng.nextF64.2.nextBelow (Word.Count.ofWord (0 + 1))).2
  (List.range (maxActions.word.toNat - 1)).foldl (fun r _ => (r.nextBelow maxActions).2) c
def coldStartStep3Rng (maxActions : Word.Count) (seed : UInt64) : Rng.Xoshiro256 :=
  advanceRngSingleton maxActions
    (advanceRngSingleton maxActions
      (advanceRngSingleton maxActions (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt))))
private theorem reservoir_mem_of_nonempty {actions : Nat}
    (pending : List (Fin actions)) (hNe : pending ≠ []) (pick : Fin actions)
    (rng : Rng.Xoshiro256) :
    (Acorn.RealSwiftTd.reservoir pending 0 pick rng).1 ∈ pending := by
  cases pending with
  | nil => exact absurd rfl hNe
  | cons a rest =>
    have hDraw0 : (rng.nextBelow (Word.Count.ofWord (0 + 1))).1.val = 0 := by
      have hLt := (rng.nextBelow (Word.Count.ofWord (0 + 1))).1.2
      have hOne : (Word.Count.ofWord (0 + 1)).word.toNat = 1 := by decide
      exact UInt64.toNat_inj.mp (Nat.lt_one_iff.mp (hOne ▸ hLt))
    unfold Acorn.RealSwiftTd.reservoir Acorn.RealSwiftTd.reservoirCosted
    rw [CostedWith.charge_val, CostedWith.charge_val, hDraw0]
    simp only [beq_self_eq_true, ↓reduceIte]
    change (Acorn.RealSwiftTd.reservoir rest (0 + 1) a
      (rng.nextBelow (Word.Count.ofWord (0 + 1))).2).1 ∈ a :: rest
    rcases Acorn.RealSwiftTd.reservoir_support rest (0 + 1) a
        (rng.nextBelow (Word.Count.ofWord (0 + 1))).2 with hEq | hMem
    · rw [hEq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem a hMem
private theorem foldl_pad_fst {α β γ : Type} (f : β → β) (xs : List γ) (p : α × β) :
    (xs.foldl (fun acc _ => (acc.1, f acc.2)) p).1 = p.1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons _ rest ih => exact ih (p.1, f p.2)
private theorem foldl_pad_snd {α : Type} (f : Rng.Xoshiro256 → Rng.Xoshiro256) :
    ∀ (items : List Nat) (a : α) (r : Rng.Xoshiro256),
      (items.foldl (fun p _ => (p.1, f p.2)) (a, r)).2 = items.foldl (fun s _ => f s) r
  | [], _, _ => rfl
  | _ :: tl, a, r => foldl_pad_snd f tl a (f r)
private theorem foldl_max_eq_of_dom {n : Nat} (values : Vector Binary32 n)
    (items : List (Fin n)) (init top : Binary32) (hTopF : top.Finite)
    (hInit : init = top ∨ (init.Finite ∧ init.less top = true))
    (hAll : ∀ a ∈ items, values.get a = top ∨
      ((values.get a).Finite ∧ (values.get a).less top = true))
    (hHit : init = top ∨ ∃ a ∈ items, values.get a = top) :
    items.foldl (fun best a =>
      let v := values.get a
      if best.isNaN || best.less v then v else best) init = top := by
  have hTopNN : top.isNaN = false := Binary32.finite_not_nan top hTopF
  have hTopLe : top.less top = false := by
    rw [Binary32.less_finite top top hTopF hTopF, decide_eq_false_iff_not]; exact Int.lt_irrefl _
  induction items generalizing init with
  | nil =>
    rcases hHit with rfl | ⟨_, hm, _⟩
    · rfl
    · exact nomatch hm
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hHd := hAll hd List.mem_cons_self
    have hTl : ∀ a ∈ tl, values.get a = top ∨
        ((values.get a).Finite ∧ (values.get a).less top = true) :=
      fun a ha => hAll a (List.mem_cons_of_mem _ ha)
    rcases hInit with hInitEq | ⟨hInitF, hInitLt⟩
    · rw [hInitEq]
      rcases hHd with hEq | ⟨hVF, hVLt⟩
      · dsimp only; rw [hEq, hTopNN, hTopLe, Bool.or_self, ite_eq_right Bool.false_ne_true]
        exact ih top (Or.inl rfl) hTl (Or.inl rfl)
      · have hNotLt : top.less (values.get hd) = false := by
          rw [Binary32.less_finite _ _ hVF hTopF, decide_eq_true_eq] at hVLt
          rw [Binary32.less_finite _ _ hTopF hVF, decide_eq_false_iff_not]
          exact Int.not_lt.mpr (Int.le_of_lt hVLt)
        dsimp only; rw [hTopNN, hNotLt, Bool.or_self, ite_eq_right Bool.false_ne_true]
        exact ih top (Or.inl rfl) hTl (Or.inl rfl)
    · rcases hHd with hEq | ⟨hVF, hVLt⟩
      · dsimp only
        rw [hEq, Binary32.finite_not_nan init hInitF, hInitLt, Bool.false_or, ite_eq_left rfl]
        exact ih top (Or.inl rfl) hTl (Or.inl rfl)
      · have hHitTl : ∃ a ∈ tl, values.get a = top := by
          rcases hHit with hE | ⟨a, ha, hEa⟩
          · rw [hE, hTopLe] at hInitLt; exact Bool.noConfusion hInitLt
          · rcases List.mem_cons.mp ha with rfl | hMem
            · rw [hEa, hTopLe] at hVLt; exact Bool.noConfusion hVLt
            · exact ⟨a, hMem, hEa⟩
        dsimp only; split
        · exact ih (values.get hd) (Or.inr ⟨hVF, hVLt⟩) hTl (Or.inr hHitTl)
        · exact ih init (Or.inr ⟨hInitF, hInitLt⟩) hTl (Or.inr hHitTl)
theorem selectMaskedAction_mem_filter {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (mask : ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 unitInterval) (rng : Rng.Xoshiro256)
    (hNoExplore : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = false)
    (top : Binary32) (hTopF : top.Finite)
    (hAll : ∀ a : Fin maxActions.word.toNat, mask.allowed[a]'a.isLt = true →
      values.get a = top ∨ ((values.get a).Finite ∧ (values.get a).less top = true))
    (hHit : ∃ a : Fin maxActions.word.toNat, mask.allowed[a]'a.isLt = true ∧ values.get a = top)
    (hSelfPass :
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) top = true) :
    Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow)
      (values.get (Acorn.RealSwiftTd.selectMaskedAction values mask
        behaviorEpsilon targetEpsilon rng).1.action) = true := by
  set legal := Acorn.RealSwiftTd.legalActions mask
  have hLegalMem : ∀ a ∈ legal, mask.allowed[a]'a.isLt = true := fun a ha => by
    have hF : a ∈ (List.finRange maxActions.word.toNat).filter
        (fun x => mask.allowed[x]'x.isLt) := by
      simpa only [legal, Acorn.RealSwiftTd.legalActions_def] using ha
    exact (List.mem_filter.mp hF).2
  have hLegalOf : ∀ a : Fin maxActions.word.toNat, mask.allowed[a]'a.isLt = true → a ∈ legal :=
    fun a ha => by
      change a ∈ Acorn.RealSwiftTd.legalActions mask
      rw [Acorn.RealSwiftTd.legalActions_def]
      exact List.mem_filter.mpr ⟨List.mem_finRange a, ha⟩
  have hLegalNe : legal ≠ [] := by
    obtain ⟨a0, ha0, _⟩ := hHit
    have hM := hLegalOf a0 ha0; intro hE; rw [hE] at hM; exact nomatch hM
  have hFirstMem : Acorn.RealSwiftTd.firstOfLegal legal ∈ legal := by
    cases hL : legal with
    | nil => exact absurd hL hLegalNe
    | cons hd _ => exact List.mem_cons_self
  have hBest : (Acorn.RealSwiftTd.maskedBestCosted values legal).val = top := by
    unfold Acorn.RealSwiftTd.maskedBestCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val]
    have hInit := hAll _ (hLegalMem _ hFirstMem)
    apply foldl_max_eq_of_dom values legal _ top hTopF hInit
      (fun a ha => hAll a (hLegalMem a ha))
    obtain ⟨a0, ha0, hEq0⟩ := hHit
    exact Or.inr ⟨a0, hLegalOf a0 ha0, hEq0⟩
  set cands := legal.filter
    (fun a => Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) (values.get a))
  have hCandsNe : cands ≠ [] := by
    obtain ⟨a0, ha0, hEq0⟩ := hHit
    have hMem : a0 ∈ cands :=
      List.mem_filter.mpr ⟨hLegalOf a0 ha0, by rw [hEq0]; exact hSelfPass⟩
    intro hEmpty; rw [hEmpty] at hMem; exact nomatch hMem
  have hCandsEq : (Acorn.RealSwiftTd.maskedCandidatesCosted values legal).val = cands := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted
    simp only [CostedWith.bind_val, hBest, CostedWith.op_val, CostedWith.filter_val]
    have hNotEmpty : cands.isEmpty = false := by
      cases h : cands with | nil => exact absurd h hCandsNe | cons _ _ => rfl
    rw [show (legal.filter fun a => Acorn.RealSwiftTd.b32LessOrEqual
        (top.sub Acorn.RealSwiftTd.tieWindow) (values.get a)) = cands from rfl, hNotEmpty]
    rfl
  have hActEq : (Acorn.RealSwiftTd.selectMaskedAction values mask
      behaviorEpsilon targetEpsilon rng).1.action =
      (Acorn.RealSwiftTd.reservoir cands 0 (Acorn.RealSwiftTd.firstOfLegal legal)
        rng.nextF64.2).1 := by
    unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
      CostedWith.range_val, CostedWith.foldl_val, hNoExplore, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_pad_fst (fun r : Rng.Xoshiro256 => (r.nextBelow maxActions).2)]
    change (Acorn.RealSwiftTd.reservoir
      (Acorn.RealSwiftTd.maskedCandidatesCosted values legal).val 0 _ _).1 = _
    rw [hCandsEq]; rfl
  have hMem : (Acorn.RealSwiftTd.selectMaskedAction values mask
      behaviorEpsilon targetEpsilon rng).1.action ∈ cands := by
    rw [hActEq]; exact reservoir_mem_of_nonempty cands hCandsNe _ _
  exact (List.mem_filter.mp hMem).2
theorem choose_actionBonus_and_blend_eq {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    (state.planner.track = .idle →
      hook = none ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          (half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a))))) ∧
    (∀ opt : Fin cfg.optionCount, state.planner.track = .executing opt.val →
      hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (execOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen (if a.val = (v2OptionTargetAction cfg mask opt).val then
              Conversion.narrow (execOptionBonusWeight64.mul
                (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
            else Binary32.zero)))) ∧
    (∀ opt : Fin cfg.optionCount, state.planner.track = .following opt.val →
      hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (followOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen (if a.val = (v2OptionTargetAction cfg mask opt).val then
              Conversion.narrow (followOptionBonusWeight64.mul
                (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
            else Binary32.zero)))) ∧
    (∀ vec a, hook = some vec → mask.allowed[a]'a.isLt = false → vec.get a = Binary32.zero) ∧
    (step cfg state obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blend mask state.control.epsilon
        cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action := by
  intro fwd sarsa plan hook blend
  refine ⟨fun hIdle => ?_, fun opt hExec => ?_, fun opt hFollow => ?_,
    fun vec a hSome hIll =>
      defaultActionBonus_zero_on_illegal cfg state.planner fwd.zLatent mask vec hSome a hIll,
    (step_uniform_projection cfg state obs reward mask signals).2.2.1⟩
  · have hH : hook = none := defaultActionBonus_idle cfg state.planner fwd.zLatent mask hIdle
    refine ⟨hH, fun a => ?_⟩
    dsimp only [blend]; rw [hH, blendActionValues_none_get]
  · have hH : hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (execOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) :=
      defaultActionBonus_executing cfg state.planner fwd.zLatent mask opt hExec
    refine ⟨hH, fun a => ?_⟩
    dsimp only [blend]; rw [hH, blendActionValues_some_get]
    change Conversion.narrow
      ((half64.mul _).add (Conversion.widen ((Vector.ofFn _)[a.val]'a.isLt))) = _
    rw [Vector.getElem_ofFn]
  · have hH : hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (followOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) :=
      defaultActionBonus_following cfg state.planner fwd.zLatent mask opt hFollow
    refine ⟨hH, fun a => ?_⟩
    dsimp only [blend]; rw [hH, blendActionValues_some_get]
    change Conversion.narrow
      ((half64.mul _).add (Conversion.widen ((Vector.ofFn _)[a.val]'a.isLt))) = _
    rw [Vector.getElem_ofFn]
theorem choose_optionValue_readout_causal {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (opt : Fin cfg.optionCount)
    (hTrack : state.planner.track = .executing opt.val ∨
      state.planner.track = .following opt.val) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    let aT := v2OptionTargetAction cfg mask opt
    let wTrack := if state.planner.track = .executing opt.val
      then execOptionBonusWeight64 else followOptionBonusWeight64
    mask.allowed[aT]'aT.isLt = true ∧
    blend.get aT = Conversion.narrow
      ((half64.mul ((Conversion.widen (sarsa.get aT)).add (Conversion.widen (plan.get aT)))).add
        (Conversion.widen (Conversion.narrow (wTrack.mul
          (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))))) ∧
    (∀ a : Fin cfg.maxActions.word.toNat, a ≠ aT →
      blend.get a = Conversion.narrow
        ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
          (Conversion.widen Binary32.zero))) ∧
    (state.controlRng.val.nextF64.1.less (Conversion.widen state.control.epsilon.value) = false →
      (blend.get aT).Finite →
      Acorn.RealSwiftTd.b32LessOrEqual
        ((blend.get aT).sub Acorn.RealSwiftTd.tieWindow) (blend.get aT) = true →
      (∀ a : Fin cfg.maxActions.word.toNat, mask.allowed[a]'a.isLt = true → a ≠ aT →
        (blend.get a).Finite ∧ (blend.get a).less (blend.get aT) = true ∧
        Acorn.RealSwiftTd.b32LessOrEqual
          ((blend.get aT).sub Acorn.RealSwiftTd.tieWindow) (blend.get a) = false) →
      (step cfg state obs reward mask signals).1 = aT) ∧
    (∀ (top : Binary32),
      state.controlRng.val.nextF64.1.less (Conversion.widen state.control.epsilon.value) = false →
      top.Finite →
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) top = true →
      (∀ a : Fin cfg.maxActions.word.toNat, mask.allowed[a]'a.isLt = true →
        blend.get a = top ∨ ((blend.get a).Finite ∧ (blend.get a).less top = true)) →
      (∃ a : Fin cfg.maxActions.word.toNat, mask.allowed[a]'a.isLt = true ∧ blend.get a = top) →
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) (blend.get aT) =
        false →
      (step cfg state obs reward mask signals).1 ≠ aT) := by
  intro fwd sarsa plan hook blend aT wTrack
  have hBase := choose_actionBonus_and_blend_eq cfg state obs reward mask signals
  dsimp only at hBase
  have hLeg : mask.allowed[aT]'aT.isLt = true := v2OptionTargetAction_legal cfg mask opt
  have hForm : blend.get aT = Conversion.narrow
      ((half64.mul ((Conversion.widen (sarsa.get aT)).add (Conversion.widen (plan.get aT)))).add
        (Conversion.widen (Conversion.narrow (wTrack.mul
          (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))))) ∧
      ∀ a : Fin cfg.maxActions.word.toNat, a ≠ aT →
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen Binary32.zero)) := by
    rcases hTrack with hExec | hFollow
    · have hE := (hBase.2.1 opt hExec).2
      have hW : wTrack = execOptionBonusWeight64 := by dsimp only [wTrack]; rw [ite_eq_left hExec]
      rw [hW]
      refine ⟨?_, fun a hNe => ?_⟩
      · have h1 := hE aT; dsimp only [aT] at h1; rw [ite_eq_left rfl] at h1; exact h1
      · have h1 := hE a; have hNeV : a.val ≠ aT.val := fun h => hNe (Fin.ext h)
        rw [ite_eq_right hNeV] at h1; exact h1
    · have hF := (hBase.2.2.1 opt hFollow).2
      have hNotExec : state.planner.track ≠ .executing opt.val := by
        rw [hFollow]; exact fun h => nomatch h
      have hW : wTrack = followOptionBonusWeight64 := by
        dsimp only [wTrack]; rw [ite_eq_right hNotExec]
      rw [hW]
      refine ⟨?_, fun a hNe => ?_⟩
      · have h1 := hF aT; dsimp only [aT] at h1; rw [ite_eq_left rfl] at h1; exact h1
      · have h1 := hF a; have hNeV : a.val ≠ aT.val := fun h => hNe (Fin.ext h)
        rw [ite_eq_right hNeV] at h1; exact h1
  refine ⟨hLeg, hForm.1, hForm.2, ?_, ?_⟩
  · intro hNoExp hTopF hSelf hDom
    have hPass := selectMaskedAction_mem_filter blend mask state.control.epsilon
      cfg.sarsaCfg.targetEpsilon state.controlRng.val hNoExp (blend.get aT) hTopF
      (fun a ha => by
        by_cases hEq : a = aT
        · exact Or.inl (by rw [hEq])
        · exact Or.inr ⟨(hDom a ha hEq).1, (hDom a ha hEq).2.1⟩)
      ⟨aT, hLeg, rfl⟩ hSelf
    rw [← hBase.2.2.2.2] at hPass
    by_contra hNe
    have hActLeg :
        mask.allowed[(step cfg state obs reward mask signals).1]'(
          (step cfg state obs reward mask signals).1.isLt) = true :=
      Eq.ndrec (motive := fun a => mask.allowed[a]'a.isLt = true)
        (AcornVerif.V2.RealSwiftTd.selectMaskedAction_legal blend mask state.control.epsilon
          cfg.sarsaCfg.targetEpsilon state.controlRng.val)
        hBase.2.2.2.2.symm
    have hFail := (hDom _ hActLeg hNe).2.2
    rw [hFail] at hPass; exact Bool.noConfusion hPass
  · intro top hNoExp hTopF hSelf hAll hHit hDomT
    have hPass := selectMaskedAction_mem_filter blend mask state.control.epsilon
      cfg.sarsaCfg.targetEpsilon state.controlRng.val hNoExp top hTopF hAll hHit hSelf
    rw [← hBase.2.2.2.2] at hPass
    intro hEq; rw [hEq, hDomT] at hPass; exact Bool.noConfusion hPass
theorem legalActions_maskOnly0 {maxActions : Word.Count} :
    Acorn.RealSwiftTd.legalActions (maskOnly0 (maxActions := maxActions)) =
      [⟨0, maxActions.positive⟩] := by
  rw [Acorn.RealSwiftTd.legalActions_def]
  have hAux : ∀ (items : List (Fin maxActions.word.toNat)),
      (∀ a ∈ items, a.val ≠ 0) →
      items.filter (fun a => (maskOnly0 (maxActions := maxActions)).allowed[a]'a.isLt) = [] := by
    intro items hNe; induction items with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.filter_cons]
      have hF : (maskOnly0 (maxActions := maxActions)).allowed[hd]'hd.isLt = false := by
        change (Vector.ofFn (fun a : Fin maxActions.word.toNat => a.val == 0))[hd.val]'hd.isLt =
          false
        rw [Vector.getElem_ofFn]; exact beq_false_of_ne (hNe hd List.mem_cons_self)
      rw [hF]; exact ih (fun a ha => hNe a (List.mem_cons_of_mem _ ha))
  cases hFR : List.finRange maxActions.word.toNat with
  | nil =>
    have hLen := congrArg List.length hFR
    rw [List.length_finRange, List.length_nil] at hLen
    exact absurd hLen (Nat.ne_of_gt maxActions.positive)
  | cons hd tl =>
    have hHd : hd = ⟨0, maxActions.positive⟩ := by
      have h0 : (List.finRange maxActions.word.toNat)[0]'(by
          rw [List.length_finRange]; exact maxActions.positive) =
        ⟨0, maxActions.positive⟩ := by simp only [List.getElem_finRange, Fin.cast_mk]
      have h1 : (hd :: tl)[0]'(Nat.zero_lt_succ _) = ⟨0, maxActions.positive⟩ := by
        simpa only [hFR] using h0
      exact h1
    subst hHd
    have hNoDup : (⟨0, maxActions.positive⟩ :: tl).Nodup := hFR ▸ List.nodup_finRange _
    have hNotMem : (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat) ∉ tl :=
      (List.nodup_cons.mp hNoDup).1
    rw [List.filter_cons]
    have hT : (maskOnly0 (maxActions := maxActions)).allowed[
        (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat)]'maxActions.positive = true := by
      change (Vector.ofFn (fun a : Fin maxActions.word.toNat => a.val == 0))[0]'maxActions.positive
        = true
      rw [Vector.getElem_ofFn]; rfl
    rw [hT, hAux tl (fun a ha h0 => hNotMem (by
      have hEq : a = ⟨0, maxActions.positive⟩ := Fin.ext h0
      rw [← hEq]; exact ha))]
    rfl
theorem selectMaskedAction_maskOnly0 {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (rng : Rng.Xoshiro256) :
    let sel := Acorn.RealSwiftTd.selectMaskedAction values (maskOnly0 (maxActions := maxActions))
      Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon
      Acorn.RealSwiftTd.defaultSarsaConfig.targetEpsilon rng
    sel.1.action = ⟨0, maxActions.positive⟩ ∧
      sel.1.behaviorProb = oneUnit ∧
      sel.1.targetProb = oneUnit ∧
      sel.2 = advanceRngSingleton maxActions rng := by
  have hLeg : Acorn.RealSwiftTd.legalActions (maskOnly0 (maxActions := maxActions)) =
      [⟨0, maxActions.positive⟩] := legalActions_maskOnly0
  have hCands : (Acorn.RealSwiftTd.maskedCandidatesCosted values
      [⟨0, maxActions.positive⟩]).val = [⟨0, maxActions.positive⟩] := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val, List.filter_cons,
      List.filter_nil]
    split <;> rfl
  have hMu : Acorn.RealSwiftTd.maskedActionProb
      Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon 1 1 true true = oneUnit := by decide
  have hPi : Acorn.RealSwiftTd.maskedActionProb
      Acorn.RealSwiftTd.defaultSarsaConfig.targetEpsilon 1 1 true true = oneUnit := by decide
  unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
    CostedWith.foldl_val]
  change let legal := Acorn.RealSwiftTd.legalActions maskOnly0
    let cands := (Acorn.RealSwiftTd.maskedCandidatesCosted values legal).val
    let explored := rng.nextF64.1.less _
    let pool := if explored then legal else cands
    let chosen := (Acorn.RealSwiftTd.reservoirCosted pool 0
      (Acorn.RealSwiftTd.firstOfLegal legal) rng.nextF64.2).val
    let padded := (List.range (maxActions.word.toNat - pool.length)).foldl
      (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen
    let inCands := cands.foldl (fun found a => found || (a == padded.1)) false
    let muProb := Acorn.RealSwiftTd.maskedActionProb
      Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon legal.length cands.length true inCands
    let piProb := Acorn.RealSwiftTd.maskedActionProb
      Acorn.RealSwiftTd.defaultSarsaConfig.targetEpsilon legal.length cands.length true inCands
    padded.1 = ⟨0, maxActions.positive⟩ ∧ muProb = oneUnit ∧ piProb = oneUnit ∧
      padded.2 = advanceRngSingleton maxActions rng
  simp only [hLeg, hCands, ite_self, List.length_cons, List.length_nil, Nat.zero_add,
    Acorn.RealSwiftTd.firstOfLegal]
  have hRes : (Acorn.RealSwiftTd.reservoirCosted [⟨0, maxActions.positive⟩] 0
      ⟨0, maxActions.positive⟩ rng.nextF64.2).val =
      (⟨0, maxActions.positive⟩,
        (rng.nextF64.2.nextBelow (Word.Count.ofWord (0 + 1))).2) := by
    unfold Acorn.RealSwiftTd.reservoirCosted
    simp only [CostedWith.charge_val, ite_self]
    unfold Acorn.RealSwiftTd.reservoirCosted
    exact CostedWith.op_val _ _
  rw [hRes, foldl_pad_fst (fun r : Rng.Xoshiro256 => (r.nextBelow maxActions).2),
    foldl_pad_snd (fun r : Rng.Xoshiro256 => (r.nextBelow maxActions).2)]
  simp only [List.foldl_cons, List.foldl_nil, beq_self_eq_true, Bool.false_or, hMu, hPi]
  exact ⟨trivial, trivial, trivial, rfl⟩
theorem sarsaTargetProb_maskOnly0 {maxActions : Word.Count}
    (sarsaVals : Vector Binary32 maxActions.word.toNat) :
    (sarsaTargetProbRawCosted sarsaVals (maskOnly0 (maxActions := maxActions))
      Acorn.RealSwiftTd.defaultSarsaConfig.targetEpsilon ⟨0, maxActions.positive⟩).val =
      oneUnit := by
  have hLeg : Acorn.RealSwiftTd.legalActions (maskOnly0 (maxActions := maxActions)) =
      [⟨0, maxActions.positive⟩] := legalActions_maskOnly0
  have hCands : (Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
      [⟨0, maxActions.positive⟩]).val = [⟨0, maxActions.positive⟩] := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val, List.filter_cons,
      List.filter_nil]
    split <;> rfl
  have hPi : Acorn.RealSwiftTd.maskedActionProb
      Acorn.RealSwiftTd.defaultSarsaConfig.targetEpsilon 1 1 true true = oneUnit := by decide
  have hAllow0 : (maskOnly0 (maxActions := maxActions)).allowed[
      (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat)]'maxActions.positive = true := by
    change (Vector.ofFn (fun a : Fin maxActions.word.toNat => a.val == 0))[0]'maxActions.positive =
      true
    rw [Vector.getElem_ofFn]; rfl
  unfold sarsaTargetProbRawCosted
  simp only [CostedWith.bind_val, CostedWith.length_val, CostedWith.foldl_val, CostedWith.op_val]
  change Acorn.RealSwiftTd.maskedActionProb Acorn.RealSwiftTd.defaultSarsaConfig.targetEpsilon
    (Acorn.RealSwiftTd.legalActions maskOnly0).length
    (Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
      (Acorn.RealSwiftTd.legalActions maskOnly0)).val.length
    ((maskOnly0 (maxActions := maxActions)).allowed[
      (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat)]'maxActions.positive)
    ((Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
      (Acorn.RealSwiftTd.legalActions maskOnly0)).val.foldl
      (fun found a => found || (a == ⟨0, maxActions.positive⟩)) false) = oneUnit
  simp only [hLeg, hCands, hAllow0, List.length_cons, List.length_nil, Nat.zero_add,
    List.foldl_cons, List.foldl_nil, beq_self_eq_true, Bool.false_or, hPi]
private theorem firstLegalFold_preserves_some {maxActions : Word.Count}
    (mask : ActionMask maxActions)
    (a : { x : Fin maxActions.word.toNat // mask.allowed[x]'x.isLt = true }) :
    ∀ items : List (Fin maxActions.word.toNat),
      items.foldl (fun acc c => (firstLegalFoldStep mask acc c).val) (some a) = some a
  | [] => rfl
  | hd :: tl => by
    rw [List.foldl_cons]
    have hStep : (firstLegalFoldStep mask (some a) hd).val = some a := by
      unfold firstLegalFoldStep
      by_cases hH : mask.allowed[hd]'hd.isLt = true
      · rw [CostedWith.dite_val, dite_eq_left hH, CostedWith.op_val]; rfl
      · rw [CostedWith.dite_val, dite_eq_right hH, CostedWith.op_val]
    rw [hStep]; exact firstLegalFold_preserves_some mask a tl
private theorem firstLegalFold_eq_of_first {maxActions : Word.Count}
    (mask : ActionMask maxActions) (target : Fin maxActions.word.toNat)
    (hTar : mask.allowed[target]'target.isLt = true)
    (hBefore : ∀ a : Fin maxActions.word.toNat, a.val < target.val →
      mask.allowed[a]'a.isLt = false) :
    ∀ (items : List (Fin maxActions.word.toNat)),
      target ∈ items →
      (∀ i j (hi : i < items.length) (hj : j < items.length), i < j →
        (items[i]'hi).val < (items[j]'hj).val) →
      items.foldl (fun acc c => (firstLegalFoldStep mask acc c).val) none =
        some ⟨target, hTar⟩ := by
  intro items; induction items with
  | nil => intro hM; exact nomatch hM
  | cons hd tl ih =>
    intro hMem hSorted; rw [List.foldl_cons]
    by_cases hEq : hd = target
    · subst hEq
      have hStep : (firstLegalFoldStep mask none hd).val = some ⟨hd, hTar⟩ := by
        unfold firstLegalFoldStep
        rw [CostedWith.dite_val, dite_eq_left hTar, CostedWith.op_val]; rfl
      rw [hStep]; exact firstLegalFold_preserves_some mask ⟨hd, hTar⟩ tl
    · have hInTl : target ∈ tl := (List.mem_cons.mp hMem).resolve_left (Ne.symm hEq)
      obtain ⟨j, hj, hGetJ⟩ := List.getElem_of_mem hInTl
      have hLt : hd.val < target.val := by
        have hS := hSorted 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hGetJ] using hS
      have hHdF : mask.allowed[hd]'hd.isLt = false := hBefore hd hLt
      have hStep : (firstLegalFoldStep mask none hd).val = none := by
        unfold firstLegalFoldStep
        rw [CostedWith.dite_val, dite_eq_right (by rw [hHdF]; exact Bool.noConfusion),
          CostedWith.op_val]
      rw [hStep]
      exact ih hInTl (fun i k hi hk hik => by
        have hS := hSorted (i + 1) (k + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hk)
          (Nat.succ_lt_succ hik)
        simpa only [List.getElem_cons_succ] using hS)
theorem v2FirstLegal_eq_of_first {maxActions : Word.Count}
    (mask : ActionMask maxActions) (target : Fin maxActions.word.toNat)
    (hTar : mask.allowed[target]'target.isLt = true)
    (hBefore : ∀ a : Fin maxActions.word.toNat, a.val < target.val →
      mask.allowed[a]'a.isLt = false) :
    (v2FirstLegal mask).val = target := by
  have hFold := firstLegalFold_eq_of_first mask target hTar hBefore
    (List.finRange maxActions.word.toNat) (List.mem_finRange target)
    (fun i j hi hj hij => by simp only [List.getElem_finRange, Fin.cast_mk]; exact hij)
  unfold v2FirstLegal firstLegalActionCosted
  rw [CostedWith.bind_val, CostedWith.bind_val]
  have hBest : (CostedWith.attach (CostedWith.foldl (firstLegalFoldStep mask) none
      (CostedWith.attach
        (CostedWith.finRange (σ := AgentSite) maxActions.word.toNat)).val.val)).val.val =
      some ⟨target, hTar⟩ := by
    rw [CostedWith.attach_val, CostedWith.foldl_val, CostedWith.attach_val, CostedWith.finRange_val]
    exact hFold
  split
  · rename_i a hSome
    rw [CostedWith.op_val]; rw [hSome] at hBest; cases hBest; rfl
  · rename_i hNone
    rw [hNone] at hBest; exact nomatch hBest
theorem v2OptionTargetAction_maskOnly0 (cfg : AgentConfig) (opt : Fin cfg.optionCount) :
    v2OptionTargetAction cfg (maskOnly0 (maxActions := cfg.maxActions)) opt =
      ⟨0, cfg.maxActions.positive⟩ := by
  have hLeg := v2OptionTargetAction_legal cfg (maskOnly0 (maxActions := cfg.maxActions)) opt
  change (Vector.ofFn (fun a : Fin cfg.maxActions.word.toNat => a.val == 0))[
    (v2OptionTargetAction cfg maskOnly0 opt).val]'_ = true at hLeg
  rw [Vector.getElem_ofFn, beq_iff_eq] at hLeg
  exact Fin.ext hLeg
theorem v2OptionTargetAction_maskPair45 (w : WireInterface)
    (h6 : 6 ≤ w.iface.maxActions.word.toNat)
    (opt : Fin (AgentConfig.forWire w).optionCount) :
    v2OptionTargetAction (AgentConfig.forWire w) (maskPair45 h6) opt =
      ⟨4, by change 4 < w.iface.maxActions.word.toNat; omega⟩ := by
  have hOptLt4 : opt.val < 4 := opt.isLt
  have hMod : opt.val % w.iface.maxActions.word.toNat = opt.val :=
    Nat.mod_eq_of_lt (by omega)
  have hFirst : (v2FirstLegal (maskPair45 h6)).val = ⟨4, by omega⟩ :=
    v2FirstLegal_eq_of_first (maskPair45 h6) ⟨4, by omega⟩
      (by
        change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
          x.val == 4 || x.val == 5))[4]'(by omega) = true
        rw [Vector.getElem_ofFn]; rfl)
      (fun a ha => by
        change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
          x.val == 4 || x.val == 5))[a.val]'a.isLt = false
        rw [Vector.getElem_ofFn]
        have h4 : (a.val == 4) = false := beq_false_of_ne (by dsimp only at ha; omega)
        have h5 : (a.val == 5) = false := beq_false_of_ne (by dsimp only at ha; omega)
        rw [h4, h5]; rfl)
  unfold v2OptionTargetAction v2OptionTargetActionWithFallback
  have hIdxLt : opt.val % w.iface.maxActions.word.toNat <
      w.iface.maxActions.word.toNat := Nat.mod_lt _ w.iface.maxActions.positive
  have hAllowF : (maskPair45 h6).allowed[
      (⟨opt.val % w.iface.maxActions.word.toNat, hIdxLt⟩ :
        Fin w.iface.maxActions.word.toNat)]'hIdxLt = false := by
    have hV : ((maskPair45 h6).allowed.get ⟨opt.val % w.iface.maxActions.word.toNat, hIdxLt⟩) =
        false := by
      change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
        x.val == 4 || x.val == 5))[opt.val % w.iface.maxActions.word.toNat]'hIdxLt = false
      rw [Vector.getElem_ofFn]; dsimp only; rw [hMod]
      have h4 : (opt.val == 4) = false := beq_false_of_ne (by omega)
      have h5 : (opt.val == 5) = false := beq_false_of_ne (by omega)
      rw [h4, h5]; rfl
    exact hV
  dsimp only
  split
  · rename_i hT
    exact absurd (hAllowF.symm.trans hT) Bool.false_ne_true
  · exact hFirst
def ZeroSlot (cfg : Acorn.RealSwiftTd.RealSwiftTdConfig)
    (slot : Acorn.RealSwiftTd.Slot cfg) : Prop :=
  numerical32 slot.weight.value = 0 ∧ numerical32 slot.z.value = 0 ∧
    numerical32 slot.zDelta.value = 0 ∧ numerical32 slot.zBar.value = 0 ∧
    numerical32 slot.p.value = 0 ∧ numerical32 slot.h.value = 0 ∧ numerical32 slot.hTemp.value = 0
theorem zeroSlot_initial (cfg : Acorn.RealSwiftTd.RealSwiftTdConfig) :
    ZeroSlot cfg (Acorn.RealSwiftTd.Slot.initial cfg) :=
  ⟨binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical,
   binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical,
   binary32_zero_numerical⟩
theorem projectSymmetric_zero (B : Acorn.Symmetric32) (x : Binary32)
    (hx : x.Finite) (hx0 : numerical32 x = 0) :
    numerical32 (Bounded32.projectSymmetric B x).value = 0 := by
  have hC : B.range.Contains x := by
    have hLo := (numerical32_order _ .zero B.range.lowerFinite binary32_zero_finite).mpr
      B.zeroLegal.2.1
    have hHi := (numerical32_order .zero _ binary32_zero_finite B.range.upperFinite).mpr
      B.zeroLegal.2.2
    rw [binary32_zero_numerical] at hLo hHi
    exact ⟨hx, (numerical32_order _ x B.range.lowerFinite hx).mp (hx0.symm ▸ hLo),
      (numerical32_order x _ hx B.range.upperFinite).mp (hx0.symm ▸ hHi)⟩
  rw [Bounded32.projectSymmetric]; change numerical32 (x.project B.range.upper) = 0
  rw [B.symmetric_project_identity x hC]; exact hx0
theorem firstLoopSlot_preserves_zeroSlot (cfg : Acorn.RealSwiftTd.RealSwiftTdConfig)
    (delta vDelta decay : Binary32) (hDF : delta.Finite) (hVF : vDelta.Finite)
    (hDecF : decay.Finite) (slot : Acorn.RealSwiftTd.Slot cfg) (hZ : ZeroSlot cfg slot) :
    ZeroSlot cfg (Acorn.RealSwiftTd.firstLoopSlot cfg delta vDelta decay .one slot) := by
  rcases hZ with ⟨hW, hZz, hZD, hZB, hP, hH, hHT⟩
  unfold Acorn.RealSwiftTd.firstLoopSlot
  have hNotZ : (Binary32.one).magnitudeEq 0 = false := by decide
  have hUnit : Acorn.RealSwiftTd.b32NumericallyEqual .one .one = true := by decide
  rw [hNotZ]; simp only [Bool.false_eq_true, ↓reduceIte, hUnit]
  have hDZ := b32_mul_zero_r delta slot.z.value hDF slot.z.legal.1 hZz
  have hZDV := b32_mul_zero_l slot.zDelta.value vDelta slot.zDelta.legal.1 hVF hZD
  have hDw := b32_sub_zero_zero _ _ hDZ.1 hZDV.1 hDZ.2 hZDV.2
  have hRW := b32_add_zero_zero slot.weight.value _ slot.weight.legal.1 hDw.1 hW hDw.2
  have hNW0 := projectSymmetric_zero cfg.weightBound _ hRW.1 hRW.2
  have hNextZ := b32_mul_zero_l slot.z.value decay slot.z.legal.1 hDecF hZz
  have hClipW0 : ∀ c : Bool,
      numerical32 (if c then Binary32.zero else slot.zBar.value) = 0 ∧
      (if c then Binary32.zero else slot.zBar.value).Finite := fun c => by
    cases c
    · exact ⟨hZB, slot.zBar.legal.1⟩
    · simp only [↓reduceIte]; exact ⟨binary32_zero_numerical, binary32_zero_finite⟩
  have hClipP0 : ∀ c : Bool,
      numerical32 (if c then Binary32.zero else slot.p.value) = 0 ∧
      (if c then Binary32.zero else slot.p.value).Finite := fun c => by
    cases c
    · exact ⟨hP, slot.p.legal.1⟩
    · simp only [↓reduceIte]; exact ⟨binary32_zero_numerical, binary32_zero_finite⟩
  set clipped := !(Acorn.RealSwiftTd.b32NumericallyEqual
    (Bounded32.projectSymmetric cfg.weightBound (slot.weight.value.add
      ((delta.mul slot.z.value).sub (slot.zDelta.value.mul vDelta)))).value
    (slot.weight.value.add ((delta.mul slot.z.value).sub (slot.zDelta.value.mul vDelta))))
  have hZBarM := b32_mul_zero_l _ decay (hClipW0 clipped).2 hDecF (hClipW0 clipped).1
  have hPM := b32_mul_zero_l _ decay (hClipP0 clipped).2 hDecF (hClipP0 clipped).1
  have hNextH : numerical32 (Bounded32.projectSymmetric cfg.traceBound
      (if clipped then Binary32.zero else
        ((if clipped then Binary32.zero else slot.hTemp.value).add
          (delta.mul (if clipped then Binary32.zero else slot.zBar.value))).sub
          (slot.zDelta.value.mul vDelta))).value = 0 := by
    cases clipped with
    | true =>
      exact projectSymmetric_zero cfg.traceBound .zero
        binary32_zero_finite binary32_zero_numerical
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hDZB := b32_mul_zero_r delta slot.zBar.value hDF slot.zBar.legal.1 hZB
      have hAdd := b32_add_zero_zero slot.hTemp.value _ slot.hTemp.legal.1 hDZB.1 hHT hDZB.2
      have hSub := b32_sub_zero_zero _ _ hAdd.1 hZDV.1 hAdd.2 hZDV.2
      exact projectSymmetric_zero cfg.traceBound _ hSub.1 hSub.2
  exact ⟨hNW0, projectSymmetric_zero cfg.traceBound _ hNextZ.1 hNextZ.2, binary32_zero_numerical,
    projectSymmetric_zero cfg.traceBound _ hZBarM.1 hZBarM.2,
    projectSymmetric_zero cfg.traceBound _ hPM.1 hPM.2, hNextH, hNextH⟩
theorem sarsa_predict_of_zeroSlots (cfg : AgentConfig)
    (head : Acorn.RealSwiftTd.RealSwiftTdState cfg.sarsaCfg.td cfg.controlDim)
    (hAll : ∀ j : Fin cfg.controlDim, ZeroSlot cfg.sarsaCfg.td (head.slots.get j)) :
    (head.predictCosted (zeroBiasFeatures cfg)).val.Finite ∧
      numerical32 (head.predictCosted (zeroBiasFeatures cfg)).val = 0 := by
  unfold Acorn.RealSwiftTd.RealSwiftTdState.predictCosted
    Acorn.RealSwiftTd.dotReduce32Costed Acorn.RealSwiftTd.dotReduce64Costed
  simp only [CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]
  have hFold : ∀ (items : List (Fin cfg.controlDim)) (acc : Binary64),
      acc.Finite → numerical64 acc = 0 →
      let out := items.foldl (fun a idx => a.add
        ((Conversion.widen (head.slots.get idx).weight.value).mul
          (Conversion.widen ((zeroBiasFeatures cfg).get idx)))) acc
      out.Finite ∧ numerical64 out = 0 := by
    intro items; induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons idx rest ih =>
      intro acc hF h0; rw [List.foldl_cons]
      have hWF := Conversion.widen_finite _ (head.slots.get idx).weight.legal.1
      have hW0 : numerical64 (Conversion.widen (head.slots.get idx).weight.value) = 0 := by
        rw [numerical_widen_exact _ (head.slots.get idx).weight.legal.1]; exact (hAll idx).1
      have hFF : ((zeroBiasFeatures cfg).get idx).Finite := by
        by_cases hLt : idx.val < cfg.latentDim
        · rw [zeroBiasFeatures_latent_zero cfg ⟨idx.val, hLt⟩]; exact binary32_zero_finite
        · have hI : idx.val < cfg.latentDim + 1 := idx.isLt
          have hEq : idx = ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hEq, zeroBiasFeatures_bias_one cfg]; exact binary32_one_finite
      have hM := b64_mul_zero_l _ (Conversion.widen ((zeroBiasFeatures cfg).get idx))
        hWF (Conversion.widen_finite _ hFF) hW0
      have hA := b64_add_zero_zero acc _ hF hM.1 h0 hM.2
      exact ih _ hA.1 hA.2
  have hRes := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0)
    binary64_zero_finite binary64_zero_numerical
  exact AgentV2SensitivityFloat.narrow_zero_of_num64 _ hRes.1 hRes.2
def ColdStartCtrlInv (w : WireInterface)
    (ctrl : Acorn.RealSwiftTd.RealSwiftSarsaState (AgentConfig.forWire w).sarsaCfg
      (AgentConfig.forWire w).controlDim w.iface.maxActions) : Prop :=
  ctrl.epsilon = Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      ∀ j : Fin (AgentConfig.forWire w).controlDim,
        ZeroSlot (AgentConfig.forWire w).sarsaCfg.td ((ctrl.heads.get a).slots.get j)) ∧
    (∀ k : Fin (AgentConfig.forWire w).latentDim,
      ZeroSlot (AgentConfig.forWire w).sarsaCfg.td
        ((ctrl.heads.get ⟨0, w.iface.maxActions.positive⟩).slots.get
          ⟨k.val, by unfold AgentConfig.controlDim; omega⟩))
private theorem sarsa_initial_zeroSlots (cfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig)
    (dim : Nat) (maxA : Word.Count) (a : Fin maxA.word.toNat) (j : Fin dim) :
    ZeroSlot cfg.td (((Acorn.RealSwiftTd.RealSwiftSarsaState.initial cfg dim maxA).heads.get
      a).slots.get j) := by
  have hH : (Acorn.RealSwiftTd.RealSwiftSarsaState.initial cfg dim maxA).heads.get a =
      Acorn.RealSwiftTd.RealSwiftTdState.initial cfg.td dim := Vector.getElem_replicate a.isLt
  rw [hH]
  have hS : (Acorn.RealSwiftTd.RealSwiftTdState.initial cfg.td dim).slots.get j =
      Acorn.RealSwiftTd.Slot.initial cfg.td := Vector.getElem_replicate j.isLt
  rw [hS]; exact zeroSlot_initial cfg.td
theorem coldStartCtrlInv_initial (w : WireInterface) (seed : UInt64) :
    ColdStartCtrlInv w (State.initial (AgentConfig.forWire w) seed).control := by
  rw [State.initial_control]
  exact ⟨rfl, fun a _ j => sarsa_initial_zeroSlots _ _ _ a j,
    fun k => sarsa_initial_zeroSlots _ _ _ ⟨0, w.iface.maxActions.positive⟩ _⟩
private theorem defaultSarsa_weightUpper_abs :
    |numerical32 Acorn.RealSwiftTd.defaultSarsaConfig.td.weightBound.range.upper| = 100 := by
  have hU : Acorn.RealSwiftTd.defaultSarsaConfig.td.weightBound.range.upper = ⟨0x42c80000⟩ := rfl
  rw [hU]; change |(1 : ℚ) * 13107200 * (2 : ℚ) ^ (-17 : Int)| = 100; norm_num
private theorem defaultSarsa_valueUpper_abs :
    |numerical32 Acorn.RealSwiftTd.defaultSarsaConfig.td.valueBound.range.upper| = 1024 := by
  have hU : Acorn.RealSwiftTd.defaultSarsaConfig.td.valueBound.range.upper = ⟨0x44800000⟩ := rfl
  rw [hU]; change |(1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int)| = 1024; norm_num
theorem coldStartCtrlInv_step_maskOnly0 (w : WireInterface)
    (ctrl : Acorn.RealSwiftTd.RealSwiftSarsaState (AgentConfig.forWire w).sarsaCfg
      (AgentConfig.forWire w).controlDim w.iface.maxActions)
    (hInv : ColdStartCtrlInv w ctrl) (reward : Binary32) (hRewF : reward.Finite)
    (hRewB : |numerical32 reward| ≤ 2) :
    let cfg := AgentConfig.forWire w
    let inp : Acorn.RealSwiftTd.ControlStepInput cfg.controlDim cfg.maxActions :=
      { features := zeroBiasFeatures cfg
        mask := maskOnly0
        action := ⟨0, cfg.maxActions.positive⟩
        reward := reward
        gamma := cfg.sarsaCfg.td.gamma.value
        targetProb := oneUnit.value
        behaviorProb := oneUnit.value }
    ColdStartCtrlInv w (ctrl.step inp).1 := by
  intro cfg inp
  rcases hInv with ⟨hEps, hUntaken, hLat0⟩
  have hFeatB : ∀ idx : Fin cfg.controlDim,
      (inp.features.get idx).Finite ∧ |numerical32 (inp.features.get idx)| ≤ 1 := by
    intro idx
    by_cases hLt : idx.val < cfg.latentDim
    · rw [show inp.features.get idx = Binary32.zero from
        zeroBiasFeatures_latent_zero cfg ⟨idx.val, hLt⟩]
      exact ⟨binary32_zero_finite, by rw [binary32_zero_numerical, abs_zero]; exact zero_le_one⟩
    · have hI : idx.val < cfg.latentDim + 1 := idx.isLt
      have hEq : idx = ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [show inp.features.get idx = Binary32.one by rw [hEq]; exact zeroBiasFeatures_bias_one cfg]
      exact ⟨binary32_one_finite, by rw [binary32_one_numerical, abs_one]⟩
  have hWB : |numerical32 cfg.sarsaCfg.td.weightBound.range.upper| = 100 :=
    defaultSarsa_weightUpper_abs
  have hVB : |numerical32 cfg.sarsaCfg.td.valueBound.range.upper| = 1024 :=
    defaultSarsa_valueUpper_abs
  have hDim : (cfg.controlDim : ℚ) = 17 := by
    have hD : cfg.controlDim = 17 := rfl; rw [hD]; norm_num
  have hStepFin := AcornVerif.V2.RealSwiftTd.realSwiftSarsa_step_finite_nanFree ctrl inp 1 2
    (by norm_num) hFeatB ⟨hRewF, hRewB⟩
    (by rw [hWB]; norm_num) (by rw [hDim, hWB]; norm_num) (by rw [hDim, hWB, hVB]; norm_num)
  have hDF : (ctrl.step inp).2.tdError.Finite := hStepFin.2.1
  have hCoeffC := AcornVerif.V2.RealSwiftTd.traceCoeff_contains cfg.sarsaCfg.traceMode
    cfg.sarsaCfg.td.lambda.value inp.targetProb inp.behaviorProb
  have hDecF : ((unitInterval.saturate inp.gamma).mul
      (Acorn.RealSwiftTd.traceCoeff cfg.sarsaCfg.traceMode cfg.sarsaCfg.td.lambda.value
        inp.targetProb inp.behaviorProb)).Finite :=
    (AcornVerif.V2.RealSwiftTd.mul32_unit_exact _ _
      (unitInterval.saturate_contains inp.gamma) hCoeffC).1.1
  have hDFRaw : (Acorn.RealSwiftTd.tdError inp.reward inp.gamma
      (Acorn.RealSwiftTd.sarsaBootstrapCosted cfg.sarsaCfg.traceMode cfg.sarsaCfg.targetEpsilon
        (ctrl.predictAllCosted inp.features).val inp.mask inp.action).val
      ctrl.vOld.value).Finite := by
    simpa only [Acorn.RealSwiftTd.RealSwiftSarsaState.step,
      Acorn.RealSwiftTd.RealSwiftSarsaState.stepCosted, CostedWith.bind_val,
      CostedWith.op_val] using hDF
  have hEpsOut : (ctrl.step inp).1.epsilon = ctrl.epsilon := by
    simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.step,
      Acorn.RealSwiftTd.RealSwiftSarsaState.stepCosted, CostedWith.bind_val, CostedWith.op_val]
  refine ⟨hEpsOut.trans hEps, fun a ha j => ?_, fun k => ?_⟩
  · have hNe : (0 : Nat) ≠ a.val := Ne.symm ha
    have hHead : (ctrl.step inp).1.heads.get a =
        ((ctrl.heads.get a).firstLoopCosted
          (Acorn.RealSwiftTd.tdError inp.reward inp.gamma
            (Acorn.RealSwiftTd.sarsaBootstrapCosted cfg.sarsaCfg.traceMode
              cfg.sarsaCfg.targetEpsilon (ctrl.predictAllCosted inp.features).val inp.mask
              inp.action).val ctrl.vOld.value)
          ctrl.vDelta.value
          ((unitInterval.saturate inp.gamma).mul
            (Acorn.RealSwiftTd.traceCoeff cfg.sarsaCfg.traceMode cfg.sarsaCfg.td.lambda.value
              inp.targetProb inp.behaviorProb)) .one).val := by
      simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.step,
        Acorn.RealSwiftTd.RealSwiftSarsaState.stepCosted, CostedWith.bind_val, CostedWith.op_val,
        CostedWith.mapVector_val]
      change ((ctrl.heads.map _).set 0 _ _)[a.val]'a.isLt = _
      rw [Vector.getElem_set_ne _ a.isLt hNe, Vector.getElem_map]; rfl
    rw [hHead]
    unfold Acorn.RealSwiftTd.RealSwiftTdState.firstLoopCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val,
      CostedWith.op_val, CostedWith.pure_val]
    change ZeroSlot _ (((ctrl.heads.get a).slots.map _)[j.val]'j.isLt)
    rw [Vector.getElem_map]
    exact firstLoopSlot_preserves_zeroSlot cfg.sarsaCfg.td _ ctrl.vDelta.value _ hDFRaw
      ctrl.vDelta.legal.1 hDecF _ (hUntaken a ha j)
  · have hIdxLt : k.val < cfg.controlDim := Nat.lt_succ_of_lt k.isLt
    set td := Acorn.RealSwiftTd.tdError inp.reward inp.gamma
      (Acorn.RealSwiftTd.sarsaBootstrapCosted cfg.sarsaCfg.traceMode
        cfg.sarsaCfg.targetEpsilon (ctrl.predictAllCosted inp.features).val inp.mask
        inp.action).val ctrl.vOld.value
    set dec := (unitInterval.saturate inp.gamma).mul
      (Acorn.RealSwiftTd.traceCoeff cfg.sarsaCfg.traceMode cfg.sarsaCfg.td.lambda.value
        inp.targetProb inp.behaviorProb)
    have hHead : (ctrl.step inp).1.heads.get ⟨0, cfg.maxActions.positive⟩ =
        (((ctrl.heads.get ⟨0, cfg.maxActions.positive⟩).firstLoopCosted td
          ctrl.vDelta.value dec .one).val.secondLoopCosted inp.features).val.1 := by
      simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.step,
        Acorn.RealSwiftTd.RealSwiftSarsaState.stepCosted, CostedWith.bind_val, CostedWith.op_val,
        CostedWith.mapVector_val]
      have hPos := w.iface.maxActions.positive
      set mapped := ctrl.heads.map
        (fun item => (item.firstLoopCosted td ctrl.vDelta.value dec .one).val)
      change (mapped.set 0 ((mapped[0]'hPos).secondLoopCosted inp.features).val.1 hPos)[0]'hPos = _
      rw [Vector.getElem_set_self hPos]
      dsimp only [mapped]; rw [Vector.getElem_map]; rfl
    rw [hHead]
    unfold Acorn.RealSwiftTd.RealSwiftTdState.secondLoopCosted
    simp only [CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.op_val]
    change ZeroSlot _ ((Vector.mapFinIdx _ _)[k.val]'hIdxLt)
    rw [Vector.getElem_mapFinIdx hIdxLt]
    have hPhiZ : inp.features[k.val]'hIdxLt = Binary32.zero := zeroBiasFeatures_latent_zero cfg k
    rw [hPhiZ]
    have hSecId : ∀ (ov : Bool) (sc ost : Binary32) (sl : Acorn.RealSwiftTd.Slot cfg.sarsaCfg.td),
        Acorn.RealSwiftTd.secondLoopSlot cfg.sarsaCfg.td ov sc ost sl Binary32.zero = sl := by
      intro ov sc ost sl; unfold Acorn.RealSwiftTd.secondLoopSlot
      have hZ : Acorn.RealSwiftTd.b32IsZero Binary32.zero = true := by decide
      rw [hZ, Bool.true_or]; rfl
    rw [hSecId]
    unfold Acorn.RealSwiftTd.RealSwiftTdState.firstLoopCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val,
      CostedWith.op_val, CostedWith.pure_val]
    change ZeroSlot _ (((ctrl.heads.get ⟨0, cfg.maxActions.positive⟩).slots.map _)[k.val]'hIdxLt)
    rw [Vector.getElem_map]
    exact firstLoopSlot_preserves_zeroSlot cfg.sarsaCfg.td td ctrl.vDelta.value dec hDFRaw
      ctrl.vDelta.legal.1 hDecF _ (hLat0 k)
private theorem tanhDeriv_finite_cold (h : Binary32) (hF : h.Finite) (hB : |numerical32 h| ≤ 1) :
    (Acorn.CompactTrunk.Activation.tanh.derivativeOfOutput h).Finite := by
  unfold Acorn.CompactTrunk.Activation.derivativeOfOutput
  have hWF := Conversion.widen_finite h hF
  have hWN := numerical_widen_exact h hF
  have hM : |numerical32 h| * |numerical32 h| ≤ 1 := by
    simpa only [mul_one] using mul_le_mul hB hB (abs_nonneg _) zero_le_one
  have hSq := binary64_mul_finite_error _ _ hWF hWF (by
    rw [hWN, abs_mul]; exact le_trans hM (by norm_num))
  have hSqB : |numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 2 := by
    have h2 := hSq.2; rw [hWN] at h2
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen h).mul (Conversion.widen h))) (numerical32 h * numerical32 h)
    rw [abs_mul] at hT
    exact le_trans (sub_le_iff_le_add'.mp (le_trans hT h2))
      (le_trans (add_le_add hM le_rfl) (by norm_num))
  have hOneF : Acorn.CompactTrunk.one64.Finite := by decide
  have hOneV : numerical64 Acorn.CompactTrunk.one64 = 1 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
  have hSubAbs : |1 - numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 3 := by
    have hT := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    rw [abs_one] at hT
    exact le_trans hT (le_trans (add_le_add le_rfl hSqB) (by norm_num))
  have hSub := binary64_sub_finite_error _ _ hOneF hSq.1 (by
    rw [hOneV]; exact le_trans hSubAbs (by norm_num))
  set sub64 := Acorn.CompactTrunk.one64.sub ((Conversion.widen h).mul (Conversion.widen h))
  have hSubB : |numerical64 sub64| ≤ 4 := by
    have hSub2 := hSub.2; rw [hOneV] at hSub2
    have hT := abs_sub_abs_le_abs_sub (numerical64 sub64)
      (1 - numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    exact le_trans (sub_le_iff_le_add'.mp (le_trans hT hSub2))
      (le_trans (add_le_add hSubAbs le_rfl) (by norm_num))
  exact narrow_finite_of_abs_lt sub64 hSub.1 (by
    have hR : |(numerical64 sub64 : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
      rw [← Rat.cast_abs]; exact le_trans (Rat.cast_le.mpr hSubB) (by norm_num)
    have h127 : (2 : ℝ) ^ (2 : Int) < (2 : ℝ) ^ (127 : Int) :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by decide : (2 : Int) < 127)
    have hC : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-24 : Int) :=
      le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl
        (zpow_le_zpow_right₀ one_le_two (by decide : (-24 : Int) ≤ 0))) (by norm_num))
    exact lt_of_le_of_lt hR (lt_of_lt_of_le h127
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (zpow_nonneg zero_le_two _))))
private theorem widen_zero_or_negZero (g : Binary32)
    (hg : g = Binary32.zero ∨ g = Binary32.zero.negate) :
    (Conversion.widen g).Finite ∧ numerical64 (Conversion.widen g) = 0 := by
  rcases hg with rfl | rfl <;> exact ⟨by decide, by decide⟩
private theorem defaultTrunk_traceZero_of_zero_or_neg (g : Binary32)
    (hg : g = Binary32.zero ∨ g = Binary32.zero.negate) :
    Acorn.CompactTrunk.updateTraceWord
      (Conversion.widen Acorn.CompactTrunk.Config.default.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight (Conversion.widen g) = Acorn.CompactTrunk.zeroWeight := by
  rcases hg with rfl | rfl <;> decide
private theorem defaultTrunk_traceZero64_of_zero_or_neg (g : Binary64)
    (hg : g = Binary64.ofUInt64 0 ∨ g = (Binary64.ofUInt64 0).negate) :
    Acorn.CompactTrunk.updateTraceWord
      (Conversion.widen Acorn.CompactTrunk.Config.default.traceDecay.value)
      Acorn.CompactTrunk.zeroWeight g = Acorn.CompactTrunk.zeroWeight := by
  rcases hg with rfl | rfl <;> decide
private theorem defaultTrunk_weightZero64_of_zero_or_neg (d : Binary64)
    (hd : d = Binary64.ofUInt64 0 ∨ d = (Binary64.ofUInt64 0).negate) :
    Bounded32.projectSymmetric Acorn.CompactTrunk.weightDomain
      (Conversion.narrow ((Conversion.widen Acorn.CompactTrunk.zeroWeight.value).add d)) =
      Acorn.CompactTrunk.zeroWeight := by
  rcases hd with rfl | rfl <;> decide
theorem trunk_step_zeroBias_forWire (w : WireInterface)
    (state : State (AgentConfig.forWire w)) (prev : PrevStep (AgentConfig.forWire w))
    (tdError : Binary32) (hZero : TrunkZeroBias state.trunk)
    (hW : ∀ k : Fin (AgentConfig.forWire w).latentDim,
      let wt := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value
      wt = Binary32.zero ∨ wt = Binary32.zero.negate)
    (hZ : prev.latent = Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent) :
    TrunkZeroBias (updateTrunkAndRtuCosted (AgentConfig.forWire w) state prev tdError).val.2 := by
  let cfg := AgentConfig.forWire w
  rw [updateTrunkAndRtu_trunk_eq]
  let dOut : Vector Binary32 cfg.trunkShape.outputDim :=
    (prevControlOutputGradCosted cfg state.control prev).val
  have hGrad : ∀ k : Fin cfg.trunkShape.outputDim,
      dOut[k]'k.isLt = Binary32.zero ∨ dOut[k]'k.isLt = Binary32.zero.negate := fun k =>
    prevControlOutputGrad_zero_or_negZero cfg state.control prev hW hZ ⟨k.val, k.isLt⟩
  have hXFin : ∀ j : Fin cfg.trunkShape.inputDim,
      ((finiteRtuFeatsToBinary32 prev.rtuFeats)[j]'j.isLt).Finite := fun j => by
    have hj : j.val < cfg.rtuFeatureDim := j.isLt
    exact (Vector.getElem_ofFn hj).symm ▸ (prev.rtuFeats.get ⟨j.val, hj⟩).finite
  have hHidFin := (AcornVerif.V2.CompactTrunk.compactTrunk_forwardWithCache_finite cfg.trunkCfg
    state.trunk (finiteRtuFeatsToBinary32 prev.rtuFeats) hXFin).2.1
  have hZ64F : Acorn.CompactTrunk.zero64.Finite := binary64_zero_finite
  have hZ640 : numerical64 Acorn.CompactTrunk.zero64 = 0 := binary64_zero_numerical
  refine Acorn.CompactTrunk.step_preserves_zeroBias_of cfg.trunkCfg state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) dOut tdError hZero
    (fun k => defaultTrunk_traceZero_of_zero_or_neg (dOut[k]'k.isLt) (hGrad k))
    (fun i => ?_) (fun eIn eB eOut eOB => ?_)
  · have hFold : ∀ (items : List (Fin cfg.trunkShape.outputDim)) (acc : Binary64),
        acc.Finite → numerical64 acc = 0 →
        let out := items.foldl (fun a k => a.add
          ((Conversion.widen (dOut[k]'k.isLt)).mul
            (Conversion.widen ((state.trunk.wOut[k]'k.isLt)[i]'i.isLt).value))) acc
        out.Finite ∧ numerical64 out = 0 := by
      intro items; induction items with
      | nil => intro acc hF h0; exact ⟨hF, h0⟩
      | cons k rest ih =>
        intro acc hF h0; rw [List.foldl_cons]
        have hGW := widen_zero_or_negZero (dOut[k]'k.isLt) (hGrad k)
        have hM := b64_mul_zero_l _ (Conversion.widen
            ((state.trunk.wOut[k]'k.isLt)[i]'i.isLt).value) hGW.1
          (Conversion.widen_finite _ ((state.trunk.wOut[k]'k.isLt)[i]'i.isLt).legal.1) hGW.2
        have hA := b64_add_zero_zero acc _ hF hM.1 h0 hM.2
        exact ih _ hA.1 hA.2
    have hSum := hFold (List.finRange cfg.trunkShape.outputDim)
      Acorn.CompactTrunk.zero64 hZ64F hZ640
    have hAct : cfg.trunkCfg.activation = .tanh := rfl
    have hDF : (Conversion.widen (cfg.trunkCfg.activation.derivativeOfOutput
        ((Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg state.trunk
          (finiteRtuFeatsToBinary32 prev.rtuFeats)).hidden[i]'i.isLt))).Finite := by
      rw [hAct]
      exact Conversion.widen_finite _ (tanhDeriv_finite_cold _ (hHidFin i).1 (hHidFin i).2)
    have hMul := b64_mul_zero_l _ _ hSum.1 hDF hSum.2
    have hTD : cfg.trunkCfg.traceDecay.value =
        Acorn.CompactTrunk.Config.default.traceDecay.value := rfl
    rw [hTD]
    exact defaultTrunk_traceZero64_of_zero_or_neg _ (b64_zero_or_negZero _ hMul.1 hMul.2)
  · have hTr := AcornVerif.V2.CompactTrunk.tracesL1_finite_and_nonneg eIn eB eOut eOB
    have hScF := AcornVerif.V2.CompactTrunk.obgdSignedScale64_finite
      (alpha := cfg.trunkCfg.stepSize) (kappa := cfg.trunkCfg.obgdKappa) (delta := tdError)
      (traceL1 := Acorn.CompactTrunk.tracesL1 eIn eB eOut eOB) hTr.1 hTr.2.1 hTr.2.2
    have hWZ := widen_zero_or_negZero Acorn.CompactTrunk.zeroWeight.value (Or.inl rfl)
    have hM := b64_mul_zero_r _ (Conversion.widen Acorn.CompactTrunk.zeroWeight.value) hScF
      hWZ.1 hWZ.2
    unfold Acorn.CompactTrunk.updateWeightWord
    exact defaultTrunk_weightZero64_of_zero_or_neg _ (b64_zero_or_negZero _ hM.1 hM.2)

theorem controlStepInput_mk_eq {d : Nat} {m : Word.Count}
    {f1 f2 : Vector Binary32 d} {mask : ActionMask m} {a1 a2 : Fin m.word.toNat}
    {r g t1 t2 b1 b2 : Binary32}
    (hf : f1 = f2) (ha : a1 = a2) (ht : t1 = t2) (hb : b1 = b2) :
    (⟨f1, mask, a1, r, g, t1, b1⟩ : Acorn.RealSwiftTd.ControlStepInput d m) =
      ⟨f2, mask, a2, r, g, t2, b2⟩ := by
  subst hf; subst ha; subst ht; subst hb; rfl

end AcornVerif.V2.AgentV2SensitivityColdCtrl
