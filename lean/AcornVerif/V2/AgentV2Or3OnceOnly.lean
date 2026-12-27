module

public import AcornVerif.CsluOnceOnly
public import AcornVerif.V2.AgentV2Core

@[expose] public section

namespace AcornVerif.V2.AgentV2Or3OnceOnly

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu Acorn.Or2 Acorn.Or3
open AcornVerif.CsluOnceOnly

private theorem costedBind_val {σ α β : Type} (first : CostedWith σ α)
    (next : α → CostedWith σ β) :
    (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_val first next

private theorem foldNatRec_indexed {α : Type} (P : Nat → α → Prop) (rem i : Nat) (acc : α)
    (f : α → Nat → α) (hInit : P i acc) (hStep : ∀ k a, P k a → P (k + 1) (f a k)) :
    P (i + rem) (foldNatRec rem i acc f) := by
  induction rem generalizing i acc with
  | zero =>
    unfold foldNatRec
    simpa only [Nat.add_zero] using hInit
  | succ rem ih =>
    unfold foldNatRec
    have hNext := ih (i + 1) (f acc i) (hStep i acc hInit)
    have hEq : i + 1 + rem = i + (rem + 1) := by omega
    rwa [hEq] at hNext

private theorem foldNatCosted_cslu_indexed {α : Type} (P : Nat → α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith CsluSite α) (hInit : P 0 init)
    (hStep : ∀ k a, P k a → P (k + 1) (f a k).val) :
    P n (foldNatCosted n init f).val := by
  rw [foldNatCosted_val]
  unfold foldNat
  simpa only [Nat.zero_add] using
    foldNatRec_indexed P n 0 init (fun a k => (f a k).val) hInit hStep

private theorem findSome?_range_unique {α : Type} (f : Nat → Option α) (n k : Nat) (y : α)
    (hk : k < n) (hHit : f k = some y) (hOther : ∀ j, j < n → j ≠ k → f j = none) :
    (List.range n).findSome? f = some y := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.findSome?_append]
    by_cases hEq : k = m
    · subst hEq
      have hNone : (List.range k).findSome? f = none := by
        rw [List.findSome?_eq_none_iff]
        intro j hj
        have hJm := List.mem_range.mp hj
        exact hOther j (by omega) (by omega)
      rw [hNone]
      simp [hHit]
    · have hkLt : k < m := by omega
      rw [ih hkLt (fun j hj hNe => hOther j (by omega) hNe)]
      rfl

private theorem findChangedU32_none (pre post : Array UInt32) (uStart count : Nat)
    (hEq : ∀ u, uStart ≤ u → u < uStart + count →
      Acorn.Cslu.getU32 post u = Acorn.Cslu.getU32 pre u) :
    findChangedU32 pre post uStart count = none := by
  unfold findChangedU32
  rw [List.findSome?_eq_none_iff]
  intro idx hMem
  have hLt := List.mem_range.mp hMem
  simp [hEq (uStart + idx) (by omega) (by omega)]

private theorem findChangedU32_unique (pre post : Array UInt32) (uStart count u0 : Nat)
    (hLo : uStart ≤ u0) (hHi : u0 < uStart + count)
    (hDiff : Acorn.Cslu.getU32 post u0 ≠ Acorn.Cslu.getU32 pre u0)
    (hOther : ∀ u, uStart ≤ u → u < uStart + count → u ≠ u0 →
      Acorn.Cslu.getU32 post u = Acorn.Cslu.getU32 pre u) :
    findChangedU32 pre post uStart count = some u0 := by
  unfold findChangedU32
  have hkLt : u0 - uStart < count := by omega
  have hAdd : uStart + (u0 - uStart) = u0 := by omega
  refine findSome?_range_unique _ count (u0 - uStart) u0 hkLt ?_ ?_
  · dsimp only
    rw [hAdd]
    simp [hDiff]
  · intro j hj hNe
    dsimp only
    have hEq := hOther (uStart + j) (by omega) (by omega) (by omega)
    simp [hEq]

private theorem uint32_add_one_ne (x : UInt32) : x + 1 ≠ x := by
  intro h
  have hNat := congrArg UInt32.toNat h
  simp only [UInt32.toNat_add, UInt32.toNat_one] at hNat
  have hLt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  omega

private theorem cslu_getU32_setU32_self (arr : Array UInt32) (u : Nat) (v : UInt32)
    (hu : u < arr.size) : Acorn.Cslu.getU32 (Acorn.Cslu.setU32 arr u v) u = v := by
  unfold Acorn.Cslu.setU32 Acorn.Cslu.getU32
  simp only [hu, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem cslu_getU32_setU32_ne (arr : Array UInt32) (u i : Nat) (v : UInt32) (hNe : i ≠ u) :
    Acorn.Cslu.getU32 (Acorn.Cslu.setU32 arr u v) i = Acorn.Cslu.getU32 arr i := by
  unfold Acorn.Cslu.setU32 Acorn.Cslu.getU32
  split
  · rename_i hu
    by_cases hi : i < arr.size
    · have hi' : i < (arr.set u v hu).size := by rw [Array.size_set]; exact hi
      simp only [hi, hi', ↓reduceDIte]
      exact Array.getElem_set_ne hu hi (Ne.symm hNe)
    · have hi' : ¬ i < (arr.set u v hu).size := by rw [Array.size_set]; exact hi
      simp only [hi, hi', ↓reduceDIte]
  · rfl

private theorem findBankPoolVictim_range (ops : CsluOps) (cfg : Acorn.Cslu.Config)
    (actCount uStart count : Nat) (betaNl : Array Binary32) (st : Acorn.R2A2Cap.UnitStats)
    (u : Nat)
    (hSome : (findBankPoolVictimCosted ops cfg actCount uStart count betaNl st).val = some u) :
    uStart ≤ u ∧ u < uStart + count := by
  unfold findBankPoolVictimCosted at hSome
  simp only [costedBind_val, CostedWith.op_val] at hSome
  rcases Option.map_eq_some_iff.mp hSome with ⟨v, hV, rfl⟩
  have hInv :
      ∀ (f : Option (Nat × Int) → Nat → CostedWith CsluSite (Option (Nat × Int))),
      (∀ k best? v', (f best? k).val = some v' → v'.1 = uStart + k ∨ best? = some v') →
      ∀ v', (foldNatCosted count (none : Option (Nat × Int)) f).val = some v' →
        uStart ≤ v'.1 ∧ v'.1 < uStart + count := by
    intro f hf
    exact foldNatCosted_cslu_indexed
      (fun k (best? : Option (Nat × Int)) =>
        ∀ v', best? = some v' → uStart ≤ v'.1 ∧ v'.1 < uStart + k)
      count none f (fun _ h => by cases h)
      (fun k best? hPrev v' hNext => by
        rcases hf k best? v' hNext with hEq | hOld
        · omega
        · have hB := hPrev v' hOld
          omega)
  refine hInv _ (fun k best? v' hNext => ?_) v hV
  simp only [CostedWith.op_val] at hNext
  split at hNext
  · cases hBest : best? with
    | none =>
      rw [hBest] at hNext
      cases hNext
      exact Or.inl rfl
    | some p =>
      rw [hBest] at hNext
      dsimp only at hNext
      split at hNext
      · cases hNext
        exact Or.inl rfl
      · exact Or.inr hNext
  · exact Or.inr hNext

private theorem updatePool1Backprop_bankResetCnt (cfg : Acorn.Cslu.Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cr : CrossExtra) (obs prevH : Array Binary32)
    (u : Nat) (dVal dGate vNew : Binary32) :
    (updatePool1BackpropCosted defaultCsluOps cfg sp cr obs prevH u dVal dGate
        vNew).val.2.bankResetCnt = cr.bankResetCnt := by
  unfold updatePool1BackpropCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem updateBankBackprop_bankResetCnt {actCount : Nat} (cfg : Acorn.Cslu.Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cr : CrossExtra) (oldWNl : Array Binary32)
    (pr : CsluPrevRecord actCount) (td : Binary32) :
    (updateBankBackpropCosted defaultCsluOps cfg sp cr oldWNl pr td).val.2.bankResetCnt =
      cr.bankResetCnt := by
  unfold updateBankBackpropCosted
  dsimp only
  refine foldNatCosted_cslu_indexed
    (fun _ (acc : Acorn.R2A2Cap.SparseParams × CrossExtra) =>
      acc.2.bankResetCnt = cr.bankResetCnt)
    cfg.baseCfg.bankSize (sp, cr) _ rfl
    (fun _ acc hPrev => by
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact hPrev
      · rw [CostedWith.ite_val]
        split
        · exact (updatePool1Backprop_bankResetCnt _ _ _ _ _ _ _ _ _).trans hPrev
        · simp only [costedBind_val, CostedWith.op_val]
          exact hPrev)

private theorem learnFromPrevCslu_bankResetCnt_and_cfg {w : WireInterface}
    (state : CsluState w) (pr : CsluPrevRecord w.iface.maxActions.word.toNat)
    (rew qAct : Binary32) :
    (learnFromPrevCsluCosted defaultCsluOps defaultProposerOps state pr rew
        qAct).val.cross.bankResetCnt = state.cross.bankResetCnt ∧
      (learnFromPrevCsluCosted defaultCsluOps defaultProposerOps state pr rew qAct).val.cfg =
        state.cfg := by
  unfold learnFromPrevCsluCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact ⟨updateBankBackprop_bankResetCnt _ _ _ _ _ _, trivial⟩

private theorem resetPool1Unit_bankResetCnt (cfg : Acorn.Cslu.Config) (actCount u : Nat)
    (urRng : Acorn.Rng.Xoshiro256) (hd : Acorn.R2A2Cap.ReadoutParams)
    (sp : Acorn.R2A2Cap.SparseParams) (cr : CrossExtra) (prop : ProposerState) :
    (resetPool1UnitCosted defaultCsluOps cfg actCount u urRng hd sp cr
        prop).val.2.2.bankResetCnt = cr.bankResetCnt := by
  unfold resetPool1UnitCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem runBankGtPool_bankResetCnt {w : WireInterface} (state : CsluState w)
    (uStart count : Nat) (accrual : Binary32) (isCross : Bool) :
    let res := (runBankGtPoolCosted defaultCsluOps state uStart count accrual isCross).val
    (res.2.2 = none → res.1.cross.bankResetCnt = state.cross.bankResetCnt) ∧
      (∀ u, res.2.2 = some u →
        uStart ≤ u ∧ u < uStart + count ∧
          res.1.cross.bankResetCnt =
            Acorn.Cslu.setU32 state.cross.bankResetCnt u
              (Acorn.Cslu.getU32 state.cross.bankResetCnt u + 1)) := by
  unfold runBankGtPoolCosted
  dsimp only
  generalize (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((admitNonneg32 accrual).add
        (admitNonneg32
          (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
    else admitNonneg32 accrual) = acc1
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · rw [costedBind_val]
    cases hVic : (findBankPoolVictimCosted defaultCsluOps state.cfg w.iface.maxActions.word.toNat
        uStart count state.head.betaNl state.stats).val with
    | none =>
      rw [CostedWith.op_val]
      exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some v =>
      have hRange := findBankPoolVictim_range defaultCsluOps state.cfg w.iface.maxActions.word.toNat
        uStart count state.head.betaNl state.stats v hVic
      have hCrEq :
          (CostedWith.ite isCross
            (fun _ => resetPool1UnitCosted defaultCsluOps state.cfg w.iface.maxActions.word.toNat v
              (Acorn.Rng.Xoshiro256.seed
                (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (v.toUInt64 <<< 32) ^^^
                  (Acorn.Cslu.getU32 state.cross.bankResetCnt v + 1).toUInt64))
              (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg
                w.iface.maxActions.word.toNat v (getB32 state.stats.fMean v) state.head).val
              state.sparse state.cross state.prop)
            (fun _ => CostedWith.bind
              (replaceGtSparseCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg v
                state.sparse
                (Acorn.Rng.Xoshiro256.seed
                  (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (v.toUInt64 <<< 32) ^^^
                    (Acorn.Cslu.getU32 state.cross.bankResetCnt v + 1).toUInt64)))
              fun x => CostedWith.op .gtReplace
                ((replaceGtHeadCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg
                  w.iface.maxActions.word.toNat v (getB32 state.stats.fMean v) state.head).val,
                  x.1, state.cross))).val.2.2.bankResetCnt = state.cross.bankResetCnt := by
        rw [CostedWith.ite_val]
        split
        · exact resetPool1Unit_bankResetCnt _ _ _ _ _ _ _ _
        · simp only [costedBind_val, CostedWith.op_val]
      simp only [costedBind_val, CostedWith.op_val]
      refine ⟨fun h => (by cases h), fun u hEq => ?_⟩
      cases Option.some.inj hEq
      exact ⟨hRange.1, hRange.2, by rw [hCrEq]⟩

private theorem crossBindPool1_bankResetCnt (cfg : Acorn.Cslu.Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cr : CrossExtra)
    (rankUtil : Array Binary32) (prop : ProposerState) :
    (crossBindPool1Costed cfg sp cr rankUtil prop).val.2.bankResetCnt = cr.bankResetCnt := by
  unfold crossBindPool1Costed
  dsimp only
  rw [CostedWith.ite_val]
  split
  · refine foldNatCosted_cslu_indexed
      (fun _ (acc : Acorn.R2A2Cap.SparseParams × CrossExtra) =>
        acc.2.bankResetCnt = cr.bankResetCnt)
      (cfg.baseCfg.bankSize / 2) (sp, cr) _ rfl
      (fun _ acc hPrev => by
        rw [CostedWith.op_val]
        split
        · split
          · exact hPrev
          · exact hPrev
        · exact hPrev)
  · rw [CostedWith.op_val]

private theorem recSlotAndCrossGtStep_bankResetCnt {w : WireInterface} (state : CsluState w) :
    (recSlotAndCrossGtStepCosted defaultProposerOps state).val.cross.bankResetCnt =
      state.cross.bankResetCnt := by
  unfold recSlotAndCrossGtStepCosted
  simp only [costedBind_val, CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]
    split
    · exact crossBindPool1_bankResetCnt _ _ _ _ _
    · rfl
  · simp only [CostedWith.op_val]

private theorem recUnitGtStep_bankResetCnt {w : WireInterface} (state : CsluState w) :
    (recUnitGtStepCosted defaultCsluOps state).val.cross.bankResetCnt =
      state.cross.bankResetCnt := by
  unfold recUnitGtStepCosted
  simp only [costedBind_val, CostedWith.ite_val]
  split <;> simp only [CostedWith.op_val]

theorem stepCorePostLearn_prev_eq_findChanged (w : WireInterface)
    (st2 : Acorn.Cslu.WireState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hBrcSz : st2.cross.bankResetCnt.size = st2.cfg.baseCfg.bankSize) :
    let res := (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w st2
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val
    let halfB := st2.cfg.baseCfg.bankSize / 2
    let rep0? := findChangedU32 st2.cross.bankResetCnt res.2.cross.bankResetCnt 0 halfB
    let rep1? := findChangedU32 st2.cross.bankResetCnt res.2.cross.bankResetCnt
      halfB (st2.cfg.baseCfg.bankSize - halfB)
    let (f1, p1, q1) := match rep0? with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    let (f2, p2, q2) := match rep1? with
      | none => (f1, p1, q1)
      | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
    res.2.prev = some
      { base := { obs := obs, feats := f2, pPre := p2, qPre := q2, action := act, qVal := qAct }
        prevH := res.2.mem.dyn.hCur } := by
  unfold stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  set rec3 := (recAdvanceTracesCosted defaultCsluOps st2.cfg st2.mem obs fwdG fwdV fwdHNext).val
  set gBcast := (pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  set prop3 := (proposerAdvanceTracesCosted defaultCsluOps st2.cfg st2.prop obs gBcast).val
  set stats3 := (updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
    st2.head.wNl feats rec3.dyn.hCur st2.stats).val
  set st3 : CsluState w :=
    { st2 with mem := rec3, prop := prop3, stats := stats3, stepCount := st2.stepCount + 1 }
  set halfB := st3.cfg.baseCfg.bankSize / 2
  set r0 := (runBankGtPoolCosted defaultCsluOps st3 0 halfB st3.gtAccrualP0 false).val
  set st4 := r0.1
  set acc0' := r0.2.1
  set rep0? := r0.2.2
  set r1 := (runBankGtPoolCosted defaultCsluOps { st4 with gtAccrualP0 := acc0' }
    halfB (st3.cfg.baseCfg.bankSize - halfB) st4.gtAccrualP1 true).val
  set st5 := r1.1
  set acc1' := r1.2.1
  set rep1? := r1.2.2
  set st6 := (recSlotAndCrossGtStepCosted defaultProposerOps { st5 with gtAccrualP1 := acc1' }).val
  set st7 := (recUnitGtStepCosted defaultCsluOps st6).val
  have hSt7Brc : st7.cross.bankResetCnt = st5.cross.bankResetCnt :=
    (recUnitGtStep_bankResetCnt st6).trans (recSlotAndCrossGtStep_bankResetCnt _)
  have hR0 := runBankGtPool_bankResetCnt st3 0 halfB st3.gtAccrualP0 false
  have hR1 := runBankGtPool_bankResetCnt { st4 with gtAccrualP0 := acc0' }
    halfB (st3.cfg.baseCfg.bankSize - halfB) st4.gtAccrualP1 true
  have hRep0 : findChangedU32 st2.cross.bankResetCnt st7.cross.bankResetCnt 0 halfB = rep0? := by
    rw [hSt7Brc]
    have hPool1PreserveLow : ∀ u, u < halfB →
        Acorn.Cslu.getU32 st5.cross.bankResetCnt u =
          Acorn.Cslu.getU32 st4.cross.bankResetCnt u := by
      intro u hu
      cases h1 : rep1? with
      | none => rw [hR1.1 h1]
      | some v1 =>
        rcases hR1.2 v1 h1 with ⟨hvLo, _, hEq1⟩
        rw [hEq1]
        exact cslu_getU32_setU32_ne _ v1 u _ (by omega)
    cases h0 : rep0? with
    | none =>
      refine findChangedU32_none _ _ 0 halfB fun u _ hu => ?_
      rw [hPool1PreserveLow u (by omega), hR0.1 h0]
    | some v0 =>
      rcases hR0.2 v0 h0 with ⟨hvLo, hvHi, hEq0⟩
      refine findChangedU32_unique _ _ 0 halfB v0 hvLo hvHi ?_ ?_
      · rw [hPool1PreserveLow v0 (by omega), hEq0,
          cslu_getU32_setU32_self _ v0 _
            (by
              have hSz3 : st3.cfg.baseCfg.bankSize = st2.cfg.baseCfg.bankSize := rfl
              change v0 < st2.cross.bankResetCnt.size
              rw [hBrcSz]; omega)]
        exact uint32_add_one_ne _
      · intro u _ hu hNe
        rw [hPool1PreserveLow u (by omega), hEq0, cslu_getU32_setU32_ne _ v0 u _ hNe]
  have hRep1 : findChangedU32 st2.cross.bankResetCnt st7.cross.bankResetCnt
      halfB (st3.cfg.baseCfg.bankSize - halfB) = rep1? := by
    rw [hSt7Brc]
    have hPool0PreserveHi : ∀ u, halfB ≤ u →
        Acorn.Cslu.getU32 st4.cross.bankResetCnt u =
          Acorn.Cslu.getU32 st2.cross.bankResetCnt u := by
      intro u hu
      cases h0 : rep0? with
      | none => rw [hR0.1 h0]
      | some v0 =>
        rcases hR0.2 v0 h0 with ⟨_, hvHi, hEq0⟩
        rw [hEq0]
        exact cslu_getU32_setU32_ne _ v0 u _ (by omega)
    have hSt4Sz : st4.cross.bankResetCnt.size = st3.cfg.baseCfg.bankSize := by
      cases h0 : rep0? with
      | none => rw [hR0.1 h0]; exact hBrcSz
      | some v0 =>
        rcases hR0.2 v0 h0 with ⟨_, _, hEq0⟩
        rw [hEq0, Acorn.Cslu.setU32_size]; exact hBrcSz
    cases h1 : rep1? with
    | none =>
      refine findChangedU32_none _ _ halfB (st3.cfg.baseCfg.bankSize - halfB) fun u hu _ => ?_
      rw [hR1.1 h1, hPool0PreserveHi u hu]
    | some v1 =>
      rcases hR1.2 v1 h1 with ⟨hvLo, hvHi, hEq1⟩
      refine findChangedU32_unique _ _ halfB (st3.cfg.baseCfg.bankSize - halfB) v1 hvLo hvHi ?_ ?_
      · rw [hEq1, cslu_getU32_setU32_self _ v1 _ (by rw [hSt4Sz]; omega),
          hPool0PreserveHi v1 hvLo]
        exact uint32_add_one_ne _
      · intro u hu _ hNe
        rw [hEq1, cslu_getU32_setU32_ne _ v1 u _ hNe, hPool0PreserveHi u hu]
  exact congrArg₂ (fun r0? r1? : Option Nat =>
    let (f1, p1, q1) := match r0? with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    let (f2, p2, q2) := match r1? with
      | none => (f1, p1, q1)
      | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
    some (CsluPrevRecord.mk (PrevRecord.mk obs f2 p2 q2 act qAct) st7.mem.dyn.hCur))
    hRep0.symm hRep1.symm

private theorem or2PostLearn_prev_eq (cfg : Or2Config) (st : Or2State) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32) :
    (or2PostLearnCosted cfg st cur hasPrev pa rewNorm td).val.prev =
      { prevFeats := cur.curFeats, prevToks := cur.curToks, prevScal := cur.curScal } := by
  unfold or2PostLearnCosted
  rw [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]
  · simp only [costedBind_val, CostedWith.op_val]

private theorem csluOr2Or3SelectStage_action_allowed (w : WireInterface)
    (cslu : Acorn.Cslu.WireState w) (qOut qMf : Array Binary32)
    (available : ActionMask w.iface.maxActions) :
    available.allowed[(csluOr2Or3SelectStageCosted w cslu qOut qMf available).val.action] =
      true := by
  unfold csluOr2Or3SelectStageCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val, CostedWith.ite_val,
    CostedWith.pure_val, firstLegalCosted_val]
  split
  · assumption
  · exact available.firstLegal_allowed

private theorem csluOr2Or3SelectStage_qMfAct (w : WireInterface)
    (cslu : Acorn.Cslu.WireState w) (qOut qMf : Array Binary32)
    (available : ActionMask w.iface.maxActions) :
    (csluOr2Or3SelectStageCosted w cslu qOut qMf available).val.qMfAct =
      getB32 qMf (csluOr2Or3SelectStageCosted w cslu qOut qMf available).val.action.val := by
  unfold csluOr2Or3SelectStageCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem csluOr2Or3LearnStage_bankResetCnt_and_cfg (w : WireInterface)
    (cslu : Acorn.Cslu.WireState w) (or2 : Or2State) (or2Cur : Or2StepCache)
    (rew : CsluOr2Or3RewCtx) (sel : CsluOr2Or3SelectOut w.iface.maxActions) :
    let out := (csluOr2Or3LearnStageCosted w cslu or2 or2Cur rew sel).val
    out.1.cross.bankResetCnt = cslu.cross.bankResetCnt ∧
    out.1.cfg = cslu.cfg ∧
    out.2.prev =
      { prevFeats := or2Cur.curFeats, prevToks := or2Cur.curToks, prevScal := or2Cur.curScal } := by
  dsimp only
  unfold csluOr2Or3LearnStageCosted
  cases hPrev : cslu.prev with
  | none =>
    simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact ⟨trivial, trivial, or2PostLearn_prev_eq _ _ _ _ _ _ _⟩
  | some pr =>
    simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    have hL := learnFromPrevCslu_bankResetCnt_and_cfg
      { cslu with actRng := sel.rng1, sigmaR := rew.sigmaR' } pr rew.rewNorm sel.qMfAct
    rw [hPrev] at hL
    exact ⟨hL.1, hL.2, or2PostLearn_prev_eq _ _ _ _ _ _ _⟩

private theorem legalAct_eq_of_allowed {w : WireInterface}
    (mask : ActionMask w.iface.maxActions) (a b : Fin w.iface.maxActions.word.toNat)
    (hEq : a = b) (hAllow : mask.allowed[b] = true) :
    (if mask.allowed[a] = true then a else mask.firstLegal) = b := by
  subst hEq
  simp only [hAllow, ↓reduceIte]

theorem csluOr2Or3Step_prev_eq_findChanged (w : WireInterface)
    (s : CsluOr2Or3State w) (p : PolyPercept w.iface)
    (hBrcSz : s.cslu.cross.bankResetCnt.size = s.cslu.cfg.baseCfg.bankSize) :
    let raw := csluOr2Or3Step w s p
    let fwd := (csluForwardStageCosted w s.cslu p.obs).val
    let or2Pre := (or2PreLearnCosted (Or2Config.forWire w) s.or2 p.obs).val
    let qMf := (addAllocQCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2.curFeats fwd.qBase).val
    let halfB := s.cslu.cfg.baseCfg.bankSize / 2
    let rep0? := findChangedU32 s.cslu.cross.bankResetCnt raw.2.cslu.cross.bankResetCnt 0 halfB
    let rep1? := findChangedU32 s.cslu.cross.bankResetCnt raw.2.cslu.cross.bankResetCnt
      halfB (s.cslu.cfg.baseCfg.bankSize - halfB)
    let (f1, p1, q1) := match rep0? with
      | none => (fwd.feats, fwd.pPre, fwd.qPre)
      | some u => (setB32 fwd.feats u .zero, setB32 fwd.pPre u .zero, setB32 fwd.qPre u .zero)
    let (f2, p2, q2) := match rep1? with
      | none => (f1, p1, q1)
      | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
    raw.2.cslu.prev = some
      { base :=
          { obs := fwd.obs, feats := f2, pPre := p2, qPre := q2,
            action := raw.1, qVal := getB32 qMf raw.1.val }
        prevH := raw.2.cslu.mem.dyn.hCur } ∧
    raw.2.or2.prev =
      { prevFeats := or2Pre.2.curFeats, prevToks := or2Pre.2.curToks,
        prevScal := or2Pre.2.curScal } := by
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val, CostedWith.ite_val,
    CostedWith.pure_val, firstLegalCosted_val]
  set rew := csluOr2Or3ComputeRewCtx w s.cslu (admitCsluOp defaultCsluOps p.reward)
  set fwd := (csluForwardStageCosted w s.cslu p.obs).val
  set or2Pre := (or2PreLearnCosted (Or2Config.forWire w) s.or2 p.obs).val
  set qMf := (addAllocQCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2.curFeats fwd.qBase).val
  set pre := (or3PrePlanCosted (Or3Config.forWire w) s.or3 or2Pre.1.chan or2Pre.1.prev.prevToks
    or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf).val
  set sel := (csluOr2Or3SelectStageCosted w s.cslu pre.qVals qMf p.available).val
  set lrn := (csluOr2Or3LearnStageCosted w s.cslu or2Pre.1 or2Pre.2 rew sel).val
  have hLrn := csluOr2Or3LearnStage_bankResetCnt_and_cfg w s.cslu or2Pre.1 or2Pre.2 rew sel
  have hSelAllow := csluOr2Or3SelectStage_action_allowed w s.cslu pre.qVals qMf p.available
  have hSelQ := csluOr2Or3SelectStage_qMfAct w s.cslu pre.qVals qMf p.available
  have hPostFst :
      (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w lrn.1 fwd.obs fwd.fwdG fwd.fwdV
        fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action sel.qMfAct).val.1 = sel.action := by
    unfold stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
  have hActEq :
      (if p.available.allowed[(stepCorePostLearnCosted defaultCsluOps defaultProposerOps w lrn.1
          fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action
          sel.qMfAct).val.1] = true then
        (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w lrn.1
          fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action
          sel.qMfAct).val.1
      else p.available.firstLegal) = sel.action :=
    legalAct_eq_of_allowed p.available _ sel.action hPostFst hSelAllow
  have hPost := stepCorePostLearn_prev_eq_findChanged w lrn.1 fwd.obs fwd.fwdG fwd.fwdV
    fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action sel.qMfAct
    (by rw [hLrn.1, hLrn.2.1]; exact hBrcSz)
  dsimp only at hPost ⊢
  rw [hLrn.1, hLrn.2.1] at hPost
  refine ⟨?_, hLrn.2.2⟩
  rw [hActEq, ← hSelQ]
  exact hPost

def AllocSameExceptH (a1 a2 : Or2AllocTable) : Prop :=
  a1.allocKey = a2.allocKey ∧
  a1.allocOcc = a2.allocOcc ∧
  a1.allocLru = a2.allocLru ∧
  a1.wAlloc = a2.wAlloc ∧
  a1.betaAlloc = a2.betaAlloc ∧
  a1.vAlloc = a2.vAlloc ∧
  a1.diagAllocEvictions = a2.diagAllocEvictions

private theorem or2FoldNatRec_rel {α β : Type} (R : α → β → Prop) :
    ∀ (rem i : Nat) (a : α) (b : β)
      (f1 : α → Nat → CostedWith Or2Site α) (f2 : β → Nat → CostedWith Or2Site β),
      R a b → (∀ x y k, R x y → R (f1 x k).val (f2 y k).val) →
      R (or2FoldNatRecCosted rem i a f1).val (or2FoldNatRecCosted rem i b f2).val
  | 0, _, a, b, _, _, h0, _ => by
    unfold or2FoldNatRecCosted
    simpa only [CostedWith.op_val] using h0
  | rem + 1, i, a, b, f1, f2, h0, hS => by
    unfold or2FoldNatRecCosted
    rw [CostedWith.charge_val, CostedWith.charge_val, costedBind_val, costedBind_val]
    exact or2FoldNatRec_rel R rem (i + 1) _ _ f1 f2 (hS a b i h0) hS

private theorem or2FoldNat_rel {α β : Type} (R : α → β → Prop) (n : Nat) (a : α) (b : β)
    (f1 : α → Nat → CostedWith Or2Site α) (f2 : β → Nat → CostedWith Or2Site β)
    (h0 : R a b) (hS : ∀ x y k, R x y → R (f1 x k).val (f2 y k).val) :
    R (or2FoldNatCosted n a f1).val (or2FoldNatCosted n b f2).val :=
  or2FoldNatRec_rel R n 0 a b f1 f2 h0 hS

private theorem scanAllocWays_eq_of_same {a1 a2 : Or2AllocTable} (baseIdx : Nat) (kh : UInt64)
    (h : AllocSameExceptH a1 a2) :
    scanAllocWays a1 baseIdx kh = scanAllocWays a2 baseIdx kh := by
  unfold scanAllocWays
  rw [h.1, h.2.1, h.2.2.1]

private theorem resetAllocEntry_eq_of_same (wA bA hA1 hA2 vA : Array Binary32)
    (off stride : Nat) (betaInit : Binary32) :
    let r1 := (resetAllocEntryCosted wA bA hA1 vA off stride betaInit).val
    let r2 := (resetAllocEntryCosted wA bA hA2 vA off stride betaInit).val
    r1.wAlloc = r2.wAlloc ∧ r1.betaAlloc = r2.betaAlloc ∧ r1.vAlloc = r2.vAlloc := by
  unfold resetAllocEntryCosted
  exact or2FoldNat_rel
    (fun (x y : AllocResetAcc) =>
      x.wAlloc = y.wAlloc ∧ x.betaAlloc = y.betaAlloc ∧ x.vAlloc = y.vAlloc)
    stride (AllocResetAcc.mk wA bA hA1 vA) (AllocResetAcc.mk wA bA hA2 vA) _ _
    ⟨rfl, rfl, rfl⟩
    (fun x y k hxy => by
      rcases hxy with ⟨hw, hb, hv⟩
      simp only [CostedWith.op_val, hw, hb, hv, and_self])

private theorem allocLookupOrEvict_rel (cfg : Or2Config) {a1 a2 : Or2AllocTable}
    (stepIdx kh : UInt64) (h : AllocSameExceptH a1 a2) :
    let r1 := (allocLookupOrEvictCosted cfg a1 stepIdx kh).val
    let r2 := (allocLookupOrEvictCosted cfg a2 stepIdx kh).val
    AllocSameExceptH r1.alloc r2.alloc ∧ r1.entry = r2.entry := by
  dsimp only
  unfold allocLookupOrEvictCosted
  dsimp only
  rw [scanAllocWays_eq_of_same _ _ h]
  rw [CostedWith.ite_val, CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]
    exact ⟨⟨h.1, h.2.1, by rw [h.2.2.1], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, trivial⟩
  · simp only [costedBind_val, CostedWith.op_val]
    rcases h with ⟨hk, ho, hl, hw, hb, hv, he⟩
    rw [hk, ho, hl, hw, hb, hv, he]
    have hr := resetAllocEntry_eq_of_same a2.wAlloc a2.betaAlloc a1.hAlloc a2.hAlloc a2.vAlloc
      (((((kh &&& (max 1 cfg.allocSets - 1).toUInt64).toNat % max 1 cfg.allocSets) * allocWays) +
        if (scanAllocWays a2 (((kh &&& (max 1 cfg.allocSets - 1).toUInt64).toNat %
            max 1 cfg.allocSets) * allocWays) kh).hasEmpty then
          (scanAllocWays a2 (((kh &&& (max 1 cfg.allocSets - 1).toUInt64).toNat %
            max 1 cfg.allocSets) * allocWays) kh).emptyWay
        else
          (scanAllocWays a2 (((kh &&& (max 1 cfg.allocSets - 1).toUInt64).toNat %
            max 1 cfg.allocSets) * allocWays) kh).lruWay) * (cfg.actCount * cfg.basisDim))
      (cfg.actCount * cfg.basisDim) (or2UpdateBeta32 cfg.allocBetaInit .zero)
    dsimp only at hr
    exact ⟨⟨rfl, rfl, rfl, hr.1, hr.2.1, hr.2.2, rfl⟩, trivial⟩

private theorem pushKeyFeats_rel (cfg : Or2Config) {a1 a2 : Or2AllocTable}
    (feats : Array Or2ActiveFeat) (curScal : Array Binary32) (stepIdx kh : UInt64)
    (h : AllocSameExceptH a1 a2) :
    let r1 := (pushKeyFeatsCosted cfg a1 feats curScal stepIdx kh).val
    let r2 := (pushKeyFeatsCosted cfg a2 feats curScal stepIdx kh).val
    AllocSameExceptH r1.1 r2.1 ∧ r1.2 = r2.2 := by
  unfold pushKeyFeatsCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hl := allocLookupOrEvict_rel cfg stepIdx kh h
  refine ⟨hl.1, ?_⟩
  rw [hl.2]

private theorem extractActiveFeats_rel (cfg : Or2Config)
    {st1 st2 : Or2State}
    (hBase : st1.base = st2.base) (hChan : st1.chan = st2.chan) (hPair : st1.pair = st2.pair)
    (hAlloc : AllocSameExceptH st1.alloc st2.alloc)
    (curPresent : Array Bool) (curSlotVal : Array UInt64) (curScal : Array Binary32) :
    let r1 := (extractActiveFeatsCosted cfg st1 curPresent curSlotVal curScal).val
    let r2 := (extractActiveFeatsCosted cfg st2 curPresent curSlotVal curScal).val
    AllocSameExceptH r1.1 r2.1 ∧ r1.2 = r2.2 := by
  unfold extractActiveFeatsCosted
  simp only [costedBind_val]
  have hS :
      let s1 := (extractSingleFeatsCosted cfg st1.chan st1.alloc curPresent curSlotVal curScal
        st1.base.stepIdx).val
      let s2 := (extractSingleFeatsCosted cfg st2.chan st2.alloc curPresent curSlotVal curScal
        st2.base.stepIdx).val
      AllocSameExceptH s1.1 s2.1 ∧ s1.2 = s2.2 := by
    rw [hChan, hBase]
    unfold extractSingleFeatsCosted
    exact or2FoldNat_rel
      (fun (x y : Or2AllocTable × Array Or2ActiveFeat) => AllocSameExceptH x.1 y.1 ∧ x.2 = y.2)
      _ _ _ _ _ ⟨hAlloc, rfl⟩
      (fun x y k hxy => by
        rw [CostedWith.ite_val, CostedWith.ite_val]
        split
        · rw [hxy.2]; exact pushKeyFeats_rel cfg _ _ _ _ hxy.1
        · simp only [CostedWith.op_val]; exact hxy)
  dsimp only at hS
  rw [hChan, hBase] at hS ⊢
  rw [hPair]
  unfold extractPairFeatsCosted
  exact or2FoldNat_rel
    (fun (x y : Or2AllocTable × Array Or2ActiveFeat) => AllocSameExceptH x.1 y.1 ∧ x.2 = y.2)
    _ _ _ _ _ hS
    (fun x y k hxy => by
      rw [CostedWith.ite_val, CostedWith.ite_val]
      split
      · rw [hxy.2]; exact pushKeyFeats_rel cfg _ _ _ _ hxy.1
      · simp only [CostedWith.op_val]; exact hxy)

theorem or2PreLearn_indep_hAlloc_prev {maxTokens maxScalars : Nat} (cfg : Or2Config)
    {st1 st2 : Or2State} (obs : StructuredObs maxTokens maxScalars)
    (hBase : st1.base = st2.base) (hChan : st1.chan = st2.chan) (hPair : st1.pair = st2.pair)
    (hAlloc : AllocSameExceptH st1.alloc st2.alloc) :
    let r1 := (or2PreLearnCosted cfg st1 obs).val
    let r2 := (or2PreLearnCosted cfg st2 obs).val
    r1.1.alloc.wAlloc = r2.1.alloc.wAlloc ∧ r1.2 = r2.2 := by
  dsimp only
  unfold or2PreLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  rw [hBase, hChan, hPair]
  set curScal := (extractScalarsCosted cfg obs).val
  set reg := (registerTokensCosted st2.chan st2.pair st2.base.stepIdx obs.tokens).val
  let s1' : Or2State :=
    { base := st2.base, chan := reg.chan, pair := reg.pair, alloc := st1.alloc, prev := st1.prev }
  let s2' : Or2State :=
    { base := st2.base, chan := reg.chan, pair := reg.pair, alloc := st2.alloc, prev := st2.prev }
  have hEx := extractActiveFeats_rel cfg (st1 := s1') (st2 := s2')
    rfl rfl rfl hAlloc reg.curPresent reg.curSlotVal curScal
  dsimp only at hEx
  refine ⟨hEx.1.2.2.2.1, ?_⟩
  rw [hEx.2]

theorem csluOr2Or3Step_eq_of_admitReward_eq (w : WireInterface) (s : CsluOr2Or3State w)
    (obs : StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (mask : ActionMask w.iface.maxActions) (r₁ r₂ : Binary32)
    (signals : Vector Binary32 w.iface.signalCount)
    (hRew : admitCsluOp defaultCsluOps r₁ = admitCsluOp defaultCsluOps r₂) :
    csluOr2Or3Step w s ⟨obs, mask, r₁, signals⟩ =
      csluOr2Or3Step w s ⟨obs, mask, r₂, signals⟩ := by
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [costedBind_val, CostedWith.op_val, hRew]

private theorem extractScalarsCosted_allFalse {maxTokens maxScalars : Nat} (cfg : Or2Config)
    (tokens : List Features.SensorWord) (hTok : tokens.length ≤ maxTokens)
    (scalars₁ scalars₂ : Vector UnitScalar maxScalars) :
    let obs₁ : StructuredObs maxTokens maxScalars :=
      ⟨tokens, hTok, scalars₁, Vector.replicate maxScalars false⟩
    let obs₂ : StructuredObs maxTokens maxScalars :=
      ⟨tokens, hTok, scalars₂, Vector.replicate maxScalars false⟩
    (extractScalarsCosted cfg obs₁).val = (extractScalarsCosted cfg obs₂).val := by
  unfold extractScalarsCosted
  exact or2FoldNat_rel (fun x y => x = y) cfg.scalCount _ _ _ _ rfl fun x y j hxy => by
    subst hxy
    simp only [CostedWith.op_val]
    split
    · rename_i h
      have hF : (Vector.replicate maxScalars false)[j]'h = false := Vector.getElem_replicate h
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
    · rfl

theorem csluOr2Or3Step_eq_of_maskedScalar_and_encodeObs_eq (w : WireInterface)
    (s : CsluOr2Or3State w)
    (tokens : List Features.SensorWord) (hTok : tokens.length ≤ w.iface.maxTokens)
    (scalars₁ scalars₂ : Vector UnitScalar w.iface.maxScalars)
    (mask : ActionMask w.iface.maxActions) (reward : Binary32)
    (signals : Vector Binary32 w.iface.signalCount)
    (hEnc :
      (encodeObsCosted (r2a2OpsFor defaultCsluOps s.cslu.cfg) s.cslu.cfg.baseCfg
        ⟨tokens, hTok, scalars₁, Vector.replicate w.iface.maxScalars false⟩).val =
      (encodeObsCosted (r2a2OpsFor defaultCsluOps s.cslu.cfg) s.cslu.cfg.baseCfg
        ⟨tokens, hTok, scalars₂, Vector.replicate w.iface.maxScalars false⟩).val) :
    csluOr2Or3Step w s
        ⟨⟨tokens, hTok, scalars₁, Vector.replicate w.iface.maxScalars false⟩,
          mask, reward, signals⟩ =
      csluOr2Or3Step w s
        ⟨⟨tokens, hTok, scalars₂, Vector.replicate w.iface.maxScalars false⟩,
          mask, reward, signals⟩ := by
  let obs₁ : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    ⟨tokens, hTok, scalars₁, Vector.replicate w.iface.maxScalars false⟩
  let obs₂ : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    ⟨tokens, hTok, scalars₂, Vector.replicate w.iface.maxScalars false⟩
  change csluOr2Or3Step w s ⟨obs₁, mask, reward, signals⟩ =
    csluOr2Or3Step w s ⟨obs₂, mask, reward, signals⟩
  have hFwd : (csluForwardStageCosted w s.cslu obs₁).val =
      (csluForwardStageCosted w s.cslu obs₂).val := by
    unfold csluForwardStageCosted
    simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    rw [hEnc]
  have hOr2 : (or2PreLearnCosted (Or2Config.forWire w) s.or2 obs₁).val =
      (or2PreLearnCosted (Or2Config.forWire w) s.or2 obs₂).val := by
    unfold or2PreLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
    have hSc := extractScalarsCosted_allFalse (Or2Config.forWire w) tokens hTok scalars₁ scalars₂
    dsimp only at hSc
    rw [hSc]
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
  rw [hFwd, hOr2]

end AcornVerif.V2.AgentV2Or3OnceOnly
