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
    r1.1.chan = r2.1.chan ∧ r1.1.alloc.wAlloc = r2.1.alloc.wAlloc ∧ r1.2 = r2.2 := by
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
  refine ⟨rfl, hEx.1.2.2.2.1, ?_⟩
  rw [hEx.2]

private def nodeWayMatch (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64)
    (w : Nat) : Bool :=
  decide (nodes.graphGen ≤ Acorn.Or2.getU32 nodes.nodeGen (baseIdx + w)) &&
    (Acorn.Or2.getU64 nodes.nodeKey (baseIdx + w) == keyHash)

private def scanStepSpec (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64)
    (acc : NodeWayScan) (w : Nat) : NodeWayScan :=
  if acc.hit then acc
  else
    let idx := baseIdx + w
    if nodes.graphGen ≤ Acorn.Or2.getU32 nodes.nodeGen idx then
      if Acorn.Or2.getU64 nodes.nodeKey idx == keyHash then
        { acc with hit := true, hitWay := w }
      else
        let lu := Acorn.Or2.getU64 nodes.nodeLru idx
        if lu < acc.bestLru then { acc with lruWay := w, bestLru := lu } else acc
    else if !acc.hasEmpty then
      { acc with hasEmpty := true, emptyWay := w }
    else acc

private theorem scanStepSpec_ways_lt (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64)
    (acc : NodeWayScan) (w : Nat) (hw : w < 4)
    (hAcc : acc.emptyWay < 4 ∧ acc.lruWay < 4 ∧ (acc.hit = true → acc.hitWay < 4)) :
    let nxt := scanStepSpec nodes baseIdx keyHash acc w
    nxt.emptyWay < 4 ∧ nxt.lruWay < 4 ∧ (nxt.hit = true → nxt.hitWay < 4) := by
  dsimp only
  unfold scanStepSpec
  cases hH : acc.hit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hG : nodes.graphGen ≤ Acorn.Or2.getU32 nodes.nodeGen (baseIdx + w)
    · simp only [hG, ↓reduceIte]
      cases hK : (Acorn.Or2.getU64 nodes.nodeKey (baseIdx + w) == keyHash)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hL : Acorn.Or2.getU64 nodes.nodeLru (baseIdx + w) < acc.bestLru
        · simp only [hL, ↓reduceIte]; exact ⟨hAcc.1, hw, fun h => by cases h⟩
        · simp only [hL, ↓reduceIte]; exact hAcc
      · simp only [↓reduceIte]; exact ⟨hAcc.1, hAcc.2.1, fun _ => hw⟩
    · simp only [hG, ↓reduceIte]
      cases hE : acc.hasEmpty
      · simp only [Bool.not_false, ↓reduceIte]; exact ⟨hw, hAcc.2.1, fun h => by cases h⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hAcc
  · simp only [↓reduceIte]; exact hAcc

private theorem scanStepSpec_hit_true (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64)
    (acc : NodeWayScan) (w : Nat) (hHit : acc.hit = true) :
    scanStepSpec nodes baseIdx keyHash acc w = acc := by
  unfold scanStepSpec; simp [hHit]

private theorem scanStepSpec_of_match (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64)
    (acc : NodeWayScan) (w : Nat) (hHitF : acc.hit = false)
    (hM : nodeWayMatch nodes baseIdx keyHash w = true) :
    (scanStepSpec nodes baseIdx keyHash acc w).hit = true ∧
    (scanStepSpec nodes baseIdx keyHash acc w).hitWay = w := by
  unfold nodeWayMatch at hM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
  unfold scanStepSpec
  simp [hHitF, hM.1, hM.2]

private theorem scanStepSpec_of_not_match (nodes : Or3GraphNodes) (baseIdx : Nat)
    (keyHash : UInt64) (acc : NodeWayScan) (w : Nat) (hHitF : acc.hit = false)
    (hM : nodeWayMatch nodes baseIdx keyHash w = false) :
    (scanStepSpec nodes baseIdx keyHash acc w).hit = false := by
  unfold nodeWayMatch at hM
  unfold scanStepSpec
  simp only [hHitF, Bool.false_eq_true, ↓reduceIte]
  by_cases hG : nodes.graphGen ≤ Acorn.Or2.getU32 nodes.nodeGen (baseIdx + w)
  · simp only [hG, ↓reduceIte]
    have hGeT : decide (nodes.graphGen ≤ Acorn.Or2.getU32 nodes.nodeGen (baseIdx + w)) = true :=
      decide_eq_true hG
    rw [hGeT, Bool.true_and] at hM
    simp only [hM, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · exact hHitF
  · simp only [hG, ↓reduceIte]
    split
    · rfl
    · exact hHitF

private theorem scanNodeWays_eq_steps (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64) :
    scanNodeWays nodes baseIdx keyHash =
      scanStepSpec nodes baseIdx keyHash
        (scanStepSpec nodes baseIdx keyHash
          (scanStepSpec nodes baseIdx keyHash
            (scanStepSpec nodes baseIdx keyHash ⟨false, 0, false, 0, 0, or2U64Max⟩ 0) 1) 2) 3 := rfl

private theorem scanNodeWays_ways_lt (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64) :
    let s := scanNodeWays nodes baseIdx keyHash
    s.emptyWay < 4 ∧ s.lruWay < 4 ∧ (s.hit = true → s.hitWay < 4) := by
  rw [scanNodeWays_eq_steps]
  exact scanStepSpec_ways_lt nodes baseIdx keyHash _ 3 (by decide)
    (scanStepSpec_ways_lt nodes baseIdx keyHash _ 2 (by decide)
      (scanStepSpec_ways_lt nodes baseIdx keyHash _ 1 (by decide)
        (scanStepSpec_ways_lt nodes baseIdx keyHash _ 0 (by decide)
          ⟨by decide, by decide, fun h => by cases h⟩)))

private theorem scanNodeWays_hit_spec (nodes : Or3GraphNodes) (baseIdx : Nat) (keyHash : UInt64) :
    let s := scanNodeWays nodes baseIdx keyHash
    let m := nodeWayMatch nodes baseIdx keyHash
    (m 0 = true → s.hit = true ∧ s.hitWay = 0) ∧
    (m 0 = false → m 1 = true → s.hit = true ∧ s.hitWay = 1) ∧
    (m 0 = false → m 1 = false → m 2 = true → s.hit = true ∧ s.hitWay = 2) ∧
    (m 0 = false → m 1 = false → m 2 = false → m 3 = true → s.hit = true ∧ s.hitWay = 3) ∧
    (m 0 = false → m 1 = false → m 2 = false → m 3 = false → s.hit = false) := by
  dsimp only
  rw [scanNodeWays_eq_steps]
  set s0 : NodeWayScan := ⟨false, 0, false, 0, 0, or2U64Max⟩
  set s1 := scanStepSpec nodes baseIdx keyHash s0 0
  set s2 := scanStepSpec nodes baseIdx keyHash s1 1
  set s3 := scanStepSpec nodes baseIdx keyHash s2 2
  set s4 := scanStepSpec nodes baseIdx keyHash s3 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := scanStepSpec_of_match nodes baseIdx keyHash s0 0 rfl h0
    have h2 : s2 = s1 := scanStepSpec_hit_true nodes baseIdx keyHash s1 1 h1.1
    have h3 : s3 = s1 := by
      rw [show s3 = scanStepSpec nodes baseIdx keyHash s2 2 from rfl, h2]
      exact scanStepSpec_hit_true nodes baseIdx keyHash s1 2 h1.1
    have h4 : s4 = s1 := by
      rw [show s4 = scanStepSpec nodes baseIdx keyHash s3 3 from rfl, h3]
      exact scanStepSpec_hit_true nodes baseIdx keyHash s1 3 h1.1
    rw [h4]; exact h1
  · intro h0 h1
    have hs1 : s1.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s0 0 rfl h0
    have h2 := scanStepSpec_of_match nodes baseIdx keyHash s1 1 hs1 h1
    have h3 : s3 = s2 := scanStepSpec_hit_true nodes baseIdx keyHash s2 2 h2.1
    have h4 : s4 = s2 := by
      rw [show s4 = scanStepSpec nodes baseIdx keyHash s3 3 from rfl, h3]
      exact scanStepSpec_hit_true nodes baseIdx keyHash s2 3 h2.1
    rw [h4]; exact h2
  · intro h0 h1 h2
    have hs1 : s1.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s0 0 rfl h0
    have hs2 : s2.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s1 1 hs1 h1
    have h3 := scanStepSpec_of_match nodes baseIdx keyHash s2 2 hs2 h2
    have h4 : s4 = s3 := scanStepSpec_hit_true nodes baseIdx keyHash s3 3 h3.1
    rw [h4]; exact h3
  · intro h0 h1 h2 h3
    have hs1 : s1.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s0 0 rfl h0
    have hs2 : s2.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s1 1 hs1 h1
    have hs3 : s3.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s2 2 hs2 h2
    exact scanStepSpec_of_match nodes baseIdx keyHash s3 3 hs3 h3
  · intro h0 h1 h2 h3
    have hs1 : s1.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s0 0 rfl h0
    have hs2 : s2.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s1 1 hs1 h1
    have hs3 : s3.hit = false := scanStepSpec_of_not_match nodes baseIdx keyHash s2 2 hs2 h2
    exact scanStepSpec_of_not_match nodes baseIdx keyHash s3 3 hs3 h3

theorem scanNodeWays_congr_keys {n1 n2 : Or3GraphNodes} (baseIdx : Nat) (keyHash : UInt64)
    (hG : n1.graphGen = n2.graphGen) (hK : n1.nodeKey = n2.nodeKey)
    (hN : n1.nodeGen = n2.nodeGen) :
    (scanNodeWays n1 baseIdx keyHash).hit = (scanNodeWays n2 baseIdx keyHash).hit ∧
    ((scanNodeWays n1 baseIdx keyHash).hit = true →
      (scanNodeWays n1 baseIdx keyHash).hitWay = (scanNodeWays n2 baseIdx keyHash).hitWay) := by
  have hm : ∀ w, nodeWayMatch n1 baseIdx keyHash w = nodeWayMatch n2 baseIdx keyHash w := by
    intro w; unfold nodeWayMatch; rw [hG, hK, hN]
  have sp1 := scanNodeWays_hit_spec n1 baseIdx keyHash
  have sp2 := scanNodeWays_hit_spec n2 baseIdx keyHash
  dsimp only at sp1 sp2
  cases h0 : nodeWayMatch n1 baseIdx keyHash 0
  · cases h1 : nodeWayMatch n1 baseIdx keyHash 1
    · cases h2 : nodeWayMatch n1 baseIdx keyHash 2
      · cases h3 : nodeWayMatch n1 baseIdx keyHash 3
        · have hf1 := sp1.2.2.2.2 h0 h1 h2 h3
          have hf2 := sp2.2.2.2.2 (by rw [← hm 0]; exact h0) (by rw [← hm 1]; exact h1)
            (by rw [← hm 2]; exact h2) (by rw [← hm 3]; exact h3)
          exact ⟨hf1.trans hf2.symm, fun h => absurd (hf1.symm.trans h) (by decide)⟩
        · have ht1 := sp1.2.2.2.1 h0 h1 h2 h3
          have ht2 := sp2.2.2.2.1 (by rw [← hm 0]; exact h0) (by rw [← hm 1]; exact h1)
            (by rw [← hm 2]; exact h2) (by rw [← hm 3]; exact h3)
          exact ⟨ht1.1.trans ht2.1.symm, fun _ => ht1.2.trans ht2.2.symm⟩
      · have ht1 := sp1.2.2.1 h0 h1 h2
        have ht2 := sp2.2.2.1 (by rw [← hm 0]; exact h0) (by rw [← hm 1]; exact h1)
          (by rw [← hm 2]; exact h2)
        exact ⟨ht1.1.trans ht2.1.symm, fun _ => ht1.2.trans ht2.2.symm⟩
    · have ht1 := sp1.2.1 h0 h1
      have ht2 := sp2.2.1 (by rw [← hm 0]; exact h0) (by rw [← hm 1]; exact h1)
      exact ⟨ht1.1.trans ht2.1.symm, fun _ => ht1.2.trans ht2.2.symm⟩
  · have ht1 := sp1.1 h0
    have ht2 := sp2.1 (by rw [← hm 0]; exact h0)
    exact ⟨ht1.1.trans ht2.1.symm, fun _ => ht1.2.trans ht2.2.symm⟩

private theorem or2_getU64_setU64_self (arr : Array UInt64) (idx : Nat) (v : UInt64)
    (hLt : idx < arr.size) : Acorn.Or2.getU64 (Acorn.Or2.setU64 arr idx v) idx = v := by
  unfold Acorn.Or2.getU64 Acorn.Or2.setU64
  simp only [hLt, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem or2_getU64_setU64_ne (arr : Array UInt64) (idx j : Nat) (v : UInt64)
    (hNe : j ≠ idx) : Acorn.Or2.getU64 (Acorn.Or2.setU64 arr idx v) j = Acorn.Or2.getU64 arr j := by
  unfold Acorn.Or2.getU64 Acorn.Or2.setU64
  split
  · rename_i hIdx
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v hIdx).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne hIdx hj (Ne.symm hNe)]
    · have hj' : ¬ j < (arr.set idx v hIdx).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem or2_getU32_setU32_self (arr : Array UInt32) (idx : Nat) (v : UInt32)
    (hLt : idx < arr.size) : Acorn.Or2.getU32 (Acorn.Or2.setU32 arr idx v) idx = v := by
  unfold Acorn.Or2.getU32 Acorn.Or2.setU32
  simp only [hLt, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem or2_getU32_setU32_ne (arr : Array UInt32) (idx j : Nat) (v : UInt32)
    (hNe : j ≠ idx) : Acorn.Or2.getU32 (Acorn.Or2.setU32 arr idx v) j = Acorn.Or2.getU32 arr j := by
  unfold Acorn.Or2.getU32 Acorn.Or2.setU32
  split
  · rename_i hIdx
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v hIdx).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne hIdx hj (Ne.symm hNe)]
    · have hj' : ¬ j < (arr.set idx v hIdx).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem scanNodeWays_hit_of_findOrAllocNode (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx keyHash : UInt64)
    (hKSz : nodes.nodeKey.size = cfg.nStates) (hGSz : nodes.nodeGen.size = cfg.nStates)
    (hNS : cfg.nStates = cfg.nSets * nWays) (hSets : 0 < cfg.nSets) :
    let na := (findOrAllocNodeCosted cfg nodes edges stepIdx keyHash).val
    let sets := max 1 cfg.nSets
    let baseIdx := ((keyHash &&& (sets - 1).toUInt64).toNat % sets) * nWays
    na.nodes.nodeKey.size = cfg.nStates ∧
    na.nodes.nodeGen.size = cfg.nStates ∧
    (scanNodeWays na.nodes baseIdx keyHash).hit = true ∧
    (baseIdx + (scanNodeWays na.nodes baseIdx keyHash).hitWay).toUInt16 = na.node := by
  dsimp only
  set sets := max 1 cfg.nSets
  set setIdx := (keyHash &&& (sets - 1).toUInt64).toNat % sets
  set baseIdx := setIdx * nWays
  set scan := scanNodeWays nodes baseIdx keyHash
  unfold findOrAllocNodeCosted
  dsimp only
  rw [CostedWith.ite_val]
  cases hHit : scan.hit
  · simp only [Bool.false_eq_true, ↓reduceIte, costedBind_val, CostedWith.op_val]
    set wStar := if scan.hasEmpty then scan.emptyWay else scan.lruWay
    have hWays := scanNodeWays_ways_lt nodes baseIdx keyHash
    dsimp only at hWays
    have hWStarLt : wStar < 4 := by
      dsimp only [wStar]; split
      · exact hWays.1
      · exact hWays.2.1
    have hSetsEq : sets = cfg.nSets := Nat.max_eq_right hSets
    have hSetLt : setIdx < cfg.nSets := by
      rw [← hSetsEq]; exact Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _))
    have hChosenLt : baseIdx + wStar < cfg.nStates := by
      have hNW : nWays = 4 := rfl
      rw [hNS, hNW]
      change setIdx * 4 + wStar < cfg.nSets * 4
      omega
    have hSp0 := scanNodeWays_hit_spec nodes baseIdx keyHash
    dsimp only at hSp0
    have hNone : ∀ w < 4, nodeWayMatch nodes baseIdx keyHash w = false := by
      intro w hw
      by_contra hT
      have hMT : nodeWayMatch nodes baseIdx keyHash w = true := Bool.eq_true_of_not_eq_false hT
      cases h0 : nodeWayMatch nodes baseIdx keyHash 0
      · cases h1 : nodeWayMatch nodes baseIdx keyHash 1
        · cases h2 : nodeWayMatch nodes baseIdx keyHash 2
          · cases h3 : nodeWayMatch nodes baseIdx keyHash 3
            · have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> simp_all
            · exact absurd ((hSp0.2.2.2.1 h0 h1 h2 h3).1.symm.trans hHit) (by decide)
          · exact absurd ((hSp0.2.2.1 h0 h1 h2).1.symm.trans hHit) (by decide)
        · exact absurd ((hSp0.2.1 h0 h1).1.symm.trans hHit) (by decide)
      · exact absurd ((hSp0.1 h0).1.symm.trans hHit) (by decide)
    set chosen := baseIdx + wStar
    set bumped := satIncU32 (Acorn.Or2.getU32 nodes.nodeGen chosen)
    set nextG := if nodes.graphGen ≤ bumped then bumped else nodes.graphGen
    set nPost : Or3GraphNodes :=
      { graphGen := nodes.graphGen
        confirmedCtrlEvents := nodes.confirmedCtrlEvents
        compositeControllable := nodes.compositeControllable
        graphDetHit := nodes.graphDetHit
        graphDetSeen := nodes.graphDetSeen
        diagNodeEvictions :=
          if scan.hasEmpty then nodes.diagNodeEvictions else satIncU64 nodes.diagNodeEvictions
        diagGraphResets := nodes.diagGraphResets
        diagPlanBackups := nodes.diagPlanBackups
        nodeKey := Acorn.Or2.setU64 nodes.nodeKey chosen keyHash
        nodeGen := Acorn.Or2.setU32 nodes.nodeGen chosen nextG
        nodeLru := Acorn.Or2.setU64 nodes.nodeLru chosen stepIdx
        nodeVExp := Acorn.R2A2Cap.setB32 nodes.nodeVExp chosen Binary32.one
        nodeRVar := Acorn.R2A2Cap.setB32 nodes.nodeRVar chosen .zero
        nodeInQ := setU8 nodes.nodeInQ chosen 0
        nodeInHead := setU8 nodes.nodeInHead chosen 0
        inEdges := (clearNodeInEdgesCosted nodes.inEdges chosen).val }
    have hNextGGe : nodes.graphGen ≤ nextG := by
      dsimp only [nextG]; split
      · assumption
      · exact UInt32.le_refl _
    have hMatchSelf : nodeWayMatch nPost baseIdx keyHash wStar = true := by
      unfold nodeWayMatch
      have hG : Acorn.Or2.getU32 nPost.nodeGen (baseIdx + wStar) = nextG :=
        or2_getU32_setU32_self nodes.nodeGen chosen nextG (hGSz.symm ▸ hChosenLt)
      have hK : Acorn.Or2.getU64 nPost.nodeKey (baseIdx + wStar) = keyHash :=
        or2_getU64_setU64_self nodes.nodeKey chosen keyHash (hKSz.symm ▸ hChosenLt)
      rw [hG, hK]
      simp [nPost, hNextGGe]
    have hMatchOther : ∀ w < 4, w ≠ wStar → nodeWayMatch nPost baseIdx keyHash w = false := by
      intro w hw hNe
      unfold nodeWayMatch
      have hIdxNe : baseIdx + w ≠ chosen := by omega
      have hG : Acorn.Or2.getU32 nPost.nodeGen (baseIdx + w) =
          Acorn.Or2.getU32 nodes.nodeGen (baseIdx + w) :=
        or2_getU32_setU32_ne nodes.nodeGen chosen (baseIdx + w) nextG hIdxNe
      have hK : Acorn.Or2.getU64 nPost.nodeKey (baseIdx + w) =
          Acorn.Or2.getU64 nodes.nodeKey (baseIdx + w) :=
        or2_getU64_setU64_ne nodes.nodeKey chosen (baseIdx + w) keyHash hIdxNe
      rw [hG, hK]
      exact hNone w hw
    have hSpPost := scanNodeWays_hit_spec nPost baseIdx keyHash
    dsimp only at hSpPost
    have hScanPost : (scanNodeWays nPost baseIdx keyHash).hit = true ∧
        (scanNodeWays nPost baseIdx keyHash).hitWay = wStar := by
      have hCases : wStar = 0 ∨ wStar = 1 ∨ wStar = 2 ∨ wStar = 3 := by omega
      rcases hCases with hW | hW | hW | hW
      · rw [hW] at hMatchSelf ⊢; exact hSpPost.1 hMatchSelf
      · rw [hW] at hMatchSelf ⊢
        exact hSpPost.2.1 (hMatchOther 0 (by decide) (by omega)) hMatchSelf
      · rw [hW] at hMatchSelf ⊢
        exact hSpPost.2.2.1 (hMatchOther 0 (by decide) (by omega))
          (hMatchOther 1 (by decide) (by omega)) hMatchSelf
      · rw [hW] at hMatchSelf ⊢
        exact hSpPost.2.2.2.1 (hMatchOther 0 (by decide) (by omega))
          (hMatchOther 1 (by decide) (by omega))
          (hMatchOther 2 (by decide) (by omega)) hMatchSelf
    refine ⟨(Acorn.Or2.setU64_size _ _ _).trans hKSz,
      (Acorn.Or2.setU32_size _ _ _).trans hGSz, hScanPost.1, ?_⟩
    rw [hScanPost.2]
  · simp only [↓reduceIte, CostedWith.op_val]
    have hC := scanNodeWays_congr_keys (n1 :=
      { graphGen := nodes.graphGen
        confirmedCtrlEvents := nodes.confirmedCtrlEvents
        compositeControllable := nodes.compositeControllable
        graphDetHit := nodes.graphDetHit
        graphDetSeen := nodes.graphDetSeen
        diagNodeEvictions := nodes.diagNodeEvictions
        diagGraphResets := nodes.diagGraphResets
        diagPlanBackups := nodes.diagPlanBackups
        nodeKey := nodes.nodeKey
        nodeGen := nodes.nodeGen
        nodeLru := Acorn.Or2.setU64 nodes.nodeLru (baseIdx + scan.hitWay) stepIdx
        nodeVExp := nodes.nodeVExp
        nodeRVar := nodes.nodeRVar
        nodeInQ := nodes.nodeInQ
        nodeInHead := nodes.nodeInHead
        inEdges := nodes.inEdges })
      (n2 := nodes) baseIdx keyHash rfl rfl rfl
    refine ⟨hKSz, hGSz, hC.1.trans hHit, ?_⟩
    rw [hC.2 (hC.1.trans hHit)]

private theorem resetGraph_preserves_keySizes_stepIdx (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (hKSz : nodes.nodeKey.size = cfg.nStates) (hGSz : nodes.nodeGen.size = cfg.nStates) :
    let rst := (resetGraphCosted cfg nodes edges fifo).val
    rst.nodes.nodeKey.size = cfg.nStates ∧
    rst.nodes.nodeGen.size = cfg.nStates ∧
    rst.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold resetGraphCosted
  simp only [costedBind_val, CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val, or3ReplicateArrayCosted_val, Array.size_replicate]
    exact ⟨hKSz, trivial, trivial⟩
  · simp only [CostedWith.op_val]
    exact ⟨hKSz, hGSz, trivial⟩

private theorem checkCompositeCtrl_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (prevNode curNode : UInt16) (pa : Nat) :
    let n' := (checkCompositeCtrlCosted cfg nodes edges prevNode curNode pa).val
    n'.graphGen = nodes.graphGen ∧ n'.nodeKey = nodes.nodeKey ∧ n'.nodeGen = nodes.nodeGen := by
  dsimp only
  unfold checkCompositeCtrlCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩
  · rw [costedBind_val]
    split <;> (rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩)

private theorem updatePlannerReward_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (prevScal : Array Binary32) (prevNode : UInt16) (ei : Nat)
    (stepIdx : UInt64) (rewNorm : Binary32) :
    let n' := (updatePlannerRewardCosted cfg nodes edges prevScal prevNode ei stepIdx rewNorm).val.1
    n'.graphGen = nodes.graphGen ∧ n'.nodeKey = nodes.nodeKey ∧ n'.nodeGen = nodes.nodeGen := by
  dsimp only
  unfold updatePlannerRewardCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩
  · simp only [costedBind_val, CostedWith.op_val]
    split <;> exact ⟨rfl, rfl, rfl⟩

private theorem recordInEdge_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (dst src : UInt16) (srcGen : UInt32) (act : UInt16) :
    let n' := (recordInEdgeCosted cfg nodes dst src srcGen act).val
    n'.graphGen = nodes.graphGen ∧ n'.nodeKey = nodes.nodeKey ∧ n'.nodeGen = nodes.nodeGen := by
  dsimp only
  unfold recordInEdgeCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩
  · rw [costedBind_val, CostedWith.ite_val]
    split <;> (rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩)

private theorem pushFifo_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (fifo : Or3FifoAndPrev) (u : UInt16) :
    let out := (pushFifoCosted cfg nodes fifo u).val
    out.nodes.graphGen = nodes.graphGen ∧ out.nodes.nodeKey = nodes.nodeKey ∧
    out.nodes.nodeGen = nodes.nodeGen ∧ out.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold pushFifoCosted
  dsimp only
  split <;> (rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem backupOneInEdge_preserves_scanKeys (cfg : Or3Config) (v : UInt16)
    (vGen : UInt32) (acc : Or3BackupAcc) (i : Nat) :
    let out := (backupOneInEdgeCosted cfg v vGen acc i).val
    out.nodes.graphGen = acc.nodes.graphGen ∧ out.nodes.nodeKey = acc.nodes.nodeKey ∧
    out.nodes.nodeGen = acc.nodes.nodeGen ∧ out.fifo.stepIdx = acc.fifo.stepIdx := by
  dsimp only
  unfold backupOneInEdgeCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [costedBind_val, CostedWith.ite_val]
    split
    · simp only [CostedWith.op_val]
      exact pushFifo_preserves_scanKeys cfg _ _ _
    · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem runFifoBackups_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) :
    let out := (runFifoBackupsCosted cfg nodes edges fifo).val
    out.nodes.graphGen = nodes.graphGen ∧ out.nodes.nodeKey = nodes.nodeKey ∧
    out.nodes.nodeGen = nodes.nodeGen ∧ out.fifo.stepIdx = fifo.stepIdx := by
  unfold runFifoBackupsCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : Or3BackupAcc =>
      acc.nodes.graphGen = nodes.graphGen ∧ acc.nodes.nodeKey = nodes.nodeKey ∧
      acc.nodes.nodeGen = nodes.nodeGen ∧ acc.fifo.stepIdx = fifo.stepIdx)
    kPlan ⟨nodes, edges, fifo⟩ _ ⟨rfl, rfl, rfl, rfl⟩
    (fun _ acc _ hAcc => by
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact hAcc
      · dsimp only
        rw [CostedWith.ite_val]
        split
        · rw [CostedWith.op_val]; exact hAcc
        · set v := Acorn.Or2.getU16 acc.fifo.fifoQ (acc.fifo.fifoHead.toNat % qCap)
          set nd1 : Or3GraphNodes := { acc.nodes with nodeInQ := setU8 acc.nodes.nodeInQ v.toNat 0 }
          set vGen := Acorn.Or2.getU32 nd1.nodeGen v.toNat
          exact or3FoldNatCosted_const_inv
            (fun a : Or3BackupAcc =>
              a.nodes.graphGen = nodes.graphGen ∧ a.nodes.nodeKey = nodes.nodeKey ∧
              a.nodes.nodeGen = nodes.nodeGen ∧ a.fifo.stepIdx = fifo.stepIdx)
            inDeg _ _ hAcc
            (fun i a _ ha => by
              have hb := backupOneInEdge_preserves_scanKeys cfg v vGen a i
              exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1,
                hb.2.2.1.trans ha.2.2.1, hb.2.2.2.trans ha.2.2.2⟩))

private theorem finishPlannerBackups_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) (prevNode : UInt16) (pa : Nat) :
    let out := (finishPlannerBackupsCosted cfg nodes edges fifo prevNode pa).val
    out.wasReset = false ∧
    out.nodes.graphGen = nodes.graphGen ∧ out.nodes.nodeKey = nodes.nodeKey ∧
    out.nodes.nodeGen = nodes.nodeGen ∧ out.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold finishPlannerBackupsCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [costedBind_val, CostedWith.op_val]
    set bOut := (backupEdgeCosted cfg nodes edges prevNode pa).val
    set newExp := (recomputeNodeVExpCosted cfg nodes bOut.edges fifo.stepIdx prevNode).val
    set nodes1 : Or3GraphNodes :=
      { nodes with nodeVExp := Acorn.R2A2Cap.setB32 nodes.nodeVExp prevNode.toNat newExp }
    set pushed := (CostedWith.ite
      (or3TieWindow.less bOut.maxDiff ||
        or3TieWindow.less (abs32 (or2Admit32 (or2Sub32 newExp
          (Acorn.R2A2Cap.getB32 nodes.nodeVExp prevNode.toNat)))))
      (fun _ => pushFifoCosted cfg nodes1 fifo prevNode)
      (fun _ => CostedWith.op .backup ⟨nodes1, fifo⟩)).val
    have hPush :
        pushed.nodes.graphGen = nodes.graphGen ∧ pushed.nodes.nodeKey = nodes.nodeKey ∧
        pushed.nodes.nodeGen = nodes.nodeGen ∧ pushed.fifo.stepIdx = fifo.stepIdx := by
      dsimp only [pushed]
      rw [CostedWith.ite_val]
      split
      · exact pushFifo_preserves_scanKeys cfg nodes1 fifo prevNode
      · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
    have hRun := runFifoBackups_preserves_scanKeys cfg pushed.nodes bOut.edges pushed.fifo
    exact ⟨trivial, hRun.1.trans hPush.1, hRun.2.1.trans hPush.2.1,
      hRun.2.2.1.trans hPush.2.2.1, hRun.2.2.2.trans hPush.2.2.2⟩

private theorem updatePlanner_preserves_scanKeys (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) (curNode : UInt16) (rewNorm : Binary32)
    (hKSz : nodes.nodeKey.size = cfg.nStates) (hGSz : nodes.nodeGen.size = cfg.nStates) :
    let pl := (updatePlannerCosted cfg nodes edges fifo curNode rewNorm).val
    pl.fifo.stepIdx = fifo.stepIdx ∧
    (pl.wasReset = false →
      pl.nodes.graphGen = nodes.graphGen ∧ pl.nodes.nodeKey = nodes.nodeKey ∧
      pl.nodes.nodeGen = nodes.nodeGen) ∧
    (pl.wasReset = true →
      pl.nodes.nodeKey.size = cfg.nStates ∧ pl.nodes.nodeGen.size = cfg.nStates) := by
  dsimp only
  unfold updatePlannerCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
  · simp only [costedBind_val]
    set pa := fifo.prevActPlan.toNat
    set ei := fifo.prevNode.toNat * cfg.actCount + pa
    set nodes1 := (checkCompositeCtrlCosted cfg nodes edges fifo.prevNode curNode pa).val
    set rOut := (updatePlannerRewardCosted cfg nodes1 edges fifo.prevScalBuf fifo.prevNode ei
      fifo.stepIdx rewNorm).val
    have h1 := checkCompositeCtrl_preserves_scanKeys cfg nodes edges fifo.prevNode curNode pa
    have h2 := updatePlannerReward_preserves_scanKeys cfg nodes1 edges fifo.prevScalBuf
      fifo.prevNode ei fifo.stepIdx rewNorm
    have h12 : rOut.1.graphGen = nodes.graphGen ∧ rOut.1.nodeKey = nodes.nodeKey ∧
        rOut.1.nodeGen = nodes.nodeGen :=
      ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    set curG := Acorn.Or2.getU32 rOut.1.nodeGen curNode.toNat
    set oldHas := getU8 rOut.2.edgeHasNext ei
    set oldDet := Acorn.R2A2Cap.getB32 rOut.2.edgeDetProb ei
    set oldNxt := Acorn.Or2.getU16 rOut.2.edgeNext ei
    set oldNGen := Acorn.Or2.getU32 rOut.2.edgeNextGen ei
    set wasDetEdge := oldHas == 2 && !oldDet.less or3DetThresh
    set edgeMatched := oldHas != 0 && oldNxt == curNode && oldNGen == curG
    set detRate64 := or2Widen or3EtaLin
    set omDet64 := or2Sub64 PortableTrig.one64 detRate64
    set gUpd :=
      if edgeMatched then or2Add64 (or2Mul64 omDet64 (or2Widen rOut.1.graphDetHit)) detRate64
      else or2Mul64 omDet64 (or2Widen rOut.1.graphDetHit)
    set gHit' := or2AdmitNonneg32 (or2Narrow gUpd)
    set gSeen' := satIncU64 rOut.1.graphDetSeen
    set trig := rOut.1.diagNodeEvictions == 0 && decide (tStale ≤ gSeen'.toNat) &&
      gHit'.less or3DetThresh
    set pair3 : Or3GraphNodes × Bool :=
      if wasDetEdge then ({ rOut.1 with graphDetHit := gHit', graphDetSeen := gSeen' }, trig)
      else (rOut.1, false)
    have h3 : pair3.1.graphGen = nodes.graphGen ∧ pair3.1.nodeKey = nodes.nodeKey ∧
        pair3.1.nodeGen = nodes.nodeGen := by
      dsimp only [pair3]; split <;> exact h12
    rw [CostedWith.ite_val]
    split
    · simp only [costedBind_val, CostedWith.op_val]
      have hR := resetGraph_preserves_keySizes_stepIdx cfg pair3.1 rOut.2 fifo
        (by rw [h3.2.1]; exact hKSz) (by rw [h3.2.2]; exact hGSz)
      exact ⟨hR.2.2, (fun h => by cases h), fun _ => ⟨hR.1, hR.2.1⟩⟩
    · simp only [costedBind_val]
      set trOut := stepEdgeTransition curNode curG oldNxt oldNGen oldHas oldDet
      set n4 := (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
        (fun _ => recordInEdgeCosted cfg pair3.1 curNode fifo.prevNode fifo.prevNodeGen
          pa.toUInt16)
        (fun _ => CostedWith.op .edgeUpdate pair3.1)).val
      have h4 : n4.graphGen = nodes.graphGen ∧ n4.nodeKey = nodes.nodeKey ∧
          n4.nodeGen = nodes.nodeGen := by
        dsimp only [n4]
        rw [CostedWith.ite_val]
        split
        · have hr := recordInEdge_preserves_scanKeys cfg pair3.1 curNode fifo.prevNode
            fifo.prevNodeGen pa.toUInt16
          exact ⟨hr.1.trans h3.1, hr.2.1.trans h3.2.1, hr.2.2.trans h3.2.2⟩
        · rw [CostedWith.op_val]; exact h3
      have hFin := finishPlannerBackups_preserves_scanKeys cfg n4
        { edgeNext := Acorn.Or2.setU16 rOut.2.edgeNext ei trOut.edgeNext
          edgeNextGen := Acorn.Or2.setU32 rOut.2.edgeNextGen ei trOut.edgeNextGen
          edgeHasNext := setU8 rOut.2.edgeHasNext ei trOut.edgeHasNext
          edgeDetProb := Acorn.R2A2Cap.setB32 rOut.2.edgeDetProb ei trOut.edgeDetProb
          edgeVisits := rOut.2.edgeVisits, edgeLastStep := rOut.2.edgeLastStep,
          edgeR0 := rOut.2.edgeR0, edgeRVar := rOut.2.edgeRVar, edgeQ0 := rOut.2.edgeQ0,
          edgeRs := rOut.2.edgeRs, edgeQs := rOut.2.edgeQs }
        fifo fifo.prevNode pa
      exact ⟨hFin.2.2.2.2,
        fun _ => ⟨hFin.2.1.trans h4.1, hFin.2.2.1.trans h4.2.1, hFin.2.2.2.1.trans h4.2.2⟩,
        fun h => absurd (hFin.1.symm.trans h) (by decide)⟩

theorem overlayPlanAndExp_congr_learned (cfg : Or3Config) {n1 n2 : Or3GraphNodes}
    (edges : Or3GraphEdges) (stepIdx : UInt64) (curNode : UInt16)
    (curScal qMf : Array Binary32)
    (hG : n1.graphGen = n2.graphGen)
    (hComp : n1.compositeControllable = n2.compositeControllable)
    (hNGen : n1.nodeGen = n2.nodeGen)
    (hVExp : n1.nodeVExp = n2.nodeVExp)
    (hRVar : n1.nodeRVar = n2.nodeRVar) :
    overlayPlanAndExpCosted cfg n1 edges stepIdx curNode curScal qMf =
      overlayPlanAndExpCosted cfg n2 edges stepIdx curNode curScal qMf := by
  have hExp : ∀ a, evalEdgeExp cfg n1 edges stepIdx curNode a =
      evalEdgeExp cfg n2 edges stepIdx curNode a := by
    intro a; unfold evalEdgeExp; rw [hG, hNGen, hVExp]
  unfold overlayPlanAndExpCosted
  simp only [hComp, hRVar, hExp]

private theorem nSetsFor_pos (actCount : Nat) : 0 < nSetsFor actCount := by
  unfold nSetsFor allocSetsFor
  split <;> [decide; split <;> [decide; split <;> decide]]

theorem or3PrePlan_pending_recovery (w : WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (hWf : Or3WellFormed w st) :
    let cfg := Or3Config.forWire w
    let pre := (or3PrePlanCosted cfg st chan prevToks cur hasPrev pa rewNorm qMf).val
    let planActive := !pre.state.disc.ctrlChans.isEmpty
    let zKey := (computeStateKeyCosted chan.chans pre.state.disc.ctrl cur.curPresent
      cur.curSlotVal pre.state.disc.ctrlChans pre.state.disc.activeSetHash).val
    let sets := max 1 cfg.nSets
    let setBase := ((zKey &&& (sets - 1).toUInt64).toNat % sets) * nWays
    let recNode :=
      if planActive then
        (setBase + (scanNodeWays pre.state.nodes setBase zKey).hitWay).toUInt16
      else 0
    let recQVals := if planActive then
      (overlayPlanAndExpCosted cfg pre.state.nodes pre.state.edges st.fifo.stepIdx recNode
        cur.curScal qMf).val
      else qMf
    pre.planActive = planActive ∧ pre.curNode = recNode ∧ pre.qVals = recQVals := by
  dsimp only
  set cfg := Or3Config.forWire w
  have hKSz0 : st.nodes.nodeKey.size = cfg.nStates := hWf.nodesWf.nodeKeySize
  have hGSz0 : st.nodes.nodeGen.size = cfg.nStates := hWf.nodesWf.nodeGenSize
  have hNS : cfg.nStates = cfg.nSets * nWays := rfl
  have hSetsPos : 0 < cfg.nSets := nSetsFor_pos w.iface.maxActions.word.toNat
  unfold or3PrePlanCosted
  simp only [costedBind_val]
  set doPrev := hasPrev && st.fifo.stepIdx != 0
  set st1 := (CostedWith.ite doPrev
    (fun _ => CostedWith.bind
      (updateStateChannelsCosted cfg chan.chans chan.nChans prevToks cur.curToks
        st.fifo.stepIdx pa st.disc)
      fun (disc1, hashChanged) =>
        CostedWith.ite hashChanged
          (fun _ => CostedWith.bind (resetGraphCosted cfg st.nodes st.edges st.fifo) fun rst =>
            CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
          (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
    (fun _ => CostedWith.op .scalarOp (Or3State.mk st.disc st.nodes st.edges st.fifo))).val
  have hSt1 : st1.nodes.nodeKey.size = cfg.nStates ∧ st1.nodes.nodeGen.size = cfg.nStates ∧
      st1.fifo.stepIdx = st.fifo.stepIdx := by
    dsimp only [st1]
    rw [CostedWith.ite_val]
    split
    · rw [costedBind_val, CostedWith.ite_val]
      split
      · simp only [costedBind_val, CostedWith.op_val]
        exact resetGraph_preserves_keySizes_stepIdx cfg st.nodes st.edges st.fifo hKSz0 hGSz0
      · rw [CostedWith.op_val]; exact ⟨hKSz0, hGSz0, rfl⟩
    · rw [CostedWith.op_val]; exact ⟨hKSz0, hGSz0, rfl⟩
  rw [CostedWith.ite_val]
  cases hEmp : st1.disc.ctrlChans.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, costedBind_val, CostedWith.op_val]
    set zKey := (computeStateKeyCosted chan.chans st1.disc.ctrl cur.curPresent cur.curSlotVal
      st1.disc.ctrlChans st1.disc.activeSetHash).val
    set sets := max 1 cfg.nSets
    set setBase := ((zKey &&& (sets - 1).toUInt64).toNat % sets) * nWays
    set na := (findOrAllocNodeCosted cfg st1.nodes st1.edges st1.fifo.stepIdx zKey).val
    have hNa := scanNodeWays_hit_of_findOrAllocNode cfg st1.nodes st1.edges st1.fifo.stepIdx zKey
      hSt1.1 hSt1.2.1 hNS hSetsPos
    dsimp only at hNa
    set d1' := latchOverflowDisc st1.disc na.nodes.diagNodeEvictions
    have hD1'Core : d1'.ctrl = st1.disc.ctrl ∧ d1'.ctrlChans = st1.disc.ctrlChans ∧
        d1'.activeSetHash = st1.disc.activeSetHash := by
      dsimp only [d1']; unfold latchOverflowDisc; split <;> exact ⟨rfl, rfl, rfl⟩
    set pair := (CostedWith.ite doPrev
      (fun _ => CostedWith.bind (updatePlannerCosted cfg na.nodes na.edges st1.fifo na.node rewNorm)
        fun pl =>
          CostedWith.ite pl.wasReset
            (fun _ => CostedWith.bind
              (findOrAllocNodeCosted cfg pl.nodes pl.edges pl.fifo.stepIdx zKey) fun na2 =>
                let d2 := latchOverflowDisc d1' na2.nodes.diagNodeEvictions
                CostedWith.op .scalarOp
                  (Or3State.mk d2 na2.nodes na2.edges pl.fifo, na2.node))
            (fun _ => CostedWith.op .scalarOp
              (Or3State.mk d1' pl.nodes pl.edges pl.fifo, na.node)))
      (fun _ => CostedWith.op .scalarOp
        (Or3State.mk d1' na.nodes na.edges st1.fifo, na.node))).val
    have hPair :
        (pair.1.disc.ctrl = st1.disc.ctrl ∧ pair.1.disc.ctrlChans = st1.disc.ctrlChans ∧
         pair.1.disc.activeSetHash = st1.disc.activeSetHash) ∧
        pair.1.fifo.stepIdx = st.fifo.stepIdx ∧
        (setBase + (scanNodeWays pair.1.nodes setBase zKey).hitWay).toUInt16 = pair.2 := by
      dsimp only [pair]
      rw [CostedWith.ite_val]
      split
      · rw [costedBind_val, CostedWith.ite_val]
        set pl := (updatePlannerCosted cfg na.nodes na.edges st1.fifo na.node rewNorm).val
        have hPl := updatePlanner_preserves_scanKeys cfg na.nodes na.edges st1.fifo na.node rewNorm
          hNa.1 hNa.2.1
        dsimp only at hPl
        cases hRst : pl.wasReset
        · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
          have hKeys := hPl.2.1 hRst
          have hCongr := scanNodeWays_congr_keys setBase zKey hKeys.1 hKeys.2.1 hKeys.2.2
          refine ⟨hD1'Core, hPl.1.trans hSt1.2.2, ?_⟩
          rw [hCongr.2 (hCongr.1.trans hNa.2.2.1), hNa.2.2.2]
        · simp only [↓reduceIte, costedBind_val, CostedWith.op_val]
          have hSz := hPl.2.2 hRst
          have hNa2 := scanNodeWays_hit_of_findOrAllocNode cfg pl.nodes pl.edges
            pl.fifo.stepIdx zKey hSz.1 hSz.2 hNS hSetsPos
          dsimp only at hNa2
          let na2 := (findOrAllocNodeCosted cfg pl.nodes pl.edges pl.fifo.stepIdx zKey).val
          have hD2Core :
              (latchOverflowDisc d1' na2.nodes.diagNodeEvictions).ctrl = st1.disc.ctrl ∧
              (latchOverflowDisc d1' na2.nodes.diagNodeEvictions).ctrlChans = st1.disc.ctrlChans ∧
              (latchOverflowDisc d1' na2.nodes.diagNodeEvictions).activeSetHash =
                st1.disc.activeSetHash := by
            unfold latchOverflowDisc; split <;> exact hD1'Core
          exact ⟨hD2Core, hPl.1.trans hSt1.2.2, hNa2.2.2.2⟩
      · rw [CostedWith.op_val]
        exact ⟨hD1'Core, hSt1.2.2, hNa.2.2.2⟩
    have hEmpPair : pair.1.disc.ctrlChans.isEmpty = false := by rw [hPair.1.2.1]; exact hEmp
    have hZKeyPair : (computeStateKeyCosted chan.chans pair.1.disc.ctrl cur.curPresent
        cur.curSlotVal pair.1.disc.ctrlChans pair.1.disc.activeSetHash).val = zKey := by
      rw [hPair.1.1, hPair.1.2.1, hPair.1.2.2]
    simp only [hEmpPair, Bool.not_false, ↓reduceIte, hZKeyPair, hPair.2.1]
    exact ⟨trivial, hPair.2.2.symm, by rw [hPair.2.2]⟩
  · simp only [↓reduceIte, CostedWith.op_val, hEmp, Bool.not_true, Bool.false_eq_true]
    exact ⟨trivial, trivial, trivial⟩

theorem csluOr2Or3Step_or3_pending_eq (w : WireInterface)
    (s : CsluOr2Or3State w) (p : PolyPercept w.iface)
    (hOr3Wf : Or3WellFormed w s.or3) :
    let raw := csluOr2Or3Step w s p
    let fwd := (csluForwardStageCosted w s.cslu p.obs).val
    let or2Pre := (or2PreLearnCosted (Or2Config.forWire w) s.or2 p.obs).val
    let qMf := (addAllocQCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2.curFeats fwd.qBase).val
    let cfg := Or3Config.forWire w
    let planActive := !raw.2.or3.disc.ctrlChans.isEmpty
    let zKey := (computeStateKeyCosted or2Pre.1.chan.chans raw.2.or3.disc.ctrl
      or2Pre.2.curPresent or2Pre.2.curSlotVal raw.2.or3.disc.ctrlChans
      raw.2.or3.disc.activeSetHash).val
    let sets := max 1 cfg.nSets
    let setBase := ((zKey &&& (sets - 1).toUInt64).toNat % sets) * nWays
    let curNode :=
      if planActive then (setBase + (scanNodeWays raw.2.or3.nodes setBase zKey).hitWay).toUInt16
      else 0
    let qOut :=
      if planActive then
        (overlayPlanAndExpCosted cfg raw.2.or3.nodes raw.2.or3.edges s.or3.fifo.stepIdx curNode
          or2Pre.2.curScal qMf).val
      else qMf
    let canPrev := planActive && decide (curNode.toNat < cfg.nStates) &&
      decide (raw.1.val < cfg.actCount)
    raw.2.or3.disc.prevPolicyPi = (recordPolicyPiCosted qOut p.available).val ∧
    raw.2.or3.fifo.hasPrevNode = canPrev ∧
    raw.2.or3.fifo.prevNode = (if canPrev then curNode else 0) ∧
    raw.2.or3.fifo.prevNodeGen =
      (if canPrev then Acorn.Or2.getU32 raw.2.or3.nodes.nodeGen curNode.toNat else 0) ∧
    raw.2.or3.fifo.prevActPlan = (if canPrev then raw.1.val.toUInt32 else 0) ∧
    raw.2.or3.fifo.prevScalBuf = or2Pre.2.curScal := by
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
  have hSelAllow := csluOr2Or3SelectStage_action_allowed w s.cslu pre.qVals qMf p.available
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
  have hRec := or3PrePlan_pending_recovery w s.or3 or2Pre.1.chan or2Pre.1.prev.prevToks or2Pre.2
    rew.hasPrev rew.prevAct rew.rewNorm qMf hOr3Wf
  dsimp only at hRec ⊢
  rw [hActEq]
  unfold or3PostStepCosted
  simp only [costedBind_val, CostedWith.op_val]
  rw [← hRec.2.2, ← hRec.2.1, ← hRec.1]
  cases (pre.planActive && decide (pre.curNode.toNat < (Or3Config.forWire w).nStates) &&
      decide (sel.action.val < (Or3Config.forWire w).actCount)) <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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
