module

public import AcornContractsVerif.OnceOnly
public import AcornVerif.CsluContracts
public import AcornVerif.Intent.CsluImplTwoStep
public import AcornVerif.V2.CsluFoundation

@[expose] public section

namespace AcornVerif.CsluOnceOnly

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.Intent
open AcornVerif.Intent.CsluImplementation

inductive CsluOnceOnlySite where
  | tdRecBankAndStats
  deriving DecidableEq, Repr

def csluPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface :=
  wireFactoryToPolyAgent csluWireFactory w seed (csluWireFactory_legal w)

structure CsluLearned where
  sigmaR : Binary32
  sparse : SparseParams
  cross : CrossExtra
  wLin : Array Binary32
  betaLin : Array Binary32
  vLin : Array Binary32
  wNl : Array Binary32
  betaNl : Array Binary32
  vNl : Array Binary32
  wBias : Array Binary32
  betaBias : Array Binary32
  vBias : Array Binary32
  wMem : Array Binary32
  betaMem : Array Binary32
  vMem : Array Binary32
  fMean : Array Binary32
  fVar : Array Binary32
  rankUtil : Array Binary32
  memParams : RecParams
  hCur : Array Binary32
  hPrev : Array Binary32
  hMean : Array Binary32
  hVar : Array Binary32
  recUtil : Array Binary32
  vBg : Array Binary32
  vBv : Array Binary32
  vWg : Array Binary32
  vWv : Array Binary32
  inIdx : Array Nat
  slotUtil : Array Binary32
  recResetCnt : Array UInt32
  prop : ProposerState

structure CsluCredit where
  hLin : Array Binary32
  hNl : Array Binary32
  hBias : Array Binary32
  hMem : Array Binary32
  eBg : Array Binary32
  eBv : Array Binary32
  eWg : Array Binary32
  eWv : Array Binary32

structure CsluAuxiliary where
  cfg : Acorn.Cslu.Config
  baseSeed : UInt64
  actRng : Acorn.Rng.Xoshiro256
  stepCount : Nat
  gtAccrualP0 : Binary32
  gtAccrualP1 : Binary32
  unitAge : Array Nat
  recAge : Array Nat
  slotAge : Array Nat

def csluMemoryPartition (w : WireInterface) : MemoryPartition (Acorn.Cslu.WireState w) where
  Learned := CsluLearned
  Credit := CsluCredit
  Pending := Option (CsluPrevRecord w.iface.maxActions.word.toNat)
  Auxiliary := CsluAuxiliary
  learned s :=
    { sigmaR := s.sigmaR
      sparse := s.sparse
      cross := s.cross
      wLin := s.head.wLin
      betaLin := s.head.betaLin
      vLin := s.head.vLin
      wNl := s.head.wNl
      betaNl := s.head.betaNl
      vNl := s.head.vNl
      wBias := s.head.wBias
      betaBias := s.head.betaBias
      vBias := s.head.vBias
      wMem := s.memHead.wMem
      betaMem := s.memHead.betaMem
      vMem := s.memHead.vMem
      fMean := s.stats.fMean
      fVar := s.stats.fVar
      rankUtil := s.stats.rankUtil
      memParams := s.mem.params
      hCur := s.mem.dyn.hCur
      hPrev := s.mem.dyn.hPrev
      hMean := s.mem.dyn.hMean
      hVar := s.mem.dyn.hVar
      recUtil := s.mem.dyn.recUtil
      vBg := s.mem.traces.vBg
      vBv := s.mem.traces.vBv
      vWg := s.mem.traces.vWg
      vWv := s.mem.traces.vWv
      inIdx := s.mem.wiring.inIdx
      slotUtil := s.mem.wiring.slotUtil
      recResetCnt := s.mem.wiring.recResetCnt
      prop := s.prop }
  credit s :=
    { hLin := s.head.hLin
      hNl := s.head.hNl
      hBias := s.head.hBias
      hMem := s.memHead.hMem
      eBg := s.mem.traces.eBg
      eBv := s.mem.traces.eBv
      eWg := s.mem.traces.eWg
      eWv := s.mem.traces.eWv }
  pending s := s.prev
  auxiliary s :=
    { cfg := s.cfg
      baseSeed := s.baseSeed
      actRng := s.actRng
      stepCount := s.stepCount
      gtAccrualP0 := s.gtAccrualP0
      gtAccrualP1 := s.gtAccrualP1
      unitAge := s.stats.unitAge
      recAge := s.mem.dyn.recAge
      slotAge := s.mem.wiring.slotAge }
  sealed m₁ m₂ hL hC hP hA := by
    cases m₁ with
    | mk cfg₁ bs₁ rng₁ sc₁ g0₁ g1₁ sig₁ sp₁ cr₁ hd₁ mh₁ st₁ mem₁ prp₁ pr₁ =>
      cases m₂ with
      | mk cfg₂ bs₂ rng₂ sc₂ g0₂ g1₂ sig₂ sp₂ cr₂ hd₂ mh₂ st₂ mem₂ prp₂ pr₂ =>
        cases hd₁; cases hd₂
        cases mh₁; cases mh₂
        cases st₁; cases st₂
        cases mem₁ with
        | mk mp₁ md₁ mt₁ mw₁ =>
          cases mem₂ with
          | mk mp₂ md₂ mt₂ mw₂ =>
            cases md₁; cases md₂
            cases mt₁; cases mt₂
            cases mw₁; cases mw₂
            simp only [CsluLearned.mk.injEq, CsluCredit.mk.injEq,
              CsluAuxiliary.mk.injEq] at hL hC hP hA
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hL
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hC
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hA
            subst hP
            rfl

def CsluInv (w : WireInterface) (s : Acorn.Cslu.WireState w) : Prop :=
  s.cfg = Acorn.Cslu.Config.forWire w ∧
    (s.stepCount = 0 → s.prev = none) ∧
    (0 < s.stepCount → s.prev.isSome = true ∧
      s.prev.map (·.base.obs.size) = some s.cfg.baseCfg.obsDim)

theorem csluInv_init (w : WireInterface) (seed : UInt64) :
    CsluInv w (csluWireFactory.init w seed) := by
  have hInit := csluWireFactory_init_eq w seed
  have hCfg := csluWireFactory_init_cfg w seed
  have hSz := CsluState.initialWith_sizes defaultCsluOps w (Acorn.Cslu.Config.forWire w) seed
  rw [hInit, CsluState.initial] at hCfg ⊢
  refine ⟨hCfg, fun _ => hSz.2.1, fun hPos => ?_⟩
  have hZero : (CsluState.initialWith defaultCsluOps w
      (Acorn.Cslu.Config.forWire w) seed).stepCount = 0 := hSz.1
  omega

theorem csluInv_step (w : WireInterface) (s : Acorn.Cslu.WireState w) (p : PolyPercept w.iface)
    (hInv : CsluInv w s) :
    CsluInv w (csluWireFactory.step w s p).2 := by
  rw [csluWireFactory_step_eq]
  have hCfg := csluStep_cfg_eq w s p
  have hCount := csluStep_stepCount w s p
  have hPrev := csluStep_prev_isSome w s p
  have hObs := csluStep_prev_obs_size w s p
  refine ⟨hCfg.trans hInv.1, fun hZero => by omega, fun _ => ⟨hPrev, by rw [hCfg]; exact hObs⟩⟩

theorem cslu_session_step_preserves (w : WireInterface) (m : Acorn.Cslu.WireState w) (n : Nat)
    (sp : StepPercept w.iface) (hIdx : sp.stepIndex.toNat = n) (hInv : CsluInv w m) :
    let out := csluWireFactory.step w m sp.percept
    Session.step (csluWireFactory.opsFor w) (.active m n) (.stepPercept sp) =
      .ok (.stepAction ⟨sp.stepIndex, out.1⟩, .active out.2 (n + 1)) ∧
      CsluInv w out.2 :=
  ⟨session_step_matches_wireFactoryToPolyAgent csluWireFactory w 0
      (csluWireFactory_legal w) m n sp hIdx,
    csluInv_step w m sp.percept hInv⟩

def csluPendingOverwrite (factory : PolyWireFactory Acorn.Cslu.WireState)
    (w : WireInterface) (Inv : Acorn.Cslu.WireState w → Prop) : Prop :=
  ∃ nextPending : CsluLearned → CsluLearned → CsluAuxiliary → PolyPercept w.iface →
      PolyAction w.iface → Option (CsluPrevRecord w.iface.maxActions.word.toNat),
    ∀ m p, Inv m →
      (csluMemoryPartition w).pending (factory.step w m p).2 =
        nextPending ((csluMemoryPartition w).learned m)
          ((csluMemoryPartition w).learned (factory.step w m p).2)
          ((csluMemoryPartition w).auxiliary m) p (factory.step w m p).1

def csluOnceOnlyOfSingleStage (w : WireInterface) (seed : UInt64)
    (Inv : Acorn.Cslu.WireState w → Prop)
    (hInit : Inv (csluWireFactory.init w seed))
    (hStep : ∀ m p, Inv m → Inv (csluWireFactory.step w m p).2)
    (hPrev : csluPendingOverwrite csluWireFactory w Inv)
    (hQuot : FiniteBehavioralQuotient (csluPolyAgent w seed) (csluMemoryPartition w) Inv) :
    OnceOnlyNoReplay (csluPolyAgent w seed) (csluMemoryPartition w) CsluOnceOnlySite where
  Inv := Inv
  inv_init := hInit
  inv_step := hStep
  stages := [⟨.direct .tdRecBankAndStats .arriving, fun m p => (csluWireFactory.step w m p).2⟩]
  exec_sound _ _ _ := rfl
  stages_sound st hMem := by
    rw [List.mem_singleton] at hMem
    subst hMem
    obtain ⟨L, hL⟩ := hQuot.learned_finite
    obtain ⟨C, hC⟩ := hQuot.credit_finite
    obtain ⟨P, hP⟩ := hQuot.pending_finite
    exact ⟨hStep, ⟨L, C, P, fun m p hm =>
      ⟨hL _ (hStep m p hm), hC _ (hStep m p hm), hP _ (hStep m p hm)⟩⟩⟩
  onceOnly := by
    refine ⟨?_, ?_⟩
    · intro s src hMem
      simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
      exact (ConsumptionEvent.direct.inj hMem).2
    · exact List.nodup_singleton CsluOnceOnlySite.tdRecBankAndStats
  noReset := by
    intro hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    cases hMem
  pending_overwrite := hPrev
  finite_quotient := hQuot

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

def findChangedU32 (pre post : Array UInt32) (uStart count : Nat) : Option Nat :=
  (List.range count).findSome? fun idx =>
    let u := uStart + idx
    if getU32 post u != getU32 pre u then some u else none

private theorem findChangedU32_none (pre post : Array UInt32) (uStart count : Nat)
    (hEq : ∀ u, uStart ≤ u → u < uStart + count → getU32 post u = getU32 pre u) :
    findChangedU32 pre post uStart count = none := by
  unfold findChangedU32
  rw [List.findSome?_eq_none_iff]
  intro idx hMem
  have hLt := List.mem_range.mp hMem
  simp [hEq (uStart + idx) (by omega) (by omega)]

private theorem findChangedU32_unique (pre post : Array UInt32) (uStart count u0 : Nat)
    (hLo : uStart ≤ u0) (hHi : u0 < uStart + count)
    (hDiff : getU32 post u0 ≠ getU32 pre u0)
    (hOther : ∀ u, uStart ≤ u → u < uStart + count → u ≠ u0 → getU32 post u = getU32 pre u) :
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

private theorem getU32_setU32_self (arr : Array UInt32) (u : Nat) (v : UInt32)
    (hu : u < arr.size) : getU32 (setU32 arr u v) u = v := by
  unfold setU32 getU32
  simp only [hu, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getU32_setU32_ne (arr : Array UInt32) (u i : Nat) (v : UInt32) (hNe : i ≠ u) :
    getU32 (setU32 arr u v) i = getU32 arr i := by
  unfold setU32 getU32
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
            setU32 state.cross.bankResetCnt u (getU32 state.cross.bankResetCnt u + 1)) := by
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
                  (getU32 state.cross.bankResetCnt v + 1).toUInt64))
              (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg
                w.iface.maxActions.word.toNat v (getB32 state.stats.fMean v) state.head).val
              state.sparse state.cross state.prop)
            (fun _ => CostedWith.bind
              (replaceGtSparseCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg v
                state.sparse
                (Acorn.Rng.Xoshiro256.seed
                  (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (v.toUInt64 <<< 32) ^^^
                    (getU32 state.cross.bankResetCnt v + 1).toUInt64)))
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

def csluDummyState (w : WireInterface) (preL : CsluLearned) (aux : CsluAuxiliary) :
    Acorn.Cslu.WireState w :=
  { cfg := aux.cfg
    baseSeed := aux.baseSeed
    actRng := aux.actRng
    stepCount := aux.stepCount
    gtAccrualP0 := aux.gtAccrualP0
    gtAccrualP1 := aux.gtAccrualP1
    sigmaR := preL.sigmaR
    sparse := preL.sparse
    cross := preL.cross
    head :=
      { wLin := preL.wLin
        betaLin := preL.betaLin
        hLin := #[]
        vLin := preL.vLin
        wNl := preL.wNl
        betaNl := preL.betaNl
        hNl := #[]
        vNl := preL.vNl
        wBias := preL.wBias
        betaBias := preL.betaBias
        hBias := #[]
        vBias := preL.vBias }
    memHead :=
      { wMem := preL.wMem
        betaMem := preL.betaMem
        hMem := #[]
        vMem := preL.vMem }
    stats :=
      { fMean := preL.fMean
        fVar := preL.fVar
        rankUtil := preL.rankUtil
        unitAge := aux.unitAge }
    mem :=
      { params := preL.memParams
        dyn :=
          { hCur := preL.hCur
            hPrev := preL.hPrev
            hMean := preL.hMean
            hVar := preL.hVar
            recUtil := preL.recUtil
            recAge := aux.recAge }
        traces :=
          { eBg := #[]
            eBv := #[]
            eWg := #[]
            eWv := #[]
            vBg := preL.vBg
            vBv := preL.vBv
            vWg := preL.vWg
            vWv := preL.vWv }
        wiring :=
          { inIdx := preL.inIdx
            slotUtil := preL.slotUtil
            slotAge := aux.slotAge
            recResetCnt := preL.recResetCnt } }
    prop := preL.prop
    prev := none }

def csluNextPending (w : WireInterface) (preL postL : CsluLearned) (aux : CsluAuxiliary)
    (p : PolyPercept w.iface) (act : PolyAction w.iface) :
    Option (CsluPrevRecord w.iface.maxActions.word.toNat) :=
  let dummy := csluDummyState w preL aux
  let obs := (encodeObsCosted (r2a2OpsFor defaultCsluOps aux.cfg) aux.cfg.baseCfg p.obs).val
  let fwdRec := (recForwardCosted defaultCsluOps aux.cfg dummy.mem obs).val
  let fwdB := (forwardBankCsluCosted defaultCsluOps dummy obs fwdRec.2.2).val
  let qVals := (evalQValuesCsluCosted defaultCsluOps dummy obs fwdB.1 fwdRec.2.2).val
  let qAct := getB32 qVals act.val
  let halfB := aux.cfg.baseCfg.bankSize / 2
  let rep0? := findChangedU32 preL.cross.bankResetCnt postL.cross.bankResetCnt 0 halfB
  let rep1? := findChangedU32 preL.cross.bankResetCnt postL.cross.bankResetCnt
    halfB (aux.cfg.baseCfg.bankSize - halfB)
  let (f1, p1, q1) := match rep0? with
    | none => (fwdB.1, fwdB.2.1, fwdB.2.2)
    | some u => (setB32 fwdB.1 u .zero, setB32 fwdB.2.1 u .zero, setB32 fwdB.2.2 u .zero)
  let (f2, p2, q2) := match rep1? with
    | none => (f1, p1, q1)
    | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
  some
    { base := { obs := obs, feats := f2, pPre := p2, qPre := q2, action := act, qVal := qAct }
      prevH := postL.hCur }

private theorem legalAct_eq_of_allowed {w : WireInterface}
    (mask : ActionMask w.iface.maxActions) (a b : Fin w.iface.maxActions.word.toNat)
    (hEq : a = b) (hAllow : mask.allowed[b] = true) :
    (if mask.allowed[a] = true then a else mask.firstLegal) = b := by
  subst hEq
  simp only [hAllow, ↓reduceIte]

private theorem recForwardCosted_eq_dummy (w : WireInterface) (m : Acorn.Cslu.WireState w)
    (obs : Array Binary32) :
    recForwardCosted defaultCsluOps m.cfg
        (csluDummyState w ((csluMemoryPartition w).learned m)
          ((csluMemoryPartition w).auxiliary m)).mem obs =
      recForwardCosted defaultCsluOps m.cfg m.mem obs := by
  unfold recForwardCosted csluDummyState csluMemoryPartition
  rfl

private theorem forwardBankCsluCosted_eq_dummy (w : WireInterface) (m : Acorn.Cslu.WireState w)
    (obs hNext : Array Binary32) :
    forwardBankCsluCosted defaultCsluOps
        (csluDummyState w ((csluMemoryPartition w).learned m)
          ((csluMemoryPartition w).auxiliary m)) obs hNext =
      forwardBankCsluCosted defaultCsluOps m obs hNext := by
  unfold forwardBankCsluCosted csluDummyState csluMemoryPartition
  rfl

private theorem evalQValuesCsluCosted_eq_dummy (w : WireInterface) (m : Acorn.Cslu.WireState w)
    (obs feats hNext : Array Binary32) :
    evalQValuesCsluCosted defaultCsluOps
        (csluDummyState w ((csluMemoryPartition w).learned m)
          ((csluMemoryPartition w).auxiliary m)) obs feats hNext =
      evalQValuesCsluCosted defaultCsluOps m obs feats hNext := by
  unfold evalQValuesCsluCosted csluDummyState csluMemoryPartition
  rfl

private theorem stepCorePostLearn_prev_eq_findChanged (w : WireInterface)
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
        getU32 st5.cross.bankResetCnt u = getU32 st4.cross.bankResetCnt u := by
      intro u hu
      cases h1 : rep1? with
      | none => rw [hR1.1 h1]
      | some v1 =>
        rcases hR1.2 v1 h1 with ⟨hvLo, _, hEq1⟩
        rw [hEq1]
        exact getU32_setU32_ne _ v1 u _ (by omega)
    cases h0 : rep0? with
    | none =>
      refine findChangedU32_none _ _ 0 halfB fun u _ hu => ?_
      rw [hPool1PreserveLow u (by omega), hR0.1 h0]
    | some v0 =>
      rcases hR0.2 v0 h0 with ⟨hvLo, hvHi, hEq0⟩
      refine findChangedU32_unique _ _ 0 halfB v0 hvLo hvHi ?_ ?_
      · rw [hPool1PreserveLow v0 (by omega), hEq0,
          getU32_setU32_self _ v0 _
            (by
              have hSz3 : st3.cfg.baseCfg.bankSize = st2.cfg.baseCfg.bankSize := rfl
              change v0 < st2.cross.bankResetCnt.size
              rw [hBrcSz]; omega)]
        exact uint32_add_one_ne _
      · intro u _ hu hNe
        rw [hPool1PreserveLow u (by omega), hEq0, getU32_setU32_ne _ v0 u _ hNe]
  have hRep1 : findChangedU32 st2.cross.bankResetCnt st7.cross.bankResetCnt
      halfB (st3.cfg.baseCfg.bankSize - halfB) = rep1? := by
    rw [hSt7Brc]
    have hPool0PreserveHi : ∀ u, halfB ≤ u →
        getU32 st4.cross.bankResetCnt u = getU32 st2.cross.bankResetCnt u := by
      intro u hu
      cases h0 : rep0? with
      | none => rw [hR0.1 h0]
      | some v0 =>
        rcases hR0.2 v0 h0 with ⟨_, hvHi, hEq0⟩
        rw [hEq0]
        exact getU32_setU32_ne _ v0 u _ (by omega)
    have hSt4Sz : st4.cross.bankResetCnt.size = st3.cfg.baseCfg.bankSize := by
      cases h0 : rep0? with
      | none => rw [hR0.1 h0]; exact hBrcSz
      | some v0 =>
        rcases hR0.2 v0 h0 with ⟨_, _, hEq0⟩
        rw [hEq0, setU32_size]; exact hBrcSz
    cases h1 : rep1? with
    | none =>
      refine findChangedU32_none _ _ halfB (st3.cfg.baseCfg.bankSize - halfB) fun u hu _ => ?_
      rw [hR1.1 h1, hPool0PreserveHi u hu]
    | some v1 =>
      rcases hR1.2 v1 h1 with ⟨hvLo, hvHi, hEq1⟩
      refine findChangedU32_unique _ _ halfB (st3.cfg.baseCfg.bankSize - halfB) v1 hvLo hvHi ?_ ?_
      · rw [hEq1, getU32_setU32_self _ v1 _ (by rw [hSt4Sz]; omega), hPool0PreserveHi v1 hvLo]
        exact uint32_add_one_ne _
      · intro u hu _ hNe
        rw [hEq1, getU32_setU32_ne _ v1 u _ hNe, hPool0PreserveHi u hu]
  exact congrArg₂ (fun r0? r1? : Option Nat =>
    let (f1, p1, q1) := match r0? with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    let (f2, p2, q2) := match r1? with
      | none => (f1, p1, q1)
      | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
    some (CsluPrevRecord.mk (PrevRecord.mk obs f2 p2 q2 act qAct) st7.mem.dyn.hCur))
    hRep0.symm hRep1.symm

private theorem stepCoreUpdateCslu_prev_eq_findChanged (w : WireInterface)
    (m : Acorn.Cslu.WireState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hBrcSz : m.cross.bankResetCnt.size = m.cfg.baseCfg.bankSize) :
    let res := (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w m
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct rng1 rew).val
    let halfB := m.cfg.baseCfg.bankSize / 2
    let rep0? := findChangedU32 m.cross.bankResetCnt res.2.cross.bankResetCnt 0 halfB
    let rep1? := findChangedU32 m.cross.bankResetCnt res.2.cross.bankResetCnt
      halfB (m.cfg.baseCfg.bankSize - halfB)
    let (f1, p1, q1) := match rep0? with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    let (f2, p2, q2) := match rep1? with
      | none => (f1, p1, q1)
      | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
    res.2.prev = some
      { base := { obs := obs, feats := f2, pPre := p2, qPre := q2, action := act, qVal := qAct }
        prevH := res.2.mem.dyn.hCur } := by
  unfold stepCoreUpdateCsluCosted
  rw [costedBind_val]
  set st2 := (match m.prev with
    | none => CostedWith.pure (σ := CsluSite) { m with actRng := rng1 }
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp
          (applyRewNorm (r2a2OpsFor defaultCsluOps m.cfg) m.cfg.baseCfg m.sigmaR rew))
        fun rn =>
          learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
            { m with actRng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
  have hSt2 : st2.cross.bankResetCnt = m.cross.bankResetCnt ∧ st2.cfg = m.cfg := by
    dsimp only [st2]
    cases hP : m.prev with
    | none =>
      rw [CostedWith.pure_val]
      exact ⟨rfl, rfl⟩
    | some pr =>
      simp only [costedBind_val, CostedWith.op_val]
      exact learnFromPrevCslu_bankResetCnt_and_cfg _ pr _ qAct
  have hPost := stepCorePostLearn_prev_eq_findChanged w st2 obs fwdG fwdV fwdHNext
    feats pPre qPre act qAct (by rw [hSt2.1, hSt2.2]; exact hBrcSz)
  rw [hSt2.1, hSt2.2] at hPost
  exact hPost

theorem csluStep_prev_eq_nextPending (w : WireInterface) (m : Acorn.Cslu.WireState w)
    (p : PolyPercept w.iface) (hWf : Acorn.Cslu.WellFormedState w m) :
    (csluStep w m p).2.prev =
      csluNextPending w
        ((csluMemoryPartition w).learned m)
        ((csluMemoryPartition w).learned (csluStep w m p).2)
        ((csluMemoryPartition w).auxiliary m)
        p
        (csluStep w m p).1 := by
  have hBrcSz : m.cross.bankResetCnt.size = m.cfg.baseCfg.bankSize := by
    rw [hWf.cfgEq]
    exact hWf.crossWf.bankResetCntSize
  let obs := (encodeObsCosted (r2a2OpsFor defaultCsluOps m.cfg) m.cfg.baseCfg p.obs).val
  let fwdRec := (recForwardCosted defaultCsluOps m.cfg m.mem obs).val
  let fwdB := (forwardBankCsluCosted defaultCsluOps m obs fwdRec.2.2).val
  let qVals := (evalQValuesCsluCosted defaultCsluOps m obs fwdB.1 fwdRec.2.2).val
  let sel := (selectActionRawCosted (r2a2OpsFor defaultCsluOps m.cfg) m.cfg.baseCfg
    qVals p.available m.actRng).val
  let act := if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal
  let qAct := getB32 qVals act.val
  let rew := admitCsluOp defaultCsluOps p.reward
  let res := (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w m
    obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 fwdB.1 fwdB.2.1 fwdB.2.2 act qAct sel.2 rew).val
  have hCore :
      (stepCoreCsluCosted defaultCsluOps defaultProposerOps w m p.obs p.available rew).val =
        res := by
    unfold stepCoreCsluCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    rfl
  have hResFst : res.1 = act := by
    dsimp only [res]
    unfold stepCoreUpdateCsluCosted stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
  have hActAllow : p.available.allowed[act] = true := by
    dsimp only [act]
    split
    · assumption
    · exact p.available.firstLegal_allowed
  have hStepEq : csluStep w m p = (act, { res.2 with cfg := m.cfg }) := by
    rw [← csluStepCosted_val, csluStepCosted_eq, csluStepCostedWith_eq]
    simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val,
      CostedWith.pure_val, firstLegalCosted_val]
    have hFst : (stepCoreCsluCosted defaultCsluOps defaultProposerOps w m p.obs p.available
        rew).val.1 = act := (congrArg Prod.fst hCore).trans hResFst
    have hAct' :
        (if p.available.allowed[(stepCoreCsluCosted defaultCsluOps defaultProposerOps w m p.obs
            p.available rew).val.1] = true then
          (stepCoreCsluCosted defaultCsluOps defaultProposerOps w m p.obs p.available rew).val.1
        else p.available.firstLegal) = act :=
      legalAct_eq_of_allowed p.available _ act hFst hActAllow
    exact Prod.ext hAct' (congrArg (fun x => { x.2 with cfg := m.cfg }) hCore)
  have hActEq : (csluStep w m p).1 = act := congrArg Prod.fst hStepEq
  have hStateEq : (csluStep w m p).2 = { res.2 with cfg := m.cfg } := congrArg Prod.snd hStepEq
  have hAuxCfg : ((csluMemoryPartition w).auxiliary m).cfg = m.cfg := rfl
  rw [hActEq, hStateEq]
  dsimp only [csluNextPending]
  rw [hAuxCfg, recForwardCosted_eq_dummy, forwardBankCsluCosted_eq_dummy,
    evalQValuesCsluCosted_eq_dummy]
  dsimp only [csluMemoryPartition]
  exact stepCoreUpdateCslu_prev_eq_findChanged w m obs fwdRec.1 fwdRec.2.1 fwdRec.2.2
    fwdB.1 fwdB.2.1 fwdB.2.2 act qAct sel.2 rew hBrcSz

theorem cslu_pendingMarkovOverwrite (w : WireInterface) :
    csluPendingOverwrite csluWireFactory w (Acorn.Cslu.WellFormedState w) := by
  refine ⟨csluNextPending w, fun m p hWf => ?_⟩
  change (csluWireFactory.step w m p).2.prev = _
  rw [csluWireFactory_step_eq]
  exact csluStep_prev_eq_nextPending w m p hWf

private theorem cslu_parts_eq_of_stateEquiv {w : WireInterface} {s1 s2 : Acorn.Cslu.WireState w}
    (h : CsluStateEquiv w s1 s2) :
    (csluMemoryPartition w).learned s1 = (csluMemoryPartition w).learned s2 ∧
    (csluMemoryPartition w).credit s1 = (csluMemoryPartition w).credit s2 ∧
    (csluMemoryPartition w).pending s1 = (csluMemoryPartition w).pending s2 := by
  refine ⟨?_, ?_, h.prevEq⟩
  · unfold csluMemoryPartition
    dsimp only
    rw [h.sigmaREq, h.sparseEq, h.crossEq, h.headEq, h.memHeadEq,
      h.statsEq.fMeanEq, h.statsEq.fVarEq, h.statsEq.rankUtilEq,
      h.memEq.paramsEq, h.memEq.hCurEq, h.memEq.hPrevEq, h.memEq.hMeanEq, h.memEq.hVarEq,
      h.memEq.recUtilEq, h.memEq.tracesEq, h.memEq.inIdxEq, h.memEq.slotUtilEq,
      h.memEq.recResetCntEq, h.propEq]
  · unfold csluMemoryPartition
    dsimp only
    rw [h.headEq, h.memHeadEq, h.memEq.tracesEq]

theorem cslu_finiteBehavioralQuotient (w : WireInterface) (seed : UInt64) :
    FiniteBehavioralQuotient (csluPolyAgent w seed)
      (csluMemoryPartition w) (Acorn.Cslu.WellFormedState w) := by
  obtain ⟨L, hL⟩ := AcornVerif.CsluContracts.csluSnapshot_finite w
  let quot : Acorn.Cslu.WireState w → CsluSnapshot w :=
    fun s => (CsluSnapshot.ofState w s).getD (csluSnapshotInit w seed)
  have hQuotWf : ∀ s (hWf : Acorn.Cslu.WellFormedState w s),
      quot s = CsluSnapshot.ofWellFormed w s hWf := by
    intro s hWf
    dsimp only [quot]
    rw [CsluSnapshot.ofState_ofWellFormed w s hWf]
    rfl
  have hEqOfQuot : ∀ m₁ m₂, Acorn.Cslu.WellFormedState w m₁ → Acorn.Cslu.WellFormedState w m₂ →
      quot m₁ = quot m₂ → CsluStateEquiv w m₁ m₂ := by
    intro m₁ m₂ hw1 hw2 hq
    rw [hQuotWf m₁ hw1, hQuotWf m₂ hw2] at hq
    have h1 := CsluSnapshot.toState_ofWellFormed_equiv w m₁ hw1
    have h2 := CsluSnapshot.toState_ofWellFormed_equiv w m₂ hw2
    rw [hq] at h1
    exact h1.symm.trans h2
  refine ⟨CsluSnapshot w, quot, L, fun m _ => hL (quot m), ?_, ?_⟩
  · intro m₁ m₂ p hw1 hw2 hq
    change Acorn.Cslu.WireState w at m₁ m₂
    have hEq := hEqOfQuot m₁ m₂ hw1 hw2 hq
    have hStep := csluStep_respects_stateEquiv w m₁ m₂ p hEq
    change (csluWireFactory.step w m₁ p).1 = (csluWireFactory.step w m₂ p).1 ∧
      quot (csluWireFactory.step w m₁ p).2 = quot (csluWireFactory.step w m₂ p).2
    rw [csluWireFactory_step_eq, csluWireFactory_step_eq]
    have hw1' := csluStep_preserves_wellFormed w m₁ p hw1
    have hw2' := csluStep_preserves_wellFormed w m₂ p hw2
    refine ⟨hStep.1, ?_⟩
    rw [hQuotWf _ hw1', hQuotWf _ hw2']
    exact CsluSnapshot.ofWellFormed_stateEquiv w _ _ hw1' hw2' hStep.2
  · intro m₁ m₂ hw1 hw2 hq
    exact cslu_parts_eq_of_stateEquiv (hEqOfQuot m₁ m₂ hw1 hw2 hq)

theorem csluStep_nan_collision (w : WireInterface) (m : Acorn.Cslu.WireState w) :
    let p₁ := rewardPercept w.iface ⟨0x7fc00001⟩
    let p₂ := rewardPercept w.iface ⟨0x7fc00002⟩
    p₁ ≠ p₂ ∧ (csluStep w m p₁).2 = (csluStep w m p₂).2 := by
  refine ⟨fun hEq => ?_, ?_⟩
  · have hRew : (⟨0x7fc00001⟩ : Binary32) = ⟨0x7fc00002⟩ := congrArg PolyPercept.reward hEq
    exact absurd hRew (by decide)
  · have h1 := csluStep_nonfinite_reward_eq w m (rewardPercept w.iface ⟨0x7fc00001⟩)
      (by change isFiniteBits32 (0x7fc00001 : UInt32) = false; decide)
    have h2 := csluStep_nonfinite_reward_eq w m (rewardPercept w.iface ⟨0x7fc00002⟩)
      (by change isFiniteBits32 (0x7fc00002 : UInt32) = false; decide)
    exact congrArg Prod.snd (h1.trans h2.symm)

def cslu_onceOnlyNoReplay (w : WireInterface) (seed : UInt64) :
    OnceOnlyNoReplay (csluPolyAgent w seed) (csluMemoryPartition w) CsluOnceOnlySite :=
  csluOnceOnlyOfSingleStage w seed (Acorn.Cslu.WellFormedState w)
    (csluWireInit_wellFormed w seed)
    (fun m p hm => by
      rw [csluWireFactory_step_eq]
      exact csluStep_preserves_wellFormed w m p hm)
    (cslu_pendingMarkovOverwrite w)
    (cslu_finiteBehavioralQuotient w seed)

def cslu_strictOnceOnlyNoReplay (w : WireInterface) (seed : UInt64) :
    StrictOnceOnlyNoReplay (csluPolyAgent w seed) (csluMemoryPartition w) CsluOnceOnlySite where
  toOnceOnlyNoReplay := cslu_onceOnlyNoReplay w seed
  no_raw_recall := noRawPerceptRecall_of_step_collision (csluPolyAgent w seed)
    (csluMemoryPartition w) (Acorn.Cslu.WellFormedState w) fun m _ => by
      change Acorn.Cslu.WireState w at m
      refine ⟨rewardPercept w.iface ⟨0x7fc00001⟩, rewardPercept w.iface ⟨0x7fc00002⟩,
        (csluStep_nan_collision w m).1, ?_⟩
      change (csluWireFactory.step w m _).2 = (csluWireFactory.step w m _).2
      rw [csluWireFactory_step_eq, csluWireFactory_step_eq]
      exact (csluStep_nan_collision w m).2

private theorem cslu_learned_wBias (w : WireInterface) (s : Acorn.Cslu.WireState w) :
    ((csluMemoryPartition w).learned s).wBias = s.head.wBias := rfl

private theorem cslu_learned_ne_of_wBias_ne (w : WireInterface)
    {s₁ s₂ : Acorn.Cslu.WireState w} (hNe : s₁.head.wBias ≠ s₂.head.wBias) :
    (csluMemoryPartition w).learned s₁ ≠ (csluMemoryPartition w).learned s₂ :=
  fun hEq => hNe (by
    have hW := congrArg CsluLearned.wBias hEq
    rwa [cslu_learned_wBias, cslu_learned_wBias] at hW)

private theorem rewardPercept_blank_mask (w : WireInterface) (rew : Binary32)
    (i : Fin w.iface.maxScalars) :
    (rewardPercept w.iface rew).obs.scalarMask.get i = false := by
  simp only [rewardPercept, blankObs, Vector.get, Vector.toArray_replicate, Array.getElem_replicate]

private theorem cslu_twoStep_wBias_learned_ne (w : WireInterface) (seed : UInt64) :
    let p := rewardPercept w.iface Binary32.one
    let s0 : Acorn.Cslu.WireState w := csluWireFactory.init w seed
    let s1 : Acorn.Cslu.WireState w := (csluWireFactory.step w s0 p).2
    let s2 : Acorn.Cslu.WireState w := (csluWireFactory.step w s1 p).2
    (csluMemoryPartition w).learned s2 ≠ (csluMemoryPartition w).learned s1 :=
  cslu_learned_ne_of_wBias_ne w
    (csluWireFactory_twoStep_wBias_changes w seed
      (rewardPercept w.iface Binary32.one) (rewardPercept w.iface Binary32.one)
      rfl (rewardPercept_blank_mask w Binary32.one)
      rfl (rewardPercept_blank_mask w Binary32.one) rfl)

theorem csluMemoryPartition_nonVacuous (w : WireInterface) (seed : UInt64) :
    NonVacuousLearnedPartition (csluMemoryPartition w) :=
  let p := rewardPercept w.iface Binary32.one
  let s0 : Acorn.Cslu.WireState w := csluWireFactory.init w seed
  let s1 : Acorn.Cslu.WireState w := (csluWireFactory.step w s0 p).2
  let s2 : Acorn.Cslu.WireState w := (csluWireFactory.step w s1 p).2
  ⟨s2, s1, cslu_twoStep_wBias_learned_ne w seed⟩

theorem cslu_not_counterfactuallyFrozen (w : WireInterface) (seed : UInt64) :
    ¬ PolyCounterfactuallyFrozen (csluPolyAgent w seed) (csluMemoryPartition w)
      (csluPolyAgent w seed).initial := by
  intro hFrozen
  let p := rewardPercept w.iface Binary32.one
  have h1 := hFrozen (fun _ => p) 1
  have h2 := hFrozen (fun _ => p) 2
  have hEq : (csluMemoryPartition w).learned
      (csluWireFactory.step w
        (csluWireFactory.step w (csluWireFactory.init w seed) p).2 p).2 =
      (csluMemoryPartition w).learned
      (csluWireFactory.step w (csluWireFactory.init w seed) p).2 :=
    h2.trans h1.symm
  exact cslu_twoStep_wBias_learned_ne w seed hEq

def csluWireFactory_onceOnly :
    PolyWireFactoryOnceOnly csluWireFactory csluMemoryPartition (fun _ => CsluOnceOnlySite) where
  legal w _ := csluWireFactory_legal w
  contract w _ seed := cslu_onceOnlyNoReplay w seed

theorem cslu_directCountUpTo_le_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) (site : CsluOnceOnlySite) (experience : Nat) :
    directCountUpTo (cslu_onceOnlyNoReplay w seed).trace horizon site experience ≤ 1 :=
  (cslu_onceOnlyNoReplay w seed).directCountUpTo_le_one horizon site experience

theorem cslu_directCountUpTo_eq_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo (cslu_onceOnlyNoReplay w seed).trace
      horizon .tdRecBankAndStats experience = 1 :=
  (cslu_onceOnlyNoReplay w seed).directCountUpTo_eq_one_of_mem horizon .tdRecBankAndStats hlt
    (List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩)

def cslu_onceOnlyNoReplay_resume (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    OnceOnlyNoReplay
      ((csluPolyAgent w seed).resume (memoryAt world (csluPolyAgent w seed) start checkpoint))
      (csluMemoryPartition w) CsluOnceOnlySite :=
  (cslu_onceOnlyNoReplay w seed).resume _
    ((cslu_onceOnlyNoReplay w seed).inv_memoryAt world start checkpoint)

theorem cslu_checkpointRoundtrip_onceOnly (w : WireInterface) (seed : UInt64)
    (fmt : Format (Acorn.Cslu.WireState w)) (hLawful : fmt.Lawful)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    let cert := cslu_onceOnlyNoReplay w seed
    let saved := memoryAt world (csluPolyAgent w seed) start checkpoint
    ∃ restored,
      fmt.decode (fmt.encode saved) = some (restored, []) ∧
      restored = saved ∧
      Nonempty (OnceOnlyNoReplay ((csluPolyAgent w seed).resume restored)
        (csluMemoryPartition w) CsluOnceOnlySite) ∧
      (∀ k, loop world ((csluPolyAgent w seed).resume restored)
          (stateAt world (csluPolyAgent w seed) start checkpoint) k =
        loop world (csluPolyAgent w seed) start (checkpoint + k)) ∧
      (∀ k site e, e < checkpoint →
        directCountInStep (cert.trace (checkpoint + k)) (checkpoint + k) site e = 0 ∧
        directCountUpTo cert.trace (checkpoint + k) site e =
          directCountUpTo cert.trace checkpoint site e ∧
        directCountUpTo cert.trace (checkpoint + k) site e ≤ 1) :=
  (cslu_onceOnlyNoReplay w seed).checkpointRoundtrip_resume fmt hLawful world start checkpoint

theorem csluWireFactory_onceOnly_certified :
    ∃ cert : PolyWireFactoryOnceOnly csluWireFactory csluMemoryPartition
        (fun _ => CsluOnceOnlySite),
      (∀ w seed horizon site experience,
        directCountUpTo (cert.contract w (csluWireFactory_admitInterface_eq w) seed).trace
          horizon site experience ≤ 1) ∧
      (∀ w seed horizon experience, experience < horizon →
        directCountUpTo (cert.contract w (csluWireFactory_admitInterface_eq w) seed).trace
          horizon .tdRecBankAndStats experience = 1) :=
  ⟨csluWireFactory_onceOnly,
    fun w seed horizon site experience =>
      cslu_directCountUpTo_le_one w seed horizon site experience,
    fun w seed horizon _ hlt =>
      cslu_directCountUpTo_eq_one w seed horizon hlt⟩

theorem csluWireFactory_zeroObs_foundation :
    AcornVerif.V2.CsluFoundation.CsluZeroObsFoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_zeroObs_foundation_certified

theorem csluWireFactory_regimeShift_foundation :
    AcornVerif.V2.CsluFoundation.CsluRegimeShiftFoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_regimeShift_foundation_certified

theorem csluWireFactory_perceiving_core_foundation :
    AcornVerif.V2.CsluFoundation.CsluPerceivingCoreFoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_perceiving_core_foundation_certified

theorem csluWireFactory_perceiving_steps01_foundation :
    AcornVerif.V2.CsluFoundation.CsluPerceivingSteps01FoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_perceiving_steps01_foundation_certified

theorem csluWireFactory_perceiving_steps02_foundation :
    AcornVerif.V2.CsluFoundation.CsluPerceivingSteps02FoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_perceiving_steps02_foundation_certified

theorem csluWireFactory_perceiving_steps04_foundation :
    AcornVerif.V2.CsluFoundation.CsluPerceivingSteps04FoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_perceiving_steps04_foundation_certified

theorem csluWireFactory_perceiving_foundation :
    AcornVerif.V2.CsluFoundation.CsluPerceivingFoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_perceiving_foundation_certified

theorem csluWireFactory_stream_foundation :
    AcornVerif.V2.CsluFoundation.CsluStreamFoundationCertified :=
  AcornVerif.V2.CsluFoundation.csluWireFactory_stream_foundation_certified

end AcornVerif.CsluOnceOnly
