module

public import AcornPrimitives.Or3WfPart2
public import AcornAgentV2.Encoder
public import AcornAgentV2.State

public section

namespace Acorn.V2.Agent

@[expose] def foldNatWork (n bodyWork : Nat) (κ : CostsOf AgentSite) : Nat :=
  let κC := κ ∘ AgentSite.cslu
  n * (κC .visit + bodyWork) + κC .visit

private theorem foldNatRecCosted_within_cslu {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Acorn.Cslu.CsluSite α)
    (κ : CostsOf Acorn.Cslu.CsluSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).Within κ
      (rem * (κ .visit + bound) + κ .visit) := by
  induction rem generalizing i acc with
  | zero =>
    unfold Acorn.R2A2Cap.foldNatRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold Acorn.R2A2Cap.foldNatRecCosted
    rw [← CostedWith.bind_eq]
    have hBind := CostedWith.bind_within_all (hf acc i) (fun next => ih (i + 1) next)
    have hCh := CostedWith.charge_within (site := .visit) hBind
    refine hCh.mono ?_
    rw [Nat.succ_mul]
    omega

theorem foldNatCosted_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Acorn.Cslu.CsluSite α)
    (κ : CostsOf AgentSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within (κ ∘ AgentSite.cslu) bound) :
    ((Acorn.R2A2Cap.foldNatCosted n init f).mapSite AgentSite.cslu).Within κ
      (foldNatWork n bound κ) :=
  CostedWith.mapSite_within
    (foldNatRecCosted_within_cslu n 0 init f (κ ∘ AgentSite.cslu) bound hf)

@[expose, noinline] def mapVecToArrCosted {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) : AgentCosted (Array β) :=
  (Acorn.R2A2Cap.foldNatCosted n (Array.mkEmpty n) fun acc i =>
    let x := if h : i < n then f (v[i]'h) else fallback
    CostedWith.op .scalarOp (acc.push x)).mapSite AgentSite.cslu

@[expose, noinline] def sparseToParamsCosted (sp : Acorn.R2A2Cap.SparseSnapshot) :
    AgentCosted Acorn.R2A2Cap.SparseParams := do
  let valW ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.valW
  let valB ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.valB
  let gateW ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.gateW
  let gateB ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.gateB
  let vSp ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero sp.vSp
  CostedWith.op .bridgeStep
    { valW := valW, valB := valB, gateW := gateW, gateB := gateB, vSp := vSp }

@[expose, noinline] def crossToStateCosted (cr : Acorn.Cslu.CrossExtraSnapshot) :
    AgentCosted Acorn.Cslu.CrossExtra := do
  let pool1ValIdx ← mapVecToArrCosted Fin.val 0 cr.1
  let gateWMem ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero cr.2.1
  CostedWith.op .bridgeStep
    { pool1ValIdx := pool1ValIdx
      gateWMem := gateWMem
      crossBound := cr.2.2.1.toArray
      bankResetCnt := cr.2.2.2.toArray }

@[expose, noinline] def readoutToParamsCosted {actCount : Nat}
    (hd : Acorn.R2A2Cap.ReadoutSnapshot actCount) :
    AgentCosted Acorn.R2A2Cap.ReadoutParams := do
  let wLin ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.wLin
  let betaLin ← mapVecToArrCosted Bounded32.value .zero hd.betaLin
  let hLin ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.hLin
  let vLin ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero hd.vLin
  let wNl ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.wNl
  let betaNl ← mapVecToArrCosted Bounded32.value .zero hd.betaNl
  let hNl ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.hNl
  let vNl ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero hd.vNl
  let wBias ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.wBias
  let betaBias ← mapVecToArrCosted Bounded32.value .zero hd.betaBias
  let hBias ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.hBias
  let vBias ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero hd.vBias
  CostedWith.op .bridgeStep
    { wLin := wLin, betaLin := betaLin, hLin := hLin, vLin := vLin,
      wNl := wNl, betaNl := betaNl, hNl := hNl, vNl := vNl,
      wBias := wBias, betaBias := betaBias, hBias := hBias, vBias := vBias }

@[expose, noinline] def memHeadToStateCosted {actCount : Nat}
    (mh : Acorn.Cslu.MemReadoutSnapshot actCount) :
    AgentCosted Acorn.Cslu.MemReadout := do
  let wMem ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero mh.1
  let betaMem ← mapVecToArrCosted Bounded32.value .zero mh.2.1
  let hMem ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero mh.2.2.1
  let vMem ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero mh.2.2.2
  CostedWith.op .bridgeStep
    { wMem := wMem, betaMem := betaMem, hMem := hMem, vMem := vMem }

@[expose, noinline] def statsToUnitStatsCosted (st : Acorn.R2A2Cap.UnitStatsSnapshot) :
    AgentCosted Acorn.R2A2Cap.UnitStats := do
  let fMean ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero st.fMean
  let fVar ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero st.fVar
  let rankUtil ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero st.rankUtil
  let unitAge ← mapVecToArrCosted Fin.val 0 st.unitAge
  CostedWith.op .bridgeStep
    { fMean := fMean, fVar := fVar, rankUtil := rankUtil, unitAge := unitAge }

@[expose, noinline] def recParamsToStateCosted (p : Acorn.Cslu.RecParamsSnapshot) :
    AgentCosted Acorn.Cslu.RecParams := do
  let bg ← mapVecToArrCosted Bounded32.value .zero p.1
  let bv ← mapVecToArrCosted Bounded32.value .zero p.2.1
  let wg ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero p.2.2.1
  let wv ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero p.2.2.2
  CostedWith.op .bridgeStep { bg := bg, bv := bv, wg := wg, wv := wv }

@[expose, noinline] def recTracesToStateCosted (t : Acorn.Cslu.RecTracesSnapshot) :
    AgentCosted Acorn.Cslu.RecTraces := do
  let eBg ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero t.1.1
  let eBv ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero t.1.2.1
  let eWg ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero t.1.2.2.1
  let eWv ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero t.1.2.2.2
  let vBg ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero t.2.1
  let vBv ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero t.2.2.1
  let vWg ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero t.2.2.2.1
  let vWv ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero t.2.2.2.2
  CostedWith.op .bridgeStep
    { eBg := eBg, eBv := eBv, eWg := eWg, eWv := eWv,
      vBg := vBg, vBv := vBv, vWg := vWg, vWv := vWv }

@[expose, noinline] def recDynToStateCosted (d : Acorn.Cslu.RecDynSnapshot) :
    AgentCosted Acorn.Cslu.RecDyn := do
  let hCur ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero d.1.1
  let hPrev ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero d.1.2.1
  let hMean ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero d.1.2.2
  let hVar ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero d.2.1
  let recUtil ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero d.2.2.1
  let recAge ← mapVecToArrCosted Fin.val 0 d.2.2.2
  CostedWith.op .bridgeStep
    { hCur := hCur, hPrev := hPrev, hMean := hMean,
      hVar := hVar, recUtil := recUtil, recAge := recAge }

@[expose, noinline] def recWiringToStateCosted (wr : Acorn.Cslu.RecWiringSnapshot) :
    AgentCosted Acorn.Cslu.RecWiring := do
  let inIdx ← mapVecToArrCosted Fin.val 0 wr.1
  let slotUtil ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero wr.2.1
  let slotAge ← mapVecToArrCosted Fin.val 0 wr.2.2.1
  CostedWith.op .bridgeStep
    { inIdx := inIdx, slotUtil := slotUtil, slotAge := slotAge,
      recResetCnt := wr.2.2.2.toArray }

@[expose, noinline] def recToStateCosted (r : Acorn.Cslu.RecSnapshot) :
    AgentCosted Acorn.Cslu.RecState := do
  let params ← recParamsToStateCosted r.1.1
  let traces ← recTracesToStateCosted r.1.2
  let dyn ← recDynToStateCosted r.2.1
  let wiring ← recWiringToStateCosted r.2.2
  CostedWith.op .bridgeStep
    { params := params, traces := traces, dyn := dyn, wiring := wiring }

@[expose, noinline] def propTracesToStateCosted {actCount : Nat}
    (tr : Acorn.Cslu.ProposerTracesSnapshot actCount) :
    AgentCosted Acorn.Cslu.ProposerTraces := do
  let z0 ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero tr.1.1
  let z1 ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero tr.1.2.1
  let x2Ema ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero tr.1.2.2
  let trM0 ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero tr.2.1.1
  let trV0 ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero tr.2.1.2
  let trM1 ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero tr.2.2.1
  let trV1 ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero tr.2.2.2
  CostedWith.op .bridgeStep
    { z0 := z0, z1 := z1, x2Ema := x2Ema,
      trM0 := trM0, trV0 := trV0, trM1 := trM1, trV1 := trV1 }

@[expose, noinline] def propVarToStateCosted (vs : Acorn.Cslu.ProposerVarSnapshot) :
    AgentCosted Acorn.Cslu.ProposerVar := do
  let varM ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero vs.1
  let varS2 ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero vs.2.1
  let varE2 ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero vs.2.2.1
  let varS1 ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero vs.2.2.2.1
  let varW2 ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero vs.2.2.2.2
  CostedWith.op .bridgeStep
    { varM := varM, varS2 := varS2, varE2 := varE2, varS1 := varS1, varW2 := varW2 }

@[expose, noinline] def propTdToStateCosted {actCount : Nat}
    (td : Acorn.Cslu.ProposerTdSnapshot actCount) :
    AgentCosted Acorn.Cslu.ProposerTd := do
  let tdMean ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero td.2.1
  let actDecay ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero td.2.2.1
  let actSeen ← mapVecToArrCosted Fin.val 0 td.2.2.2
  CostedWith.op .bridgeStep
    { tdEma := td.1.1.value
      tdExcS2 := td.1.2.1.value
      s1Td := td.1.2.2.1.value
      varSeen := td.1.2.2.2.val
      tdMean := tdMean
      actDecay := actDecay
      actSeen := actSeen }

@[expose, noinline] def propScoresToStateCosted (sc : Acorn.Cslu.ProposerScoresSnapshot) :
    AgentCosted Acorn.Cslu.ProposerScores := do
  let chanScore ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero sc.1.1
  let chanPeak ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero sc.1.2.1
  let varScore ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero sc.1.2.2
  let topChans ← mapVecToArrCosted Fin.val 0 sc.2.1
  let topVarChans ← mapVecToArrCosted Fin.val 0 sc.2.2.1
  CostedWith.op .bridgeStep
    { chanScore := chanScore
      chanPeak := chanPeak
      varScore := varScore
      topChans := topChans
      topVarChans := topVarChans
      topVarCount := sc.2.2.2.val }

@[expose, noinline] def propToStateCosted {actCount : Nat}
    (p : Acorn.Cslu.ProposerSnapshot actCount) :
    AgentCosted Acorn.Cslu.ProposerState := do
  let traces ← propTracesToStateCosted p.1.1
  let varStats ← propVarToStateCosted p.1.2
  let tdStats ← propTdToStateCosted p.2.1
  let scores ← propScoresToStateCosted p.2.2
  CostedWith.op .bridgeStep
    { traces := traces, varStats := varStats, tdStats := tdStats, scores := scores }

@[expose, noinline] def prevToRecordCosted {actCount : Nat}
    (pr : Acorn.R2A2Cap.PrevSnapshot actCount) :
    AgentCosted (Acorn.R2A2Cap.PrevRecord actCount) := do
  let obs ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.obs
  let feats ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.feats
  let pPre ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.pPre
  let qPre ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.qPre
  CostedWith.op .bridgeStep
    { obs := obs, feats := feats, pPre := pPre, qPre := qPre,
      action := pr.action, qVal := pr.qVal.value }

@[expose, noinline] def csluPrevToRecordCosted {actCount : Nat}
    (pr : Acorn.Cslu.CsluPrevSnapshot actCount) :
    AgentCosted (Acorn.Cslu.CsluPrevRecord actCount) := do
  let base ← prevToRecordCosted pr.1
  let prevH ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.2
  CostedWith.op .bridgeStep { base := base, prevH := prevH }

@[expose, noinline] def optCsluPrevToRecordCosted {actCount : Nat}
    (pr? : Option (Acorn.Cslu.CsluPrevSnapshot actCount)) :
    AgentCosted (Option (Acorn.Cslu.CsluPrevRecord actCount)) :=
  match pr? with
  | none => CostedWith.op .bridgeStep none
  | some p => do
    let recP ← csluPrevToRecordCosted p
    CostedWith.op .bridgeStep (some recP)

@[expose, noinline] def csluSnapshotToStateCosted (w : Acorn.Wire.WireInterface)
    (csluCfg : Acorn.Cslu.Config) (snap : Acorn.Cslu.CsluSnapshot w) :
    AgentCosted (Acorn.Cslu.WireState w) := do
  let sp ← sparseToParamsCosted snap.sparse
  let cr ← crossToStateCosted snap.cross
  let hd ← readoutToParamsCosted snap.head
  let mh ← memHeadToStateCosted snap.memHead
  let st ← statsToUnitStatsCosted snap.stats
  let mem ← recToStateCosted snap.mem
  let prop ← propToStateCosted snap.prop
  let pr ← optCsluPrevToRecordCosted snap.prev
  CostedWith.op .bridgeStep
    { cfg := csluCfg
      baseSeed := snap.coreMeta.1
      actRng := snap.coreMeta.2.1.val
      stepCount := snap.coreMeta.2.2.1.val
      gtAccrualP0 := snap.coreMeta.2.2.2.1.value
      gtAccrualP1 := snap.coreMeta.2.2.2.2.1.value
      sigmaR := snap.coreMeta.2.2.2.2.2.value
      sparse := sp
      cross := cr
      head := hd
      memHead := mh
      stats := st
      mem := mem
      prop := prop
      prev := pr }

@[expose] def admitStep {α : Type} (admit : Binary32 → Option α) (arr : Array Binary32)
    (acc : Option (Array α)) (k : Nat) : Option (Array α) :=
  match acc with
  | none => none
  | some out =>
    if h : k < arr.size then
      match admit (arr[k]'h) with
      | some v => some (out.push v)
      | none => none
    else none

@[expose, noinline] def admitArrToVecCosted {α : Type} (admit : Binary32 → Option α)
    (n : Nat) (arr : Array Binary32) : AgentCosted (Option (Vector α n)) :=
  CostedWith.ite (arr.size = n)
    (fun _ => do
      let out? ← (Acorn.R2A2Cap.foldNatCosted n (some (Array.mkEmpty n)) fun acc i =>
        CostedWith.op .scalarOp (admitStep admit arr acc i)).mapSite AgentSite.cslu
      let res :=
        match out? with
        | some out => if hOut : out.size = n then some ⟨out, hOut⟩ else none
        | none => none
      CostedWith.op .bridgeStep res)
    (fun _ => CostedWith.op .bridgeStep none)

@[expose] def admitFinStrictStep (k : Nat) (arr : Array Nat)
    (acc : Option (Array (Fin k))) (i : Nat) : Option (Array (Fin k)) :=
  match acc with
  | none => none
  | some out =>
    if h : i < arr.size then
      let v := arr[i]'h
      if hv : v < k then some (out.push ⟨v, hv⟩) else none
    else none

@[expose, noinline] def admitFinStrictArrToVecCosted (k n : Nat) (arr : Array Nat) :
    AgentCosted (Option (Vector (Fin k) n)) :=
  CostedWith.ite (arr.size = n)
    (fun _ => do
      let out? ← (Acorn.R2A2Cap.foldNatCosted n (some (Array.mkEmpty n)) fun acc i =>
        CostedWith.op .scalarOp (admitFinStrictStep k arr acc i)).mapSite AgentSite.cslu
      let res :=
        match out? with
        | some out => if hOut : out.size = n then some ⟨out, hOut⟩ else none
        | none => none
      CostedWith.op .bridgeStep res)
    (fun _ => CostedWith.op .bridgeStep none)

@[expose, noinline] def admitSatFinArrToVecCosted {k : Nat} (f : Nat → Fin k) (zero : Fin k)
    (n : Nat) (arr : Array Nat) : AgentCosted (Option (Vector (Fin k) n)) :=
  CostedWith.ite (arr.size = n)
    (fun _ => do
      let out ← (Acorn.R2A2Cap.foldNatCosted n (Array.mkEmpty n) fun acc i =>
        let v := if h : i < arr.size then f (arr[i]'h) else zero
        CostedWith.op .scalarOp (acc.push v)).mapSite AgentSite.cslu
      let res := if hOut : out.size = n then some ⟨out, hOut⟩ else none
      CostedWith.op .bridgeStep res)
    (fun _ => CostedWith.op .bridgeStep none)

@[expose, noinline] def admitExactArrToVecCosted {α : Type} (n : Nat) (arr : Array α) :
    AgentCosted (Option (Vector α n)) :=
  CostedWith.op .bridgeStep (if h : arr.size = n then some ⟨arr, h⟩ else none)

@[expose] def optBind {α β : Type} (x? : Option α) (f : α → Option β) : Option β :=
  match x? with
  | none => none
  | some x => f x

private theorem optBind_eq_bind {α β : Type} (x? : Option α) (f : α → Option β) :
    optBind x? f = (x? >>= f) := by
  cases x? <;> rfl

@[expose, noinline] def sparseOfParamsCosted (sp : Acorn.R2A2Cap.SparseParams) :
    AgentCosted (Option Acorn.R2A2Cap.SparseSnapshot) := do
  let valW? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapSparseCount sp.valW
  let valB? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize sp.valB
  let gateW? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapSparseCount sp.gateW
  let gateB? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize sp.gateB
  let vSp? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize sp.vSp
  CostedWith.op .bridgeStep
    (optBind valW? fun valW =>
      optBind valB? fun valB =>
      optBind gateW? fun gateW =>
      optBind gateB? fun gateB =>
      optBind vSp? fun vSp =>
      some ⟨valW, valB, gateW, gateB, vSp⟩)

@[expose, noinline] def crossOfStateCosted (cr : Acorn.Cslu.CrossExtra) :
    AgentCosted (Option Acorn.Cslu.CrossExtraSnapshot) := do
  let p1? ← admitFinStrictArrToVecCosted Acorn.Cslu.csluVarChanCap Acorn.Cslu.csluHalfBank
    cr.pool1ValIdx
  let gwm? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapSparseCount cr.gateWMem
  let cb? ← admitExactArrToVecCosted Acorn.Cslu.csluHalfBank cr.crossBound
  let brc? ← admitExactArrToVecCosted Acorn.Cslu.csluBankSize cr.bankResetCnt
  CostedWith.op .bridgeStep
    (optBind p1? fun p1 =>
      optBind gwm? fun gwm =>
      optBind cb? fun cb =>
      optBind brc? fun brc =>
      some (p1, (gwm, (cb, brc))))

@[expose, noinline] def readoutOfParamsCosted (actCount : Nat) (hd : Acorn.R2A2Cap.ReadoutParams) :
    AgentCosted (Option (Acorn.R2A2Cap.ReadoutSnapshot actCount)) := do
  let n := actCount * Acorn.R2A2Cap.r2a2CapObsDim
  let wLin? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.wLin
  let betaLin? ← admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaLinRange) n hd.betaLin
  let hLin? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.hLin
  let vLin? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n hd.vLin
  let wNl? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.wNl
  let betaNl? ← admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaNlRange) n hd.betaNl
  let hNl? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.hNl
  let vNl? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n hd.vNl
  let wBias? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit actCount hd.wBias
  let betaBias? ←
    admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaBiasRange) actCount hd.betaBias
  let hBias? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit actCount hd.hBias
  let vBias? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit actCount hd.vBias
  CostedWith.op .bridgeStep
    (optBind wLin? fun wLin =>
      optBind betaLin? fun betaLin =>
      optBind hLin? fun hLin =>
      optBind vLin? fun vLin =>
      optBind wNl? fun wNl =>
      optBind betaNl? fun betaNl =>
      optBind hNl? fun hNl =>
      optBind vNl? fun vNl =>
      optBind wBias? fun wBias =>
      optBind betaBias? fun betaBias =>
      optBind hBias? fun hBias =>
      optBind vBias? fun vBias =>
      some ⟨wLin, betaLin, hLin, vLin, wNl, betaNl, hNl, vNl, wBias, betaBias, hBias, vBias⟩)

@[expose, noinline] def memHeadOfStateCosted (actCount : Nat) (mh : Acorn.Cslu.MemReadout) :
    AgentCosted (Option (Acorn.Cslu.MemReadoutSnapshot actCount)) := do
  let n := actCount * Acorn.Cslu.csluMemUnits
  let wm? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n mh.wMem
  let bm? ← admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaLinRange) n mh.betaMem
  let hm? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n mh.hMem
  let vm? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n mh.vMem
  CostedWith.op .bridgeStep
    (optBind wm? fun wm =>
      optBind bm? fun bm =>
      optBind hm? fun hm =>
      optBind vm? fun vm =>
      some (wm, (bm, (hm, vm))))

@[expose, noinline] def statsOfUnitStatsCosted (st : Acorn.R2A2Cap.UnitStats) :
    AgentCosted (Option Acorn.R2A2Cap.UnitStatsSnapshot) := do
  let fMean? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize st.fMean
  let fVar? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize st.fVar
  let rankUtil? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize st.rankUtil
  let unitAge? ← admitSatFinArrToVecCosted Acorn.R2A2Cap.satMaturity ⟨0, by decide⟩
    Acorn.R2A2Cap.r2a2CapBankSize st.unitAge
  CostedWith.op .bridgeStep
    (optBind fMean? fun fMean =>
      optBind fVar? fun fVar =>
      optBind rankUtil? fun rankUtil =>
      optBind unitAge? fun unitAge =>
      some ⟨fMean, fVar, rankUtil, unitAge⟩)

@[expose, noinline] def recParamsOfStateCosted (p : Acorn.Cslu.RecParams) :
    AgentCosted (Option Acorn.Cslu.RecParamsSnapshot) := do
  let bg? ← admitArrToVecCosted (Bounded32.admit Acorn.Cslu.csluBgRange)
    Acorn.Cslu.csluMemUnits p.bg
  let bv? ← admitArrToVecCosted (Bounded32.admit Acorn.Cslu.csluBvRange)
    Acorn.Cslu.csluMemUnits p.bv
  let wg? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemSlots p.wg
  let wv? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemSlots p.wv
  CostedWith.op .bridgeStep
    (optBind bg? fun bg =>
      optBind bv? fun bv =>
      optBind wg? fun wg =>
      optBind wv? fun wv =>
      some (bg, (bv, (wg, wv))))

@[expose, noinline] def recTracesOfStateCosted (t : Acorn.Cslu.RecTraces) :
    AgentCosted (Option Acorn.Cslu.RecTracesSnapshot) := do
  let eBg? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemUnits t.eBg
  let eBv? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemUnits t.eBv
  let eWg? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemSlots t.eWg
  let eWv? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemSlots t.eWv
  let vBg? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemUnits t.vBg
  let vBv? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemUnits t.vBv
  let vWg? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemSlots t.vWg
  let vWv? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemSlots t.vWv
  CostedWith.op .bridgeStep
    (optBind eBg? fun eBg =>
      optBind eBv? fun eBv =>
      optBind eWg? fun eWg =>
      optBind eWv? fun eWv =>
      optBind vBg? fun vBg =>
      optBind vBv? fun vBv =>
      optBind vWg? fun vWg =>
      optBind vWv? fun vWv =>
      some ((eBg, (eBv, (eWg, eWv))), (vBg, (vBv, (vWg, vWv)))))

@[expose, noinline] def recDynOfStateCosted (d : Acorn.Cslu.RecDyn) :
    AgentCosted (Option Acorn.Cslu.RecDynSnapshot) := do
  let hCur? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemUnits d.hCur
  let hPrev? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemUnits d.hPrev
  let hMean? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluMemUnits d.hMean
  let hVar? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemUnits d.hVar
  let rUtil? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemUnits d.recUtil
  let rAge? ← admitSatFinArrToVecCosted Acorn.Cslu.satRecAge ⟨0, by decide⟩
    Acorn.Cslu.csluMemUnits d.recAge
  CostedWith.op .bridgeStep
    (optBind hCur? fun hCur =>
      optBind hPrev? fun hPrev =>
      optBind hMean? fun hMean =>
      optBind hVar? fun hVar =>
      optBind rUtil? fun rUtil =>
      optBind rAge? fun rAge =>
      some ((hCur, (hPrev, hMean)), (hVar, (rUtil, rAge))))

@[expose, noinline] def recWiringOfStateCosted (wr : Acorn.Cslu.RecWiring) :
    AgentCosted (Option Acorn.Cslu.RecWiringSnapshot) := do
  let inIdx? ← admitFinStrictArrToVecCosted Acorn.Cslu.csluObsIdxCap Acorn.Cslu.csluMemSlots wr.inIdx
  let sUtil? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluMemSlots wr.slotUtil
  let sAge? ← admitSatFinArrToVecCosted Acorn.Cslu.satSlotAge ⟨0, by decide⟩
    Acorn.Cslu.csluMemSlots wr.slotAge
  let rCnt? ← admitExactArrToVecCosted Acorn.Cslu.csluMemUnits wr.recResetCnt
  CostedWith.op .bridgeStep
    (optBind inIdx? fun inIdx =>
      optBind sUtil? fun sUtil =>
      optBind sAge? fun sAge =>
      optBind rCnt? fun rCnt =>
      some (inIdx, (sUtil, (sAge, rCnt))))

@[expose, noinline] def recOfStateCosted (r : Acorn.Cslu.RecState) :
    AgentCosted (Option Acorn.Cslu.RecSnapshot) := do
  let p? ← recParamsOfStateCosted r.params
  let t? ← recTracesOfStateCosted r.traces
  let d? ← recDynOfStateCosted r.dyn
  let wr? ← recWiringOfStateCosted r.wiring
  CostedWith.op .bridgeStep
    (optBind p? fun p =>
      optBind t? fun t =>
      optBind d? fun d =>
      optBind wr? fun wr =>
      some ((p, t), (d, wr)))

@[expose, noinline] def propTracesOfStateCosted (actCount : Nat) (tr : Acorn.Cslu.ProposerTraces) :
    AgentCosted (Option (Acorn.Cslu.ProposerTracesSnapshot actCount)) := do
  let n := actCount * Acorn.Cslu.csluObsDim
  let z0? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluObsDim tr.z0
  let z1? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluObsDim tr.z1
  let x2? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim tr.x2Ema
  let m0? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n tr.trM0
  let v0? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n tr.trV0
  let m1? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n tr.trM1
  let v1? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n tr.trV1
  CostedWith.op .bridgeStep
    (optBind z0? fun z0 =>
      optBind z1? fun z1 =>
      optBind x2? fun x2 =>
      optBind m0? fun m0 =>
      optBind v0? fun v0 =>
      optBind m1? fun m1 =>
      optBind v1? fun v1 =>
      some ((z0, (z1, x2)), ((m0, v0), (m1, v1))))

@[expose, noinline] def propVarOfStateCosted (vs : Acorn.Cslu.ProposerVar) :
    AgentCosted (Option Acorn.Cslu.ProposerVarSnapshot) := do
  let vm? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit Acorn.Cslu.csluObsDim vs.varM
  let vs2? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim vs.varS2
  let ve2? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim vs.varE2
  let vs1? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim vs.varS1
  let vw2? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim vs.varW2
  CostedWith.op .bridgeStep
    (optBind vm? fun vm =>
      optBind vs2? fun vs2 =>
      optBind ve2? fun ve2 =>
      optBind vs1? fun vs1 =>
      optBind vw2? fun vw2 =>
      some (vm, (vs2, (ve2, (vs1, vw2)))))

@[expose, noinline] def propTdOfStateCosted (actCount : Nat) (td : Acorn.Cslu.ProposerTd) :
    AgentCosted (Option (Acorn.Cslu.ProposerTdSnapshot actCount)) := do
  let tdMean? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit actCount td.tdMean
  let actDec? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit actCount td.actDecay
  let actSeen? ← admitSatFinArrToVecCosted Acorn.Cslu.satActSeen ⟨0, by decide⟩ actCount td.actSeen
  CostedWith.op .bridgeStep
    (optBind (Acorn.R2A2Cap.NonnegFinite32.admit td.tdEma) fun tdEma =>
      optBind (Acorn.R2A2Cap.NonnegFinite32.admit td.tdExcS2) fun tdExcS2 =>
      optBind (Acorn.R2A2Cap.NonnegFinite32.admit td.s1Td) fun s1Td =>
      optBind tdMean? fun tdMean =>
      optBind actDec? fun actDec =>
      optBind actSeen? fun actSeen =>
      some ((tdEma, (tdExcS2, (s1Td, Acorn.Cslu.satVarSeen td.varSeen))),
        (tdMean, (actDec, actSeen))))

@[expose, noinline] def propScoresOfStateCosted (sc : Acorn.Cslu.ProposerScores) :
    AgentCosted (Option Acorn.Cslu.ProposerScoresSnapshot) := do
  let cs? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim sc.chanScore
  let cp? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim sc.chanPeak
  let vs? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit Acorn.Cslu.csluObsDim sc.varScore
  let tc? ← admitFinStrictArrToVecCosted Acorn.Cslu.csluObsIdxCap Acorn.Cslu.csluTopChans sc.topChans
  let tvc? ← admitFinStrictArrToVecCosted Acorn.Cslu.csluVarChanCap Acorn.Cslu.csluTopVar sc.topVarChans
  CostedWith.op .bridgeStep
    (optBind cs? fun cs =>
      optBind cp? fun cp =>
      optBind vs? fun vs =>
      optBind tc? fun tc =>
      optBind tvc? fun tvc =>
      some ((cs, (cp, vs)), (tc, (tvc, Acorn.Cslu.satTopVarCount sc.topVarCount))))

@[expose, noinline] def propOfStateCosted (actCount : Nat) (p : Acorn.Cslu.ProposerState) :
    AgentCosted (Option (Acorn.Cslu.ProposerSnapshot actCount)) := do
  let tr? ← propTracesOfStateCosted actCount p.traces
  let vs? ← propVarOfStateCosted p.varStats
  let td? ← propTdOfStateCosted actCount p.tdStats
  let sc? ← propScoresOfStateCosted p.scores
  CostedWith.op .bridgeStep
    (optBind tr? fun tr =>
      optBind vs? fun vs =>
      optBind td? fun td =>
      optBind sc? fun sc =>
      some ((tr, vs), (td, sc)))

@[expose, noinline] def prevOfRecordCosted {actCount : Nat}
    (pr : Acorn.R2A2Cap.PrevRecord actCount) :
    AgentCosted (Option (Acorn.R2A2Cap.PrevSnapshot actCount)) := do
  let obs? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapObsDim pr.obs
  let feats? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize pr.feats
  let pPre? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize pr.pPre
  let qPre? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize pr.qPre
  CostedWith.op .bridgeStep
    (optBind obs? fun obs =>
      optBind feats? fun feats =>
      optBind pPre? fun pPre =>
      optBind qPre? fun qPre =>
      optBind (Acorn.DiagonalRtu.Finite32.admit pr.qVal) fun qVal =>
      some ⟨obs, feats, pPre, qPre, pr.action, qVal⟩)

@[expose, noinline] def csluPrevOfRecordCosted {actCount : Nat}
    (pr : Acorn.Cslu.CsluPrevRecord actCount) :
    AgentCosted (Option (Acorn.Cslu.CsluPrevSnapshot actCount)) := do
  let base? ← prevOfRecordCosted pr.base
  let prevH? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.Cslu.csluMemUnits pr.prevH
  CostedWith.op .bridgeStep
    (optBind base? fun base =>
      optBind prevH? fun prevH =>
      some (base, prevH))

@[expose, noinline] def optCsluPrevOfRecordCosted {actCount : Nat}
    (pr? : Option (Acorn.Cslu.CsluPrevRecord actCount)) :
    AgentCosted (Option (Option (Acorn.Cslu.CsluPrevSnapshot actCount))) :=
  match pr? with
  | none => CostedWith.op .bridgeStep (some none)
  | some p => do
    let pSnap? ← csluPrevOfRecordCosted p
    CostedWith.op .bridgeStep (pSnap?.map some)

@[expose, noinline] def csluStateToSnapshotCosted (w : Acorn.Wire.WireInterface)
    (s : Acorn.Cslu.WireState w) :
    AgentCosted (Option (Acorn.Cslu.CsluSnapshot w)) := do
  let actCount := w.iface.maxActions.word.toNat
  let sp? ← sparseOfParamsCosted s.sparse
  let cr? ← crossOfStateCosted s.cross
  let hd? ← readoutOfParamsCosted actCount s.head
  let mh? ← memHeadOfStateCosted actCount s.memHead
  let st? ← statsOfUnitStatsCosted s.stats
  let mem? ← recOfStateCosted s.mem
  let prop? ← propOfStateCosted actCount s.prop
  let pr? ← optCsluPrevOfRecordCosted s.prev
  CostedWith.op .bridgeStep
    (optBind (Acorn.CompactTrunk.admitNonZeroXoshiro s.actRng) fun actRng =>
      optBind (Acorn.DiagonalRtu.Finite32.admit s.gtAccrualP0) fun gt0 =>
      optBind (Acorn.DiagonalRtu.Finite32.admit s.gtAccrualP1) fun gt1 =>
      optBind (Acorn.R2A2Cap.NonnegFinite32.admit s.sigmaR) fun sigmaR =>
      optBind sp? fun sp =>
      optBind cr? fun cr =>
      optBind hd? fun hd =>
      optBind mh? fun mh =>
      optBind st? fun st =>
      optBind mem? fun mem =>
      optBind prop? fun prop =>
      optBind pr? fun pr =>
      some ⟨(s.baseSeed, (actRng, (Acorn.Cslu.satStepCount s.stepCount, (gt0, (gt1, sigmaR))))),
        sp, cr, hd, mh, st, mem, prop, pr⟩)

@[expose] def mapCsluOr2Or3Site : Acorn.Or3.CsluOr2Or3Site → AgentSite
  | .visit => .visit
  | .compare => .compare
  | .read => .read
  | .cslu s => .cslu s
  | .or2 s => .or2 s
  | .or3 s => .or3 s
  | .stepClose => .bridgeStep

@[expose, noinline] def csluOr2Or3StepSnapshotCosted (w : Acorn.Wire.WireInterface)
    (csluCfg : Acorn.Cslu.Config) (snap : Acorn.Cslu.CsluSnapshot w)
    (or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s })
    (or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s })
    (percept : Acorn.Poly.PolyPercept w.iface) :
    AgentCosted (Fin w.iface.maxActions.word.toNat × Acorn.Cslu.CsluSnapshot w ×
      { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s } ×
      { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s }) := do
  let rawCslu ← csluSnapshotToStateCosted w csluCfg snap
  let rawIn : Acorn.Or3.CsluOr2Or3State w := { cslu := rawCslu, or2 := or2.val, or3 := or3.val }
  let res ← CostedWith.attach
    ((Acorn.Or3.csluOr2Or3StepCosted w rawIn percept).mapSite mapCsluOr2Or3Site)
  let hWf := Acorn.Or3.csluOr2Or3Step_preserves_or2_or3_wf w rawIn percept or2.property or3.property
  let hEq : res.val = Acorn.Or3.csluOr2Or3Step w rawIn percept :=
    res.property.trans (CostedWith.mapSite_val _ _)
  let nextOr2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s } :=
    ⟨res.val.2.or2, hEq.symm ▸ hWf.1⟩
  let nextOr3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s } :=
    ⟨res.val.2.or3, hEq.symm ▸ hWf.2.1⟩
  let nextSnap? ← csluStateToSnapshotCosted w res.val.2.cslu
  let nextSnap := match nextSnap? with
    | some ns => ns
    | none => snap
  CostedWith.op .bridgeStep (res.val.1, nextSnap, nextOr2, nextOr3)

structure SmdpStepSignals (cfg : AgentConfig) (HookState : Type) where
  nextHookState : HookState
  trackEvent : Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount
  optionTargetProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionTermProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionNextPolicies :
    Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
      cfg.optionCount

structure SmdpHook (cfg : AgentConfig) (HookState : Type) where
  initial : HookState
  stepSignalsCosted : HookState → Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig →
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim →
    Acorn.Poly.ActionMask cfg.maxActions →
    Fin cfg.maxActions.word.toNat →
    AgentCosted (SmdpStepSignals cfg HookState)

def defaultTrackEventCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount) :=
  CostedWith.dite (0 < cfg.optionCount)
    (fun hOpt =>
      if planner.track.isIdle then do
        let bestOpt ← (Acorn.V2.SmdpOptionPlanner.smdpChooseOptionCosted planner zLatent hOpt).mapSite
          AgentSite.smdp
        CostedWith.op .smdpHook
          (Acorn.V2.SmdpOptionPlanner.TrackEvent.startExecuting bestOpt.1)
      else
        CostedWith.op .smdpHook Acorn.V2.SmdpOptionPlanner.TrackEvent.terminate)
    (fun _ => CostedWith.op .smdpHook Acorn.V2.SmdpOptionPlanner.TrackEvent.stay)

theorem defaultTrackEvent_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hOpt : 0 < cfg.optionCount) (hIdle : planner.track = .idle) :
    ∃ opt : Fin cfg.optionCount,
      (defaultTrackEventCosted cfg planner zLatent).val =
        Acorn.V2.SmdpOptionPlanner.TrackEvent.startExecuting opt := by
  unfold defaultTrackEventCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt, hIdle]
  simp only [Acorn.V2.LatentActionModel.OptionTrack.isIdle, ↓reduceIte,
    CostedWith.bind_val, CostedWith.op_val]
  exact ⟨_, rfl⟩

theorem defaultTrackEvent_not_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hOpt : 0 < cfg.optionCount) (hNotIdle : planner.track.isIdle = false) :
    (defaultTrackEventCosted cfg planner zLatent).val =
      Acorn.V2.SmdpOptionPlanner.TrackEvent.terminate := by
  unfold defaultTrackEventCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt, hNotIdle]
  simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]

def defaultOptionNextPoliciesCosted (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fallback : { a : Fin cfg.maxActions.word.toNat // mask.allowed[a] = true }) :
    AgentCosted
      (Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
        cfg.optionCount) :=
  CostedWith.ofFn fun opt : Fin cfg.optionCount =>
    let target := v2OptionTargetActionWithFallback cfg mask fallback opt
    CostedWith.ofFn fun a : Fin cfg.maxActions.word.toNat =>
      CostedWith.op .smdpHook
        (if a.val = target.val then
          Acorn.V2.LatentActionModel.oneUnit
        else
          Acorn.V2.LatentActionModel.zeroUnit)

def defaultStepSignalsCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    AgentCosted (SmdpStepSignals cfg Unit) := do
  let trackEvent ← defaultTrackEventCosted cfg planner zLatent
  let fallback ← firstLegalActionCosted mask
  let optTargets ← CostedWith.ofFn fun opt : Fin cfg.optionCount =>
    CostedWith.op .smdpHook
      (if action.val = (v2OptionTargetActionWithFallback cfg mask fallback opt).val then
        Acorn.V2.LatentActionModel.oneUnit
      else
        Acorn.V2.LatentActionModel.zeroUnit)
  let optTerms ← CostedWith.ofFn fun _ : Fin cfg.optionCount =>
    CostedWith.op .smdpHook defaultOptionTermProb
  let optNextPols ← defaultOptionNextPoliciesCosted cfg mask fallback
  CostedWith.op .smdpHook ⟨(), trackEvent, optTargets, optTerms, optNextPols⟩

@[expose] def defaultSmdpHook (cfg : AgentConfig) : SmdpHook cfg Unit where
  initial := ()
  stepSignalsCosted _ planner zLatent mask action :=
    defaultStepSignalsCosted cfg planner zLatent mask action

theorem defaultStepSignals_fields (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    let sig := (defaultStepSignalsCosted cfg planner zLatent mask action).val
    sig.trackEvent = (defaultTrackEventCosted cfg planner zLatent).val ∧
      sig.optionTargetProbs = v2OptionTargetProbs cfg mask action ∧
      sig.optionTermProbs = v2OptionTermProbs cfg ∧
      sig.optionNextPolicies = v2OptionNextPolicies cfg mask zLatent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [defaultStepSignalsCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
  · simp only [defaultStepSignalsCosted, v2OptionTargetProbs, v2OptionTargetAction, v2FirstLegal,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    rfl
  · simp only [defaultStepSignalsCosted, v2OptionTermProbs,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    ext k hk
    rw [Vector.getElem_ofFn, Vector.getElem_replicate hk]
  · simp only [defaultStepSignalsCosted, defaultOptionNextPoliciesCosted,
      v2OptionNextPolicies, v2OptionPolicy, v2OptionPolicyWithFallback, v2FirstLegal,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    rfl

structure RtuForwardOutput (cfg : AgentConfig) where
  nextRtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim

def unitScalarVecToBinary32Costed {n : Nat}
    (v : Vector Acorn.Poly.UnitScalar n) : AgentCosted (Vector Binary32 n) :=
  CostedWith.ofFn fun i : Fin n => CostedWith.op .bridgeStep (v.get i).value

def rtuOutToLatentCosted (cfg : AgentConfig)
    (out : Acorn.DiagonalRtu.LinearStepOutput cfg.rtuUnits) :
    AgentCosted (Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :=
  CostedWith.ofFn fun idx : Fin cfg.latentDim =>
    let v :=
      if h : idx.val < cfg.rtuUnits then
        out.out1[idx.val]'h
      else
        out.out2[idx.val - cfg.rtuUnits]'(by
          have hLt := idx.isLt
          unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim at hLt
          omega)
    CostedWith.op .bridgeStep (Bounded32.project Acorn.Poly.unitSigned v)

def encodeAndRtuLatentFieldsCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted (RtuForwardOutput cfg) := do
  let obsUnit ← encodeObsCosted cfg obs
  let obs32 ← unitScalarVecToBinary32Costed obsUnit
  let rtuRes ← (Acorn.DiagonalRtu.linearStepCosted .tanh rtuParams rtuState
    obs32).mapSite AgentSite.rtu
  let zLatent ← rtuOutToLatentCosted cfg rtuRes.1
  CostedWith.op .bridgeStep ⟨rtuRes.2, zLatent⟩

@[expose] def encodeAndRtuLatentCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted (RtuForwardOutput cfg) :=
  encodeAndRtuLatentFieldsCosted cfg state.rtuParams state.rtuState obs

private theorem foldNatRec_map_aux {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) :
    ∀ (rem i : Nat) (acc : Array β)
      (_hSum : i + rem = n)
      (_hSz : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(by omega) = f (v[j]'(by omega))) →
      ∃ hSz : (Acorn.R2A2Cap.foldNatRec rem i acc (fun a k =>
        a.push (if h : k < n then f (v[k]'h) else fallback))).size = n,
      ∀ j (hj : j < n),
        (Acorn.R2A2Cap.foldNatRec rem i acc (fun a k =>
          a.push (if h : k < n then f (v[k]'h) else fallback)))[j]'(hSz.symm ▸ hj) =
          f (v[j]'hj)
  | 0, i, acc, hSum, hSz, hPrev => by
    have hi : i = n := by omega
    subst hi
    exact ⟨hSz, fun j hj => hPrev j hj⟩
  | rem + 1, i, acc, hSum, hSz, hPrev => by
    have hiLt : i < n := by omega
    have hNext := foldNatRec_map_aux f fallback v rem (i + 1)
      (acc.push (if h : i < n then f (v[i]'h) else fallback))
      (by omega) (by rw [Array.size_push, hSz])
      (fun j hj => by
        by_cases hji : j < i
        · rw [Array.getElem_push_lt (by omega)]
          exact hPrev j hji
        · have hEq : j = i := by omega
          subst hEq
          have hPush :
              (acc.push (if h : j < n then f (v[j]'h) else fallback))[j]'(by rw [Array.size_push, hSz]; omega) =
                (if h : j < n then f (v[j]'h) else fallback) := by
            simpa only [hSz] using Array.getElem_push_eq (xs := acc)
              (x := if h : j < n then f (v[j]'h) else fallback)
          rw [hPush]
          simp [hiLt])
    simpa [Acorn.R2A2Cap.foldNatRec] using hNext

private theorem foldNat_map_eq {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) :
    Acorn.R2A2Cap.foldNat n (Array.mkEmpty n) (fun a k =>
      a.push (if h : k < n then f (v[k]'h) else fallback)) =
      Acorn.R2A2Cap.mapVectorToArray f v := by
  obtain ⟨hSz, hGet⟩ := foldNatRec_map_aux f fallback v n 0 (Array.mkEmpty n)
    (Nat.zero_add n) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
  apply Array.ext
  · rw [Acorn.R2A2Cap.mapVectorToArray, Array.size_map, Vector.size_toArray]
    exact hSz
  · intro j hj1 hj2
    have hjN : j < n := by rw [Acorn.R2A2Cap.foldNat, hSz] at hj1; exact hj1
    have hG := hGet j hjN
    dsimp only [Acorn.R2A2Cap.foldNat, Acorn.R2A2Cap.mapVectorToArray] at hj1 hj2 ⊢
    rw [Array.getElem_map]
    exact hG

theorem mapVecToArrCosted_val {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) :
    (mapVecToArrCosted f fallback v).val = Acorn.R2A2Cap.mapVectorToArray f v := by
  unfold mapVecToArrCosted
  rw [CostedWith.mapSite_val, Acorn.R2A2Cap.foldNatCosted_val]
  simpa only [CostedWith.op_val] using foldNat_map_eq f fallback v

theorem csluSnapshotToStateCosted_val (w : Acorn.Wire.WireInterface)
    (csluCfg : Acorn.Cslu.Config) (hCfg : csluCfg = Acorn.Cslu.Config.forWire w)
    (snap : Acorn.Cslu.CsluSnapshot w) :
    (csluSnapshotToStateCosted w csluCfg snap).val = snap.toState w := by
  subst hCfg
  unfold csluSnapshotToStateCosted sparseToParamsCosted crossToStateCosted
    readoutToParamsCosted memHeadToStateCosted statsToUnitStatsCosted
    recToStateCosted recParamsToStateCosted recTracesToStateCosted
    recDynToStateCosted recWiringToStateCosted propToStateCosted
    propTracesToStateCosted propVarToStateCosted propTdToStateCosted
    propScoresToStateCosted optCsluPrevToRecordCosted csluPrevToRecordCosted
    prevToRecordCosted Acorn.Cslu.CsluSnapshot.toState
    Acorn.R2A2Cap.sparseToParams Acorn.Cslu.crossToState
    Acorn.R2A2Cap.readoutToParams Acorn.Cslu.memHeadToState
    Acorn.R2A2Cap.statsToUnitStats Acorn.Cslu.recToState
    Acorn.Cslu.recParamsToState Acorn.Cslu.recTracesToState
    Acorn.Cslu.recDynToState Acorn.Cslu.recWiringToState
    Acorn.Cslu.propToState Acorn.Cslu.propTracesToState
    Acorn.Cslu.propVarToState Acorn.Cslu.propTdToState
    Acorn.Cslu.propScoresToState Acorn.Cslu.csluPrevToRecord
    Acorn.R2A2Cap.prevToRecord
  cases snap.prev with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val, mapVecToArrCosted_val, Option.map_none]
  | some p =>
    simp only [CostedWith.bind_val, CostedWith.op_val, mapVecToArrCosted_val, Option.map_some]

private theorem foldNatRec_admit_none {α : Type} (admit : Binary32 → Option α)
    (arr : Array Binary32) :
    ∀ (rem i : Nat),
      Acorn.R2A2Cap.foldNatRec rem i (none : Option (Array α)) (admitStep admit arr) = none
  | 0, _ => rfl
  | rem + 1, i => foldNatRec_admit_none admit arr rem (i + 1)

private theorem foldNatRec_admit_eq {α : Type} (admit : Binary32 → Option α)
    (arr : Array Binary32) :
    ∀ (rem i : Nat) (acc : Array α),
      Acorn.R2A2Cap.foldNatRec rem i (some acc) (admitStep admit arr) =
      Acorn.R2A2Cap.admitArrayRec? admit arr rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold Acorn.R2A2Cap.foldNatRec Acorn.R2A2Cap.admitArrayRec? admitStep
    by_cases h : i < arr.size
    · simp only [h, ↓reduceDIte]
      cases hAdm : admit (arr[i]'h) with
      | none => exact foldNatRec_admit_none admit arr rem (i + 1)
      | some v => exact foldNatRec_admit_eq admit arr rem (i + 1) (acc.push v)
    · simp only [h, ↓reduceDIte]
      exact foldNatRec_admit_none admit arr rem (i + 1)

theorem admitArrToVecCosted_val {α : Type} (admit : Binary32 → Option α)
    (n : Nat) (arr : Array Binary32) :
    (admitArrToVecCosted admit n arr).val = Acorn.R2A2Cap.admitArrayToVector? admit n arr := by
  unfold admitArrToVecCosted Acorn.R2A2Cap.admitArrayToVector?
  rw [CostedWith.ite_val]
  by_cases hSz : arr.size = n
  · simp only [hSz, ↓reduceIte, ↓reduceDIte, CostedWith.bind_val, CostedWith.mapSite_val,
      Acorn.R2A2Cap.foldNatCosted_val, CostedWith.op_val, Acorn.R2A2Cap.foldNat]
    rw [foldNatRec_admit_eq admit arr n 0 (Array.mkEmpty n)]
    cases Acorn.R2A2Cap.admitArrayRec? admit arr n 0 (Array.mkEmpty n) <;> rfl
  · simp only [hSz, ↓reduceIte, ↓reduceDIte, CostedWith.op_val]

private theorem foldNatRec_admitFinStrict_none (k : Nat) (arr : Array Nat) :
    ∀ (rem i : Nat),
      Acorn.R2A2Cap.foldNatRec rem i (none : Option (Array (Fin k)))
        (admitFinStrictStep k arr) = none
  | 0, _ => rfl
  | rem + 1, i => foldNatRec_admitFinStrict_none k arr rem (i + 1)

private theorem foldNatRec_admitFinStrict_eq (k : Nat) (arr : Array Nat) :
    ∀ (rem i : Nat) (acc : Array (Fin k)),
      Acorn.R2A2Cap.foldNatRec rem i (some acc) (admitFinStrictStep k arr) =
      Acorn.Cslu.admitFinStrictRec? k arr rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold Acorn.R2A2Cap.foldNatRec Acorn.Cslu.admitFinStrictRec? admitFinStrictStep
    by_cases h : i < arr.size
    · simp only [h, ↓reduceDIte]
      by_cases hv : arr[i]'h < k
      · simp only [hv, ↓reduceDIte]
        exact foldNatRec_admitFinStrict_eq k arr rem (i + 1) (acc.push ⟨arr[i]'h, hv⟩)
      · simp only [hv, ↓reduceDIte]
        exact foldNatRec_admitFinStrict_none k arr rem (i + 1)
    · simp only [h, ↓reduceDIte]
      exact foldNatRec_admitFinStrict_none k arr rem (i + 1)

theorem admitFinStrictArrToVecCosted_val (k n : Nat) (arr : Array Nat) :
    (admitFinStrictArrToVecCosted k n arr).val = Acorn.Cslu.admitFinStrictVec? k n arr := by
  unfold admitFinStrictArrToVecCosted Acorn.Cslu.admitFinStrictVec?
  rw [CostedWith.ite_val]
  by_cases hSz : arr.size = n
  · simp only [hSz, ↓reduceIte, ↓reduceDIte, CostedWith.bind_val, CostedWith.mapSite_val,
      Acorn.R2A2Cap.foldNatCosted_val, CostedWith.op_val, Acorn.R2A2Cap.foldNat]
    rw [foldNatRec_admitFinStrict_eq k arr n 0 (Array.mkEmpty n)]
    cases Acorn.Cslu.admitFinStrictRec? k arr n 0 (Array.mkEmpty n) <;> rfl
  · simp only [hSz, ↓reduceIte, ↓reduceDIte, CostedWith.op_val]

private theorem foldNatRec_satFin_aux {k : Nat} (f : Nat → Fin k) (zero : Fin k) (n : Nat)
    (arr : Array Nat) (hSz : arr.size = n) :
    ∀ (rem i : Nat) (acc : Array (Fin k))
      (_hSum : i + rem = n)
      (_hAcc : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(by omega) = f (arr[j]'(by omega))) →
      ∃ hOut : (Acorn.R2A2Cap.foldNatRec rem i acc (fun a m =>
        a.push (if h : m < arr.size then f (arr[m]'h) else zero))).size = n,
      ∀ j (hj : j < n),
        (Acorn.R2A2Cap.foldNatRec rem i acc (fun a m =>
          a.push (if h : m < arr.size then f (arr[m]'h) else zero)))[j]'(hOut.symm ▸ hj) =
          f (arr[j]'(by omega))
  | 0, i, acc, hSum, hAcc, hPrev => by
    have hi : i = n := by omega
    subst hi
    exact ⟨hAcc, fun j hj => hPrev j hj⟩
  | rem + 1, i, acc, hSum, hAcc, hPrev => by
    have hiLt : i < arr.size := by omega
    have hNext := foldNatRec_satFin_aux f zero n arr hSz rem (i + 1)
      (acc.push (if h : i < arr.size then f (arr[i]'h) else zero))
      (by omega) (by rw [Array.size_push, hAcc])
      (fun j hj => by
        by_cases hji : j < i
        · rw [Array.getElem_push_lt (by omega)]
          exact hPrev j hji
        · have hEq : j = i := by omega
          subst hEq
          have hPush :
              (acc.push (if h : j < arr.size then f (arr[j]'h) else zero))[j]'(
                by rw [Array.size_push, hAcc]; omega) =
                (if h : j < arr.size then f (arr[j]'h) else zero) := by
            simpa only [hAcc] using Array.getElem_push_eq (xs := acc)
              (x := if h : j < arr.size then f (arr[j]'h) else zero)
          rw [hPush]
          simp [hiLt])
    simpa [Acorn.R2A2Cap.foldNatRec] using hNext

theorem admitSatFinArrToVecCosted_val {k : Nat} (f : Nat → Fin k) (zero : Fin k)
    (n : Nat) (arr : Array Nat) :
    (admitSatFinArrToVecCosted f zero n arr).val = Acorn.Cslu.admitSatFinVec? f n arr := by
  unfold admitSatFinArrToVecCosted Acorn.Cslu.admitSatFinVec?
  rw [CostedWith.ite_val]
  by_cases hSz : arr.size = n
  · rw [ite_eq_left hSz, dite_eq_left hSz, CostedWith.bind_val,
      CostedWith.mapSite_val, Acorn.R2A2Cap.foldNatCosted_val, CostedWith.op_val]
    obtain ⟨hOut, hGet⟩ := foldNatRec_satFin_aux f zero n arr hSz n 0
      (Array.mkEmpty n) (Nat.zero_add _) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
    have hOutSz :
        (Acorn.R2A2Cap.foldNat n (Array.mkEmpty n)
          (fun a m => (CostedWith.op Acorn.R2A2Cap.R2A2CapSite.scalarOp
            (a.push (if h : m < arr.size then f (arr[m]'h) else zero))).val)).size = n := by
      simpa only [Acorn.R2A2Cap.foldNat, CostedWith.op_val] using hOut
    rw [dite_eq_left hOutSz]
    apply congrArg some
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, Vector.getElem_mk]
    simpa only [Acorn.R2A2Cap.foldNat, CostedWith.op_val] using hGet j hj
  · rw [ite_eq_right hSz, dite_eq_right hSz, CostedWith.op_val]

theorem agesArrToVecCosted_val (arr : Array Nat) :
    (admitSatFinArrToVecCosted Acorn.R2A2Cap.satMaturity ⟨0, by decide⟩
      Acorn.R2A2Cap.r2a2CapBankSize arr).val = Acorn.R2A2Cap.agesToVector? arr := by
  rw [admitSatFinArrToVecCosted_val]
  rfl

theorem admitExactArrToVecCosted_val {α : Type} (n : Nat) (arr : Array α) :
    (admitExactArrToVecCosted n arr).val = Acorn.Cslu.admitExactVec? n arr := by
  unfold admitExactArrToVecCosted Acorn.Cslu.admitExactVec?
  exact CostedWith.op_val _ _

theorem sparseOfParamsCosted_val (sp : Acorn.R2A2Cap.SparseParams) :
    (sparseOfParamsCosted sp).val = Acorn.R2A2Cap.sparseOfParams? sp := by
  unfold sparseOfParamsCosted Acorn.R2A2Cap.sparseOfParams?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem crossOfStateCosted_val (cr : Acorn.Cslu.CrossExtra) :
    (crossOfStateCosted cr).val = Acorn.Cslu.crossOfState? cr := by
  unfold crossOfStateCosted Acorn.Cslu.crossOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitFinStrictArrToVecCosted_val,
    admitArrToVecCosted_val, admitExactArrToVecCosted_val, optBind_eq_bind]

theorem readoutOfParamsCosted_val (actCount : Nat) (hd : Acorn.R2A2Cap.ReadoutParams) :
    (readoutOfParamsCosted actCount hd).val = Acorn.R2A2Cap.readoutOfParams? actCount hd := by
  unfold readoutOfParamsCosted Acorn.R2A2Cap.readoutOfParams?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem memHeadOfStateCosted_val (actCount : Nat) (mh : Acorn.Cslu.MemReadout) :
    (memHeadOfStateCosted actCount mh).val = Acorn.Cslu.memHeadOfState? actCount mh := by
  unfold memHeadOfStateCosted Acorn.Cslu.memHeadOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem statsOfUnitStatsCosted_val (st : Acorn.R2A2Cap.UnitStats) :
    (statsOfUnitStatsCosted st).val = Acorn.R2A2Cap.statsOfUnitStats? st := by
  unfold statsOfUnitStatsCosted Acorn.R2A2Cap.statsOfUnitStats?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val,
    agesArrToVecCosted_val, optBind_eq_bind]

theorem recParamsOfStateCosted_val (p : Acorn.Cslu.RecParams) :
    (recParamsOfStateCosted p).val = Acorn.Cslu.recParamsOfState? p := by
  unfold recParamsOfStateCosted Acorn.Cslu.recParamsOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem recTracesOfStateCosted_val (t : Acorn.Cslu.RecTraces) :
    (recTracesOfStateCosted t).val = Acorn.Cslu.recTracesOfState? t := by
  unfold recTracesOfStateCosted Acorn.Cslu.recTracesOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem recDynOfStateCosted_val (d : Acorn.Cslu.RecDyn) :
    (recDynOfStateCosted d).val = Acorn.Cslu.recDynOfState? d := by
  unfold recDynOfStateCosted Acorn.Cslu.recDynOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val,
    admitSatFinArrToVecCosted_val, optBind_eq_bind]

theorem recWiringOfStateCosted_val (wr : Acorn.Cslu.RecWiring) :
    (recWiringOfStateCosted wr).val = Acorn.Cslu.recWiringOfState? wr := by
  unfold recWiringOfStateCosted Acorn.Cslu.recWiringOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitFinStrictArrToVecCosted_val,
    admitArrToVecCosted_val, admitSatFinArrToVecCosted_val, admitExactArrToVecCosted_val,
    optBind_eq_bind]

theorem recOfStateCosted_val (r : Acorn.Cslu.RecState) :
    (recOfStateCosted r).val = Acorn.Cslu.recOfState? r := by
  unfold recOfStateCosted Acorn.Cslu.recOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, recParamsOfStateCosted_val,
    recTracesOfStateCosted_val, recDynOfStateCosted_val, recWiringOfStateCosted_val,
    optBind_eq_bind]

theorem propTracesOfStateCosted_val (actCount : Nat) (tr : Acorn.Cslu.ProposerTraces) :
    (propTracesOfStateCosted actCount tr).val = Acorn.Cslu.propTracesOfState? actCount tr := by
  unfold propTracesOfStateCosted Acorn.Cslu.propTracesOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem propVarOfStateCosted_val (vs : Acorn.Cslu.ProposerVar) :
    (propVarOfStateCosted vs).val = Acorn.Cslu.propVarOfState? vs := by
  unfold propVarOfStateCosted Acorn.Cslu.propVarOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem propTdOfStateCosted_val (actCount : Nat) (td : Acorn.Cslu.ProposerTd) :
    (propTdOfStateCosted actCount td).val = Acorn.Cslu.propTdOfState? actCount td := by
  unfold propTdOfStateCosted Acorn.Cslu.propTdOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val,
    admitSatFinArrToVecCosted_val, optBind_eq_bind]

theorem propScoresOfStateCosted_val (sc : Acorn.Cslu.ProposerScores) :
    (propScoresOfStateCosted sc).val = Acorn.Cslu.propScoresOfState? sc := by
  unfold propScoresOfStateCosted Acorn.Cslu.propScoresOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val,
    admitFinStrictArrToVecCosted_val, optBind_eq_bind]

theorem propOfStateCosted_val (actCount : Nat) (p : Acorn.Cslu.ProposerState) :
    (propOfStateCosted actCount p).val = Acorn.Cslu.propOfState? actCount p := by
  unfold propOfStateCosted Acorn.Cslu.propOfState?
  simp only [CostedWith.bind_val, CostedWith.op_val, propTracesOfStateCosted_val,
    propVarOfStateCosted_val, propTdOfStateCosted_val, propScoresOfStateCosted_val,
    optBind_eq_bind]

theorem prevOfRecordCosted_val {actCount : Nat} (pr : Acorn.R2A2Cap.PrevRecord actCount) :
    (prevOfRecordCosted pr).val = Acorn.R2A2Cap.prevOfRecord? pr := by
  unfold prevOfRecordCosted Acorn.R2A2Cap.prevOfRecord?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem csluPrevOfRecordCosted_val {actCount : Nat} (pr : Acorn.Cslu.CsluPrevRecord actCount) :
    (csluPrevOfRecordCosted pr).val = Acorn.Cslu.csluPrevOfRecord? pr := by
  unfold csluPrevOfRecordCosted Acorn.Cslu.csluPrevOfRecord?
  simp only [CostedWith.bind_val, CostedWith.op_val, prevOfRecordCosted_val,
    admitArrToVecCosted_val, optBind_eq_bind]

theorem optCsluPrevOfRecordCosted_val {actCount : Nat}
    (pr? : Option (Acorn.Cslu.CsluPrevRecord actCount)) :
    (optCsluPrevOfRecordCosted pr?).val =
      match pr? with
      | none => some none
      | some p => (Acorn.Cslu.csluPrevOfRecord? p).map some := by
  unfold optCsluPrevOfRecordCosted
  cases pr? with
  | none => simp only [CostedWith.op_val]
  | some p => simp only [CostedWith.bind_val, CostedWith.op_val, csluPrevOfRecordCosted_val]

theorem csluStateToSnapshotCosted_val (w : Acorn.Wire.WireInterface)
    (s : Acorn.Cslu.WireState w) :
    (csluStateToSnapshotCosted w s).val = Acorn.Cslu.CsluSnapshot.ofState w s := by
  unfold csluStateToSnapshotCosted Acorn.Cslu.CsluSnapshot.ofState
  simp only [CostedWith.bind_val, CostedWith.op_val, sparseOfParamsCosted_val,
    crossOfStateCosted_val, readoutOfParamsCosted_val, memHeadOfStateCosted_val,
    statsOfUnitStatsCosted_val, recOfStateCosted_val, propOfStateCosted_val,
    optCsluPrevOfRecordCosted_val, optBind_eq_bind]
  cases s.prev <;> rfl

theorem csluOr2Or3StepSnapshotCosted_val (w : Acorn.Wire.WireInterface)
    (csluCfg : Acorn.Cslu.Config) (hCfg : csluCfg = Acorn.Cslu.Config.forWire w)
    (snap : Acorn.Cslu.CsluSnapshot w)
    (or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s })
    (or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s })
    (percept : Acorn.Poly.PolyPercept w.iface) :
    let rawIn : Acorn.Or3.CsluOr2Or3State w :=
      { cslu := snap.toState w, or2 := or2.val, or3 := or3.val }
    let raw := Acorn.Or3.csluOr2Or3Step w rawIn percept
    let out := (csluOr2Or3StepSnapshotCosted w csluCfg snap or2 or3 percept).val
    out.1 = raw.1 ∧
      out.2.1 = (Acorn.Cslu.CsluSnapshot.ofState w raw.2.cslu).getD snap ∧
      out.2.2.1.val = raw.2.or2 ∧
      out.2.2.2.val = raw.2.or3 := by
  unfold csluOr2Or3StepSnapshotCosted
  simp only [CostedWith.bind_val, CostedWith.attach_val, CostedWith.mapSite_val,
    CostedWith.op_val, csluSnapshotToStateCosted_val w csluCfg hCfg,
    Acorn.Or3.csluOr2Or3StepCosted_val, csluStateToSnapshotCosted_val]
  cases Acorn.Cslu.CsluSnapshot.ofState w
      (Acorn.Or3.csluOr2Or3Step w { cslu := snap.toState w, or2 := or2.val, or3 := or3.val }
        percept).2.cslu <;>
    exact ⟨trivial, rfl, trivial, trivial⟩

@[expose] def csluMapWork (n : Nat) (κ : CostsOf AgentSite) : Nat :=
  foldNatWork n (κ (.cslu .scalarOp)) κ

@[expose] def csluAdmitWork (n : Nat) (κ : CostsOf AgentSite) : Nat :=
  foldNatWork n (κ (.cslu .scalarOp)) κ + κ .bridgeStep

private theorem mapVecToArrCosted_within {α β : Type} (f : α → β) (fb : β) {n : Nat}
    (v : Vector α n) (κ : CostsOf AgentSite) :
    (mapVecToArrCosted f fb v).Within κ (csluMapWork n κ) :=
  foldNatCosted_within _ _ _ κ _ fun _ _ =>
    CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.cslu)

private theorem admitArrToVecCosted_within {α : Type} (admit : Binary32 → Option α)
    (n : Nat) (arr : Array Binary32) (κ : CostsOf AgentSite) :
    (admitArrToVecCosted admit n arr).Within κ (csluAdmitWork n κ) := by
  unfold admitArrToVecCosted csluAdmitWork
  exact CostedWith.ite_within
    (fun _ => CostedWith.bind_within_all
      (foldNatCosted_within _ _ _ κ _ fun _ _ =>
        CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.cslu))
      fun _ => CostedWith.op_within .bridgeStep _ κ)
    (fun _ => (CostedWith.op_within .bridgeStep none κ).mono (by omega))

private theorem admitFinStrictArrToVecCosted_within (k n : Nat) (arr : Array Nat)
    (κ : CostsOf AgentSite) :
    (admitFinStrictArrToVecCosted k n arr).Within κ (csluAdmitWork n κ) := by
  unfold admitFinStrictArrToVecCosted csluAdmitWork
  exact CostedWith.ite_within
    (fun _ => CostedWith.bind_within_all
      (foldNatCosted_within _ _ _ κ _ fun _ _ =>
        CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.cslu))
      fun _ => CostedWith.op_within .bridgeStep _ κ)
    (fun _ => (CostedWith.op_within .bridgeStep none κ).mono (by omega))

private theorem admitSatFinArrToVecCosted_within {k : Nat} (f : Nat → Fin k) (zero : Fin k)
    (n : Nat) (arr : Array Nat) (κ : CostsOf AgentSite) :
    (admitSatFinArrToVecCosted f zero n arr).Within κ (csluAdmitWork n κ) := by
  unfold admitSatFinArrToVecCosted csluAdmitWork
  exact CostedWith.ite_within
    (fun _ => CostedWith.bind_within_all
      (foldNatCosted_within _ _ _ κ _ fun _ _ =>
        CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.cslu))
      fun _ => CostedWith.op_within .bridgeStep _ κ)
    (fun _ => (CostedWith.op_within .bridgeStep none κ).mono (by omega))

@[expose] def csluSnapshotToStateWork (actCount : Nat) (κ : CostsOf AgentSite) : Nat :=
  let m := fun n => csluMapWork n κ
  let br := κ .bridgeStep
  let spW := 2 * m 512 + 3 * m 64 + br
  let crW := m 32 + m 512 + br
  let hdW := 8 * m (actCount * 64) + 4 * m actCount + br
  let mhW := 4 * m (actCount * 16) + br
  let stW := 4 * m 64 + br
  let recW := (2 * m 16 + 2 * m 256 + br) + (4 * m 16 + 4 * m 256 + br) +
    (6 * m 16 + br) + (3 * m 256 + br) + br
  let propW := (3 * m 64 + 4 * m (actCount * 64) + br) + (5 * m 64 + br) +
    (3 * m actCount + br) + (3 * m 64 + m 32 + m 16 + br) + br
  let prW := (4 * m 64 + br) + m 16 + br + br
  spW + crW + hdW + mhW + stW + recW + propW + prW + br

@[expose] def csluStateToSnapshotWork (actCount : Nat) (κ : CostsOf AgentSite) : Nat :=
  let a := fun n => csluAdmitWork n κ
  let br := κ .bridgeStep
  let spW := 2 * a 512 + 3 * a 64 + br
  let crW := a 32 + a 512 + 3 * br
  let hdW := 8 * a (actCount * 64) + 4 * a actCount + br
  let mhW := 4 * a (actCount * 16) + br
  let stW := 4 * a 64 + br
  let recW := (2 * a 16 + 2 * a 256 + br) + (4 * a 16 + 4 * a 256 + br) +
    (6 * a 16 + br) + (3 * a 256 + 2 * br) + br
  let propW := (3 * a 64 + 4 * a (actCount * 64) + br) + (5 * a 64 + br) +
    (3 * a actCount + br) + (3 * a 64 + a 32 + a 16 + br) + br
  let prW := (4 * a 64 + br) + a 16 + br + br
  spW + crW + hdW + mhW + stW + recW + propW + prW + br

private theorem sparseToParamsCosted_within (sp : Acorn.R2A2Cap.SparseSnapshot)
    (κ : CostsOf AgentSite) :
    (sparseToParamsCosted sp).Within κ (2 * csluMapWork 512 κ + 3 * csluMapWork 64 κ + κ .bridgeStep) := by
  unfold sparseToParamsCosted
  refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.R2A2Cap.r2a2CapSparseCount, Acorn.R2A2Cap.r2a2CapBankSize]
  omega

private theorem crossToStateCosted_within (cr : Acorn.Cslu.CrossExtraSnapshot)
    (κ : CostsOf AgentSite) :
    (crossToStateCosted cr).Within κ (csluMapWork 32 κ + csluMapWork 512 κ + κ .bridgeStep) := by
  unfold crossToStateCosted
  refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.Cslu.csluHalfBank, Acorn.R2A2Cap.r2a2CapSparseCount]
  omega

private theorem readoutToParamsCosted_within {actCount : Nat}
    (hd : Acorn.R2A2Cap.ReadoutSnapshot actCount) (κ : CostsOf AgentSite) :
    (readoutToParamsCosted hd).Within κ
      (8 * csluMapWork (actCount * 64) κ + 4 * csluMapWork actCount κ + κ .bridgeStep) := by
  unfold readoutToParamsCosted
  refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize]
  omega

private theorem memHeadToStateCosted_within {actCount : Nat}
    (mh : Acorn.Cslu.MemReadoutSnapshot actCount) (κ : CostsOf AgentSite) :
    (memHeadToStateCosted mh).Within κ (4 * csluMapWork (actCount * 16) κ + κ .bridgeStep) := by
  unfold memHeadToStateCosted
  refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.Cslu.csluMemUnits]
  omega

private theorem statsToUnitStatsCosted_within (st : Acorn.R2A2Cap.UnitStatsSnapshot)
    (κ : CostsOf AgentSite) :
    (statsToUnitStatsCosted st).Within κ (4 * csluMapWork 64 κ + κ .bridgeStep) := by
  unfold statsToUnitStatsCosted
  refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.R2A2Cap.r2a2CapBankSize]
  omega

private theorem recToStateCosted_within (r : Acorn.Cslu.RecSnapshot) (κ : CostsOf AgentSite) :
    (recToStateCosted r).Within κ
      ((2 * csluMapWork 16 κ + 2 * csluMapWork 256 κ + κ .bridgeStep) +
        (4 * csluMapWork 16 κ + 4 * csluMapWork 256 κ + κ .bridgeStep) +
        (6 * csluMapWork 16 κ + κ .bridgeStep) +
        (3 * csluMapWork 256 κ + κ .bridgeStep) + κ .bridgeStep) := by
  have hP : (recParamsToStateCosted r.1.1).Within κ
      (2 * csluMapWork 16 κ + 2 * csluMapWork 256 κ + κ .bridgeStep) := by
    unfold recParamsToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemUnits, Acorn.Cslu.csluMemSlots]
    omega
  have hT : (recTracesToStateCosted r.1.2).Within κ
      (4 * csluMapWork 16 κ + 4 * csluMapWork 256 κ + κ .bridgeStep) := by
    unfold recTracesToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemUnits, Acorn.Cslu.csluMemSlots]
    omega
  have hD : (recDynToStateCosted r.2.1).Within κ (6 * csluMapWork 16 κ + κ .bridgeStep) := by
    unfold recDynToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemUnits]
    omega
  have hW : (recWiringToStateCosted r.2.2).Within κ (3 * csluMapWork 256 κ + κ .bridgeStep) := by
    unfold recWiringToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemSlots]
    omega
  unfold recToStateCosted
  refine (CostedWith.bind_within_all hP fun _ =>
    CostedWith.bind_within_all hT fun _ =>
    CostedWith.bind_within_all hD fun _ =>
    CostedWith.bind_within_all hW fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  omega

private theorem propToStateCosted_within {actCount : Nat}
    (p : Acorn.Cslu.ProposerSnapshot actCount) (κ : CostsOf AgentSite) :
    (propToStateCosted p).Within κ
      ((3 * csluMapWork 64 κ + 4 * csluMapWork (actCount * 64) κ + κ .bridgeStep) +
        (5 * csluMapWork 64 κ + κ .bridgeStep) +
        (3 * csluMapWork actCount κ + κ .bridgeStep) +
        (3 * csluMapWork 64 κ + csluMapWork 32 κ + csluMapWork 16 κ + κ .bridgeStep) +
        κ .bridgeStep) := by
  have hTr : (propTracesToStateCosted p.1.1).Within κ
      (3 * csluMapWork 64 κ + 4 * csluMapWork (actCount * 64) κ + κ .bridgeStep) := by
    unfold propTracesToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluObsDim]
    omega
  have hVar : (propVarToStateCosted p.1.2).Within κ (5 * csluMapWork 64 κ + κ .bridgeStep) := by
    unfold propVarToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluObsDim]
    omega
  have hTd : (propTdToStateCosted p.2.1).Within κ (3 * csluMapWork actCount κ + κ .bridgeStep) := by
    unfold propTdToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    omega
  have hSc : (propScoresToStateCosted p.2.2).Within κ
      (3 * csluMapWork 64 κ + csluMapWork 32 κ + csluMapWork 16 κ + κ .bridgeStep) := by
    unfold propScoresToStateCosted
    refine (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (mapVecToArrCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluObsDim, Acorn.Cslu.csluTopChans, Acorn.Cslu.csluTopVar]
    omega
  unfold propToStateCosted
  refine (CostedWith.bind_within_all hTr fun _ =>
    CostedWith.bind_within_all hVar fun _ =>
    CostedWith.bind_within_all hTd fun _ =>
    CostedWith.bind_within_all hSc fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  omega

private theorem optCsluPrevToRecordCosted_within {actCount : Nat}
    (pr? : Option (Acorn.Cslu.CsluPrevSnapshot actCount)) (κ : CostsOf AgentSite) :
    (optCsluPrevToRecordCosted pr?).Within κ
      ((4 * csluMapWork 64 κ + κ .bridgeStep) + csluMapWork 16 κ + κ .bridgeStep + κ .bridgeStep) := by
  unfold optCsluPrevToRecordCosted
  cases pr? with
  | none =>
    refine (CostedWith.op_within .bridgeStep none κ).mono ?_
    omega
  | some p =>
    unfold csluPrevToRecordCosted prevToRecordCosted
    refine (CostedWith.bind_within_all
      (CostedWith.bind_within_all
        (CostedWith.bind_within_all (mapVecToArrCosted_within _ _ p.1.obs κ) fun _ =>
          CostedWith.bind_within_all (mapVecToArrCosted_within _ _ p.1.feats κ) fun _ =>
          CostedWith.bind_within_all (mapVecToArrCosted_within _ _ p.1.pPre κ) fun _ =>
          CostedWith.bind_within_all (mapVecToArrCosted_within _ _ p.1.qPre κ) fun _ =>
          CostedWith.op_within .bridgeStep _ κ) fun _ =>
        CostedWith.bind_within_all (mapVecToArrCosted_within _ _ p.2 κ) fun _ =>
        CostedWith.op_within .bridgeStep _ κ)
      fun _ => CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize, Acorn.Cslu.csluMemUnits]
    omega

theorem csluSnapshotToStateCosted_within (w : Acorn.Wire.WireInterface)
    (csluCfg : Acorn.Cslu.Config) (snap : Acorn.Cslu.CsluSnapshot w)
    (κ : CostsOf AgentSite) :
    (csluSnapshotToStateCosted w csluCfg snap).Within κ
      (csluSnapshotToStateWork w.iface.maxActions.word.toNat κ) := by
  unfold csluSnapshotToStateCosted csluSnapshotToStateWork
  refine (CostedWith.bind_within_all (sparseToParamsCosted_within snap.sparse κ) fun _ =>
    CostedWith.bind_within_all (crossToStateCosted_within snap.cross κ) fun _ =>
    CostedWith.bind_within_all (readoutToParamsCosted_within snap.head κ) fun _ =>
    CostedWith.bind_within_all (memHeadToStateCosted_within snap.memHead κ) fun _ =>
    CostedWith.bind_within_all (statsToUnitStatsCosted_within snap.stats κ) fun _ =>
    CostedWith.bind_within_all (recToStateCosted_within snap.mem κ) fun _ =>
    CostedWith.bind_within_all (propToStateCosted_within snap.prop κ) fun _ =>
    CostedWith.bind_within_all (optCsluPrevToRecordCosted_within snap.prev κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only
  omega

private theorem sparseOfParamsCosted_within (sp : Acorn.R2A2Cap.SparseParams)
    (κ : CostsOf AgentSite) :
    (sparseOfParamsCosted sp).Within κ (2 * csluAdmitWork 512 κ + 3 * csluAdmitWork 64 κ + κ .bridgeStep) := by
  unfold sparseOfParamsCosted
  refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.R2A2Cap.r2a2CapSparseCount, Acorn.R2A2Cap.r2a2CapBankSize]
  omega

private theorem crossOfStateCosted_within (cr : Acorn.Cslu.CrossExtra)
    (κ : CostsOf AgentSite) :
    (crossOfStateCosted cr).Within κ (csluAdmitWork 32 κ + csluAdmitWork 512 κ + 3 * κ .bridgeStep) := by
  unfold crossOfStateCosted admitExactArrToVecCosted
  refine (CostedWith.bind_within_all (admitFinStrictArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .bridgeStep _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .bridgeStep _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.Cslu.csluHalfBank, Acorn.R2A2Cap.r2a2CapSparseCount]
  omega

private theorem readoutOfParamsCosted_within (actCount : Nat) (hd : Acorn.R2A2Cap.ReadoutParams)
    (κ : CostsOf AgentSite) :
    (readoutOfParamsCosted actCount hd).Within κ
      (8 * csluAdmitWork (actCount * 64) κ + 4 * csluAdmitWork actCount κ + κ .bridgeStep) := by
  unfold readoutOfParamsCosted
  refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize]
  omega

private theorem memHeadOfStateCosted_within (actCount : Nat) (mh : Acorn.Cslu.MemReadout)
    (κ : CostsOf AgentSite) :
    (memHeadOfStateCosted actCount mh).Within κ
      (4 * csluAdmitWork (actCount * 16) κ + κ .bridgeStep) := by
  unfold memHeadOfStateCosted
  refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.Cslu.csluMemUnits]
  omega

private theorem statsOfUnitStatsCosted_within (st : Acorn.R2A2Cap.UnitStats)
    (κ : CostsOf AgentSite) :
    (statsOfUnitStatsCosted st).Within κ (4 * csluAdmitWork 64 κ + κ .bridgeStep) := by
  unfold statsOfUnitStatsCosted
  refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
    CostedWith.bind_within_all (admitSatFinArrToVecCosted_within _ _ _ _ κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only [Acorn.R2A2Cap.r2a2CapBankSize]
  omega

private theorem recOfStateCosted_within (r : Acorn.Cslu.RecState) (κ : CostsOf AgentSite) :
    (recOfStateCosted r).Within κ
      ((2 * csluAdmitWork 16 κ + 2 * csluAdmitWork 256 κ + κ .bridgeStep) +
        (4 * csluAdmitWork 16 κ + 4 * csluAdmitWork 256 κ + κ .bridgeStep) +
        (6 * csluAdmitWork 16 κ + κ .bridgeStep) +
        (3 * csluAdmitWork 256 κ + 2 * κ .bridgeStep) + κ .bridgeStep) := by
  have hP : (recParamsOfStateCosted r.params).Within κ
      (2 * csluAdmitWork 16 κ + 2 * csluAdmitWork 256 κ + κ .bridgeStep) := by
    unfold recParamsOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemUnits, Acorn.Cslu.csluMemSlots]
    omega
  have hT : (recTracesOfStateCosted r.traces).Within κ
      (4 * csluAdmitWork 16 κ + 4 * csluAdmitWork 256 κ + κ .bridgeStep) := by
    unfold recTracesOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemUnits, Acorn.Cslu.csluMemSlots]
    omega
  have hD : (recDynOfStateCosted r.dyn).Within κ (6 * csluAdmitWork 16 κ + κ .bridgeStep) := by
    unfold recDynOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitSatFinArrToVecCosted_within _ _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemUnits]
    omega
  have hW : (recWiringOfStateCosted r.wiring).Within κ
      (3 * csluAdmitWork 256 κ + 2 * κ .bridgeStep) := by
    unfold recWiringOfStateCosted admitExactArrToVecCosted
    refine (CostedWith.bind_within_all (admitFinStrictArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitSatFinArrToVecCosted_within _ _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (CostedWith.op_within .bridgeStep _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluMemSlots]
    omega
  unfold recOfStateCosted
  refine (CostedWith.bind_within_all hP fun _ =>
    CostedWith.bind_within_all hT fun _ =>
    CostedWith.bind_within_all hD fun _ =>
    CostedWith.bind_within_all hW fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  omega

private theorem propOfStateCosted_within (actCount : Nat) (p : Acorn.Cslu.ProposerState)
    (κ : CostsOf AgentSite) :
    (propOfStateCosted actCount p).Within κ
      ((3 * csluAdmitWork 64 κ + 4 * csluAdmitWork (actCount * 64) κ + κ .bridgeStep) +
        (5 * csluAdmitWork 64 κ + κ .bridgeStep) +
        (3 * csluAdmitWork actCount κ + κ .bridgeStep) +
        (3 * csluAdmitWork 64 κ + csluAdmitWork 32 κ + csluAdmitWork 16 κ + κ .bridgeStep) +
        κ .bridgeStep) := by
  have hTr : (propTracesOfStateCosted actCount p.traces).Within κ
      (3 * csluAdmitWork 64 κ + 4 * csluAdmitWork (actCount * 64) κ + κ .bridgeStep) := by
    unfold propTracesOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluObsDim]
    omega
  have hVar : (propVarOfStateCosted p.varStats).Within κ
      (5 * csluAdmitWork 64 κ + κ .bridgeStep) := by
    unfold propVarOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluObsDim]
    omega
  have hTd : (propTdOfStateCosted actCount p.tdStats).Within κ
      (3 * csluAdmitWork actCount κ + κ .bridgeStep) := by
    unfold propTdOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitSatFinArrToVecCosted_within _ _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    omega
  have hSc : (propScoresOfStateCosted p.scores).Within κ
      (3 * csluAdmitWork 64 κ + csluAdmitWork 32 κ + csluAdmitWork 16 κ + κ .bridgeStep) := by
    unfold propScoresOfStateCosted
    refine (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitFinStrictArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.bind_within_all (admitFinStrictArrToVecCosted_within _ _ _ κ) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.Cslu.csluObsDim, Acorn.Cslu.csluTopChans, Acorn.Cslu.csluTopVar]
    omega
  unfold propOfStateCosted
  refine (CostedWith.bind_within_all hTr fun _ =>
    CostedWith.bind_within_all hVar fun _ =>
    CostedWith.bind_within_all hTd fun _ =>
    CostedWith.bind_within_all hSc fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  omega

private theorem optCsluPrevOfRecordCosted_within {actCount : Nat}
    (pr? : Option (Acorn.Cslu.CsluPrevRecord actCount)) (κ : CostsOf AgentSite) :
    (optCsluPrevOfRecordCosted pr?).Within κ
      ((4 * csluAdmitWork 64 κ + κ .bridgeStep) + csluAdmitWork 16 κ + κ .bridgeStep + κ .bridgeStep) := by
  unfold optCsluPrevOfRecordCosted
  cases pr? with
  | none =>
    refine (CostedWith.op_within .bridgeStep _ κ).mono ?_
    omega
  | some p =>
    unfold csluPrevOfRecordCosted prevOfRecordCosted
    refine (CostedWith.bind_within_all
      (CostedWith.bind_within_all
        (CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
          CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
          CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
          CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
          CostedWith.op_within .bridgeStep _ κ) fun _ =>
        CostedWith.bind_within_all (admitArrToVecCosted_within _ _ _ κ) fun _ =>
        CostedWith.op_within .bridgeStep _ κ)
      fun _ => CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize, Acorn.Cslu.csluMemUnits]
    omega

theorem csluStateToSnapshotCosted_within (w : Acorn.Wire.WireInterface)
    (s : Acorn.Cslu.WireState w) (κ : CostsOf AgentSite) :
    (csluStateToSnapshotCosted w s).Within κ
      (csluStateToSnapshotWork w.iface.maxActions.word.toNat κ) := by
  unfold csluStateToSnapshotCosted csluStateToSnapshotWork
  refine (CostedWith.bind_within_all (sparseOfParamsCosted_within s.sparse κ) fun _ =>
    CostedWith.bind_within_all (crossOfStateCosted_within s.cross κ) fun _ =>
    CostedWith.bind_within_all (readoutOfParamsCosted_within _ s.head κ) fun _ =>
    CostedWith.bind_within_all (memHeadOfStateCosted_within _ s.memHead κ) fun _ =>
    CostedWith.bind_within_all (statsOfUnitStatsCosted_within s.stats κ) fun _ =>
    CostedWith.bind_within_all (recOfStateCosted_within s.mem κ) fun _ =>
    CostedWith.bind_within_all (propOfStateCosted_within _ s.prop κ) fun _ =>
    CostedWith.bind_within_all (optCsluPrevOfRecordCosted_within s.prev κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only
  omega

@[expose] def defaultTrackEventWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Acorn.V2.SmdpOptionPlanner.smdpChooseOptionWorkBound cfg.plannerConfig (κ ∘ AgentSite.smdp) +
    κ .smdpHook

@[expose] def defaultStepSignalsWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  defaultTrackEventWork cfg κ +
    (firstLegalActionWork cfg.maxActions.word.toNat κ +
      (Library.ofFn.work (κ .visit) cfg.optionCount (κ .smdpHook) +
        (Library.ofFn.work (κ .visit) cfg.optionCount (κ .smdpHook) +
          (Library.ofFn.work (κ .visit) cfg.optionCount
            (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .smdpHook)) +
            κ .smdpHook))))

@[expose] def encodeAndRtuLatentWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  encodeObsWork cfg maxTokens maxScalars κ +
    (Library.ofFn.work (κ .visit) cfg.obsDim (κ .bridgeStep) +
      (Acorn.DiagonalRtu.linearStepWork (κ ∘ AgentSite.rtu) cfg.rtuUnits cfg.obsDim +
        (Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep) + κ .bridgeStep)))

theorem defaultTrackEventCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (κ : CostsOf AgentSite) :
    (defaultTrackEventCosted cfg planner zLatent).Within κ (defaultTrackEventWork cfg κ) := by
  unfold defaultTrackEventCosted defaultTrackEventWork
  refine CostedWith.dite_within (fun hOpt => ?_) (fun _ => ?_)
  · cases planner.track.isIdle with
    | true =>
      simp only [↓reduceIte]
      exact CostedWith.bind_within_all
        (CostedWith.mapSite_within
          (Acorn.V2.SmdpOptionPlanner.smdpChooseOptionCosted_within planner zLatent hOpt _))
        fun _ => CostedWith.op_within .smdpHook _ κ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (CostedWith.op_within .smdpHook _ κ).mono (Nat.le_add_left _ _)
  · exact (CostedWith.op_within .smdpHook _ κ).mono (Nat.le_add_left _ _)

theorem defaultStepSignalsCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) (κ : CostsOf AgentSite) :
    (defaultStepSignalsCosted cfg planner zLatent mask action).Within κ
      (defaultStepSignalsWork cfg κ) := by
  unfold defaultStepSignalsCosted defaultStepSignalsWork defaultOptionNextPoliciesCosted
  refine CostedWith.bind_within_all (defaultTrackEventCosted_within cfg planner zLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  exact CostedWith.op_within .smdpHook _ κ

theorem encodeAndRtuLatentFieldsCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs).Within κ
      (encodeAndRtuLatentWork cfg maxTokens maxScalars κ) := by
  unfold encodeAndRtuLatentFieldsCosted encodeAndRtuLatentWork unitScalarVecToBinary32Costed
    rtuOutToLatentCosted
  refine CostedWith.bind_within_all (encodeObsCosted_within cfg obs κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.mapSite_within
      (Acorn.DiagonalRtu.linearStepCosted_within .tanh rtuParams rtuState _ _))
    fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  exact CostedWith.op_within .bridgeStep _ κ

theorem encodeAndRtuLatentCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndRtuLatentCosted cfg state obs).Within κ
      (encodeAndRtuLatentWork cfg maxTokens maxScalars κ) :=
  encodeAndRtuLatentFieldsCosted_within cfg state.rtuParams state.rtuState obs κ

theorem encodeAndRtuLatent_nextRtuState_eq {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeAndRtuLatentCosted cfg state obs).val.nextRtuState =
      (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
        (unitScalarVecToBinary32 (encodeObs cfg obs))).val.2 := by
  have hU : (unitScalarVecToBinary32Costed (encodeObs cfg obs)).val =
      unitScalarVecToBinary32 (encodeObs cfg obs) := by
    unfold unitScalarVecToBinary32Costed unitScalarVecToBinary32
    simp only [CostedWith.ofFn_val, CostedWith.op_val]
  unfold encodeAndRtuLatentCosted encodeAndRtuLatentFieldsCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val, encodeObs_val_eq]
  rw [hU]

theorem encodeAndRtuLatent_zLatent_get {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (i : Fin cfg.latentDim) :
    (encodeAndRtuLatentCosted cfg state obs).val.zLatent.get i =
      let rtuOut := (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
        (unitScalarVecToBinary32 (encodeObs cfg obs))).val.1
      Bounded32.project Acorn.Poly.unitSigned
        (if h : i.val < cfg.rtuUnits then
          rtuOut.out1.get ⟨i.val, h⟩
        else
          rtuOut.out2.get ⟨i.val - cfg.rtuUnits, by
            have hLt := i.isLt
            unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim at hLt
            omega⟩) := by
  have hU : (unitScalarVecToBinary32Costed (encodeObs cfg obs)).val =
      unitScalarVecToBinary32 (encodeObs cfg obs) := by
    unfold unitScalarVecToBinary32Costed unitScalarVecToBinary32
    simp only [CostedWith.ofFn_val, CostedWith.op_val]
  unfold encodeAndRtuLatentCosted encodeAndRtuLatentFieldsCosted rtuOutToLatentCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val,
    CostedWith.op_val, encodeObs_val_eq]
  rw [hU]
  exact Vector.getElem_ofFn i.isLt

end Acorn.V2.Agent
