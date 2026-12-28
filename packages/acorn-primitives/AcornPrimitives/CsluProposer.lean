module

public import AcornPrimitives.CsluCore

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

@[expose] def defaultMaxLinFloor64 : Binary64 := ⟨0x3f847ae147ae147b⟩
@[expose] def defaultS1Min : Binary32 := ⟨0x358637bd⟩
@[expose] def defaultS1Min64 : Binary64 := ⟨0x3eb0c6f7a0b5ed8d⟩
@[expose] def defaultW2Min64 : Binary64 := ⟨0x3d719799812dea11⟩
@[expose] def defaultZVarEps64 : Binary64 := ⟨0x3ddb7cdfd9d7bdbb⟩
@[expose] def defaultTrDiv64 : Binary64 := ⟨0x4004000000000000⟩
@[expose] def defaultTrCap64 : Binary64 := ⟨0x4000000000000000⟩
@[expose] def defaultVarDiv64 : Binary64 := ⟨0x4008000000000000⟩
@[expose] def defaultVarRecCap64 : Binary64 := ⟨0x3ff8000000000000⟩
@[expose] def defaultVarRecWt64 : Binary64 := ⟨0x3fe999999999999a⟩
@[expose] def defaultChanPeakDecay64 : Binary64 := ⟨0x3fee666666666666⟩
@[expose] def defaultVarScoreFloor : Binary32 := ⟨0x3d4ccccd⟩
@[expose] def defaultGBcastDefault : Binary32 := ⟨0x3d4ccccd⟩
@[expose] def defaultGBcastMin : Binary32 := ⟨0x38d1b717⟩

@[expose] def debiasEma32 (ema mass fb : Binary32) : Binary32 :=
  let mf := admit32 mass
  if Binary32.zero.less mf then
    admit32 (Conversion.narrow ((Conversion.widen (admit32 ema)).div (Conversion.widen mf)))
  else
    admit32 fb

@[expose] def nullVarFloor32 (s2Emp s2Null : Binary32) : Binary32 :=
  let e := admitNonneg32 s2Emp
  let n := admitNonneg32 s2Null
  if e.less n then n else e

@[expose] def eventWeight32 (pol : ProposerPolicy) (e x2 : Binary32) : Binary32 :=
  let ef := admitNonneg32 e
  if ef == .zero then .zero
  else
    let e64 := Conversion.widen ef
    let x64 := Conversion.widen (admitNonneg32 x2)
    let eps64 := Conversion.widen (admitNonneg32 pol.energyEps)
    let raw := Conversion.narrow (e64.div ((e64.add x64).add eps64))
    admitNonneg32 (raw.saturate .zero Binary32.one)

@[expose] def slotRewireEligible32 (pol : ProposerPolicy) (q : SlotQuery32) : Bool :=
  let su := admit32 q.slotUtil
  let cur := admit32 q.currentChanScore
  let cand := admit32 q.candChanScore
  let rhs := admit32 (pol.evictRatio.mul cand)
  q.proposalReady && decide (pol.minSlotAge ≤ q.slotAge) &&
    su.less pol.slotUtilCeiling && cur.less rhs

structure ProposerOps where
  debiasEma : Binary32 → Binary32 → Binary32 → Binary32
  nullVarFloor : Binary32 → Binary32 → Binary32
  eventWeight : ProposerPolicy → Binary32 → Binary32 → Binary32
  slotRewireEligible : ProposerPolicy → SlotQuery32 → Bool

@[expose, noinline] def defaultProposerOps : ProposerOps where
  debiasEma := debiasEma32
  nullVarFloor := nullVarFloor32
  eventWeight := eventWeight32
  slotRewireEligible := slotRewireEligible32

@[expose, noinline] def ema32Wide (ops : CsluOps) (om64 rate64 : Binary64)
    (old : Binary32) (val64 : Binary64) : Binary32 :=
  let o64 := Conversion.widen (admitCsluOp ops old)
  admitCsluOp ops (Conversion.narrow ((om64.mul o64).add (rate64.mul val64)))

@[expose, noinline] def emaNonneg32Wide (om64 rate64 : Binary64)
    (old : Binary32) (val64 : Binary64) : Binary32 :=
  let o64 := Conversion.widen (admitNonneg32 old)
  admitNonneg32 (Conversion.narrow ((om64.mul o64).add (rate64.mul val64)))

@[expose, noinline] def proposerUpdateTdStats (ops : CsluOps) (pOps : ProposerOps)
    (pol : ProposerPolicy) (tdStats : ProposerTd) (pa : Nat) (td : Binary32) :
    Binary64 × Binary64 × ProposerTd :=
  let trLv64 := Conversion.widen (admitNonneg32 pol.trDecay)
  let trOm64 := PortableTrig.one64.sub trLv64
  let tdRate64 := Conversion.widen (admitNonneg32 pol.tdEmaRate)
  let tdOm64 := PortableTrig.one64.sub tdRate64
  let td64 := Conversion.widen (admitCsluOp ops td)
  let oldMean := getB32 tdStats.tdMean pa
  let tdC64 := td64.sub (Conversion.widen (admitCsluOp ops oldMean))
  let newMean := ema32Wide ops trOm64 trLv64 oldMean td64
  let atd := abs32 (admitCsluOp ops td)
  let atd64 := Conversion.widen atd
  let mass := if defaultS1Min.less tdStats.s1Td then tdStats.s1Td else .zero
  let tdHat := pOps.debiasEma tdStats.tdEma mass atd
  let tdExc64 := atd64.sub (Conversion.widen (admitCsluOp ops tdHat))
  let tdEma' := emaNonneg32Wide tdOm64 tdRate64 tdStats.tdEma atd64
  let tdExcS2' := emaNonneg32Wide tdOm64 tdRate64 tdStats.tdExcS2 (tdExc64.mul tdExc64)
  let s1Td' := emaNonneg32Wide tdOm64 tdRate64 tdStats.s1Td PortableTrig.one64
  let oldDec := getB32 tdStats.actDecay pa
  let actDec' := admitNonneg32 (Conversion.narrow (trOm64.mul (Conversion.widen (admitNonneg32 oldDec))))
  let seen' := min 16 (getNat tdStats.actSeen pa + 1)
  (tdC64, tdExc64,
    { tdEma := tdEma'
      tdExcS2 := tdExcS2'
      s1Td := s1Td'
      varSeen := min 64 (tdStats.varSeen + 1)
      tdMean := setB32 tdStats.tdMean pa newMean
      actDecay := setB32 tdStats.actDecay pa actDec'
      actSeen := setNat tdStats.actSeen pa seen' })

@[expose, noinline] def proposerUpdateTraceCell (ops : CsluOps) (trOm64 trLv64 tdC64 : Binary64)
    (base j : Nat) (tr : ProposerTraces) : ProposerTraces :=
  let idx := base + j
  let g0 := tdC64.mul (Conversion.widen (getB32 tr.z0 j))
  let g1 := tdC64.mul (Conversion.widen (getB32 tr.z1 j))
  { tr with
    trM0 := setB32 tr.trM0 idx (ema32Wide ops trOm64 trLv64 (getB32 tr.trM0 idx) g0)
    trV0 := setB32 tr.trV0 idx (emaNonneg32Wide trOm64 trLv64 (getB32 tr.trV0 idx) (g0.mul g0))
    trM1 := setB32 tr.trM1 idx (ema32Wide ops trOm64 trLv64 (getB32 tr.trM1 idx) g1)
    trV1 := setB32 tr.trV1 idx (emaNonneg32Wide trOm64 trLv64 (getB32 tr.trV1 idx) (g1.mul g1)) }

@[expose, noinline] def proposerUpdateVarCell (ops : CsluOps) (pOps : ProposerOps)
    (pol : ProposerPolicy) (tdExc64 : Binary64) (prevObs x2Ema : Array Binary32)
    (j : Nat) (vs : ProposerVar) : ProposerVar :=
  let xj64 := Conversion.widen (getB32 prevObs j)
  let ej64 := xj64.mul xj64
  let ej32 := admitNonneg32 (Conversion.narrow ej64)
  let wj32 := pOps.eventWeight pol ej32 (getB32 x2Ema j)
  let av64 := (Conversion.widen (admitNonneg32 pol.varDecay)).mul (Conversion.widen (admitNonneg32 wj32))
  let omv64 := PortableTrig.one64.sub av64
  let gv64 := tdExc64.mul ej64
  let w2Old64 := Conversion.widen (admitNonneg32 (getB32 vs.varW2 j))
  let w2New := admitNonneg32 (Conversion.narrow
    (((omv64.mul omv64).mul w2Old64).add (av64.mul av64)))
  { varM := setB32 vs.varM j (ema32Wide ops omv64 av64 (getB32 vs.varM j) gv64)
    varS2 := setB32 vs.varS2 j (emaNonneg32Wide omv64 av64 (getB32 vs.varS2 j) (gv64.mul gv64))
    varE2 := setB32 vs.varE2 j (emaNonneg32Wide omv64 av64 (getB32 vs.varE2 j) (ej64.mul ej64))
    varS1 := setB32 vs.varS1 j (emaNonneg32Wide omv64 av64 (getB32 vs.varS1 j) PortableTrig.one64)
    varW2 := setB32 vs.varW2 j w2New }

@[expose, noinline] def proposerUpdateLearnCosted (ops : CsluOps) (pOps : ProposerOps)
    (cfg : Config) (prop : ProposerState) (pa : Nat) (td : Binary32)
    (prevObs : Array Binary32) : CostedWith CsluSite ProposerState :=
  let obsDim := cfg.baseCfg.obsDim
  let pol := cfg.proposer
  let (tdC64, tdExc64, tdStats') := proposerUpdateTdStats ops pOps pol prop.tdStats pa td
  let trLv64 := Conversion.widen (admitNonneg32 pol.trDecay)
  let trOm64 := PortableTrig.one64.sub trLv64
  let base := pa * obsDim
  let x2Ema := prop.traces.x2Ema
  CostedWith.bind
    (foldNatCosted obsDim (prop.traces, prop.varStats) fun (tr, vs) j =>
      let tr' := proposerUpdateTraceCell ops trOm64 trLv64 tdC64 base j tr
      let vs' := proposerUpdateVarCell ops pOps pol tdExc64 prevObs x2Ema j vs
      CostedWith.op .utilUpdate (tr', vs'))
    fun (traces', varStats') =>
      CostedWith.op .utilUpdate
        { prop with traces := traces', varStats := varStats', tdStats := tdStats' }

@[expose, noinline] def proposerAdvanceTracesCosted (ops : CsluOps) (cfg : Config)
    (prop : ProposerState) (obs : Array Binary32) (gBcast : Binary32) :
    CostedWith CsluSite ProposerState :=
  let obsDim := cfg.baseCfg.obsDim
  let pol := cfg.proposer
  let lam0 := Conversion.widen (admitNonneg32 pol.zFastLam)
  let om0 := PortableTrig.one64.sub lam0
  let gb := (admitNonneg32 gBcast).saturate defaultGBcastMin Binary32.one
  let gb64 := Conversion.widen gb
  let om1 := PortableTrig.one64.sub gb64
  let x2Rate64 := Conversion.widen (admitNonneg32 pol.tdEmaRate)
  let x2Om64 := PortableTrig.one64.sub x2Rate64
  let tr := prop.traces
  CostedWith.bind
    (foldNatCosted obsDim (tr.z0, tr.z1, tr.x2Ema) fun (z0a, z1a, x2a) j =>
      let xj64 := Conversion.widen (getB32 obs j)
      let nz0 := ema32Wide ops lam0 om0 (getB32 z0a j) xj64
      let nz1 := ema32Wide ops om1 gb64 (getB32 z1a j) xj64
      let nx2 := emaNonneg32Wide x2Om64 x2Rate64 (getB32 x2a j) (xj64.mul xj64)
      CostedWith.op .utilUpdate (setB32 z0a j nz0, setB32 z1a j nz1, setB32 x2a j nx2))
    fun (z0', z1', x2') =>
      CostedWith.op .utilUpdate
        { prop with traces := { tr with z0 := z0', z1 := z1', x2Ema := x2' } }

@[expose, noinline] def computeChanVarScores (pOps : ProposerOps) (cfg : Config)
    (tdStats : ProposerTd) (vs : ProposerVar) (j : Nat) : Binary64 × Binary32 :=
  if tdStats.varSeen < 64 then
    (PortableTrig.zero64, .zero)
  else
    let s1v := Conversion.widen (admitNonneg32 (getB32 vs.varS1 j))
    let w2v := Conversion.widen (admitNonneg32 (getB32 vs.varW2 j))
    if defaultS1Min64.less s1v && defaultW2Min64.less w2v then
      let vfJ := w2v.div s1v
      let vm := Conversion.widen (admit32 (getB32 vs.varM j))
      let s2Emp := admitNonneg32 (getB32 vs.varS2 j)
      let mass := if defaultS1Min.less tdStats.s1Td then tdStats.s1Td else .zero
      let tdS2Hat := pOps.debiasEma tdStats.tdExcS2 mass tdStats.tdExcS2
      let s2Null := admitNonneg32 (Conversion.narrow
        ((Conversion.widen (admitNonneg32 tdS2Hat)).mul
          (Conversion.widen (admitNonneg32 (getB32 vs.varE2 j)))))
      let s2Safe := Conversion.widen (admitNonneg32 (pOps.nullVarFloor s2Emp s2Null))
      let denom := PortableTrig.sqrtWide ((vfJ.mul s2Safe).add defaultZVarEps64)
      let zv := vm.div denom
      let azv := PortableTrig.abs64 zv
      let tauV := Conversion.widen (admitNonneg32 cfg.tauV)
      let sVarRec :=
        if tauV.less azv then
          let r := (azv.sub tauV).div defaultVarDiv64
          if defaultVarRecCap64.less r then defaultVarRecCap64 else r
        else PortableTrig.zero64
      let sVar64 :=
        if tauV.less zv then
          let r := (zv.sub tauV).div defaultVarDiv64
          if PortableTrig.one64.less r then PortableTrig.one64 else r
        else PortableTrig.zero64
      (sVarRec, admitNonneg32 (Conversion.narrow sVar64))
    else
      (PortableTrig.zero64, .zero)

@[expose, noinline] def channelTraceZ (trLv64 : Binary64) (tdStats : ProposerTd)
    (tr : ProposerTraces) (obsDim a j : Nat) : Binary64 :=
  if getNat tdStats.actSeen a < 16 then
    PortableTrig.zero64
  else
    let dec64 := Conversion.widen (admitNonneg32 (getB32 tdStats.actDecay a))
    let vf := (trLv64.div (PortableTrig.two64.sub trLv64)).mul (PortableTrig.one64.add dec64)
    let idx := a * obsDim + j
    let m0 := PortableTrig.abs64 (Conversion.widen (admit32 (getB32 tr.trM0 idx)))
    let s20 := Conversion.widen (admitNonneg32 (getB32 tr.trV0 idx))
    let z0 := m0.div (PortableTrig.sqrtWide ((vf.mul s20).add defaultZVarEps64))
    let m1 := PortableTrig.abs64 (Conversion.widen (admit32 (getB32 tr.trM1 idx)))
    let s21 := Conversion.widen (admitNonneg32 (getB32 tr.trV1 idx))
    let z1 := m1.div (PortableTrig.sqrtWide ((vf.mul s21).add defaultZVarEps64))
    if z0.less z1 then z1 else z0

@[expose] def topKBeats (obsDim : Nat) (isVar : Bool) (curIdx : Nat) (curVal : Binary32)
    (cIdx : Nat) (cVal : Binary32) : Bool :=
  let isEmpty := if isVar then decide (obsDim ≤ curIdx) else curVal.less .zero
  if isEmpty then
    curVal.less cVal
  else
    let bCur := gtTieBucketHalf curVal defaultBankTieScale64
    let bNew := gtTieBucketHalf cVal defaultBankTieScale64
    decide (bCur < bNew) || (decide (bCur = bNew) && decide (cIdx < curIdx))

@[expose, noinline] def insertTopKCosted (topN obsDim : Nat) (isVar : Bool) (idxs : Array Nat)
    (vals : Array Binary32) (ch : Nat) (score : Binary32) :
    CostedWith CsluSite (Array Nat × Array Binary32) :=
  CostedWith.bind
    (foldNatCosted topN (idxs, vals, ch, score) fun (ia, va, cIdx, cVal) k =>
      let curIdx := getNat ia k
      let cur := getB32 va k
      let next :=
        if topKBeats obsDim isVar curIdx cur cIdx cVal then
          (setNat ia k cIdx, setB32 va k cVal, curIdx, cur)
        else
          (ia, va, cIdx, cVal)
      CostedWith.op .compare next)
    fun (ia', va', _, _) => CostedWith.op .scalarOp (ia', va')

@[expose, noinline] def computeMaxLinCosted (obsDim actCount : Nat) (wLin : Array Binary32) :
    CostedWith CsluSite (Array Binary64 × Binary64) :=
  foldNatCosted obsDim (Array.mkEmpty obsDim, defaultMaxLinFloor64) fun (arr, maxL) j =>
    CostedWith.bind
      (foldNatCosted actCount PortableTrig.zero64 fun s a =>
        let wi := abs32 (admit32 (getB32 wLin (a * obsDim + j)))
        CostedWith.op .utilUpdate (s.add (Conversion.widen wi)))
      fun s64 =>
        let m' := if maxL.less s64 then s64 else maxL
        CostedWith.op .utilUpdate (arr.push s64, m')

@[expose, noinline] def proposerRefreshScoresCosted (pOps : ProposerOps) (cfg : Config)
    (actCount : Nat) (wLin : Array Binary32) (prop : ProposerState) :
    CostedWith CsluSite ProposerState :=
  let obsDim := cfg.baseCfg.obsDim
  let topN := min obsDim csluTopChansK
  let varN := min obsDim csluTopVarK
  let trLv64 := Conversion.widen (admitNonneg32 cfg.proposer.trDecay)
  let tauTr64 := Conversion.widen (admitNonneg32 cfg.tauTr)
  CostedWith.bind (computeMaxLinCosted obsDim actCount wLin) fun (linScores64, maxLin) =>
    CostedWith.bind (replicateArrayCosted topN 0) fun tcInit =>
      CostedWith.bind (replicateArrayCosted topN Binary32.one.negate) fun tvInit =>
        CostedWith.bind (replicateArrayCosted varN obsDim) fun vcInit =>
          CostedWith.bind (replicateArrayCosted varN defaultVarScoreFloor) fun vvInit =>
            CostedWith.bind
              (foldNatCosted obsDim
                (prop.scores.chanScore, prop.scores.chanPeak, prop.scores.varScore,
                  tcInit, tvInit, vcInit, vvInit)
                fun (cs, cp, vsArr, tc, tv, vc, vv) j =>
                  CostedWith.bind
                    (foldNatCosted actCount PortableTrig.zero64 fun maxZ a =>
                      let z := channelTraceZ trLv64 prop.tdStats prop.traces obsDim a j
                      CostedWith.op .utilUpdate (if maxZ.less z then z else maxZ))
                    fun maxZ =>
                      let sLin := (getB64 linScores64 j).div maxLin
                      let sTr :=
                        if tauTr64.less maxZ then
                          let r := (maxZ.sub tauTr64).div defaultTrDiv64
                          if defaultTrCap64.less r then defaultTrCap64 else r
                        else PortableTrig.zero64
                      let (sVarRec, sVar32) :=
                        computeChanVarScores pOps cfg prop.tdStats prop.varStats j
                      let inst := (sLin.add (PortableTrig.two64.mul sTr)).add
                        (defaultVarRecWt64.mul sVarRec)
                      let oldPk := Conversion.widen (admitNonneg32 (getB32 cp j))
                      let decPk := defaultChanPeakDecay64.mul oldPk
                      let pk64 := if decPk.less inst then inst else decPk
                      let score32 := admitNonneg32 (Conversion.narrow pk64)
                      CostedWith.bind (insertTopKCosted topN obsDim false tc tv j score32) fun (tc', tv') =>
                        CostedWith.bind (insertTopKCosted varN obsDim true vc vv j sVar32) fun (vc', vv') =>
                          CostedWith.op .utilUpdate
                            (setB32 cs j score32, setB32 cp j score32, setB32 vsArr j sVar32,
                              tc', tv', vc', vv'))
              fun (cs', cp', vs', tc', _, vc', _) =>
                CostedWith.bind
                  (foldNatCosted varN 0 fun cnt k =>
                    CostedWith.op .read (if getNat vc' k < obsDim then cnt + 1 else cnt))
                  fun varCnt =>
                    CostedWith.op .utilUpdate
                      { prop with
                        scores :=
                          { chanScore := cs', chanPeak := cp', varScore := vs',
                            topChans := tc', topVarChans := vc', topVarCount := varCnt } }

@[expose, noinline] def containsInSliceCosted (arr : Array Nat) (base count target : Nat) :
    CostedWith CsluSite Bool :=
  foldNatCosted count false fun found j =>
    CostedWith.op .read (found || getNat arr (base + j) == target)

@[expose, noinline] def proposerTopMissingCosted (prop : ProposerState) (existing : Array Nat)
    (base count : Nat) (minScore : Binary32) : CostedWith CsluSite (Option Nat) :=
  let pool := min 16 prop.scores.topChans.size
  foldNatCosted pool (none : Option Nat) fun picked? k =>
    match picked? with
    | some _ => CostedWith.op .read picked?
    | none =>
      let cand := getNat prop.scores.topChans k
      let sc := getB32 prop.scores.chanScore cand
      CostedWith.ite (sc.less minScore = true)
        (fun _ => CostedWith.op .compare none)
        (fun _ =>
          CostedWith.bind (containsInSliceCosted existing base count cand) fun isDup =>
            CostedWith.op .compare (if isDup then none else some cand))

theorem defaultProposerOps_fields :
    defaultProposerOps.debiasEma = debiasEma32 ∧
    defaultProposerOps.nullVarFloor = nullVarFloor32 ∧
    defaultProposerOps.eventWeight = eventWeight32 ∧
    defaultProposerOps.slotRewireEligible = slotRewireEligible32 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Acorn.Cslu
