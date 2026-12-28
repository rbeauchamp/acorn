module

public import AcornPrimitives.CsluRec

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

@[expose] def defaultCrossUtilFloor : Binary32 := ⟨0x3cf5c28f⟩
@[expose] def defaultCrossVarFloor : Binary32 := ⟨0x3dcccccd⟩
@[expose] def defaultMemActiveFloor : Binary32 := ⟨0x3d4ccccd⟩

@[expose, noinline] def dotWideCosted (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) : CostedWith CsluSite Binary64 :=
  foldNatCosted count init64 fun s i =>
    let wi := getB32 ws (base + i)
    let xi := getB32 xs i
    let next :=
      if wi == .zero || xi == .zero then s
      else s.add ((Conversion.widen wi).mul (Conversion.widen xi))
    CostedWith.op .readoutDot next

@[expose, noinline] def forwardPool0UnitCosted (ops : CsluOps) (cfg : Config)
    (sp : Acorn.R2A2Cap.SparseParams) (obs : Array Binary32) (u : Nat) :
    CostedWith CsluSite (Binary32 × Binary32 × Binary32) :=
  let obsDim := max 1 cfg.baseCfg.obsDim
  let halfFan := cfg.baseCfg.fanIn / 2
  let base := u * halfFan
  let p0 := Conversion.widen (admitCsluOp ops (getB32 sp.valB u))
  let q0 := Conversion.widen (admitCsluOp ops (getB32 sp.gateB u))
  CostedWith.bind
    (foldNatCosted halfFan (p0, q0) fun (ps, qs) k =>
      let idxP := (u * 17 + k * 5) % obsDim
      let idxQ := (u * 17 + (halfFan + k) * 5) % obsDim
      let xp := getB32 obs idxP
      let xq := getB32 obs idxQ
      let ps' :=
        if xp == .zero then ps
        else ps.add ((Conversion.widen (getB32 sp.valW (base + k))).mul (Conversion.widen xp))
      let qs' :=
        if xq == .zero then qs
        else qs.add ((Conversion.widen (getB32 sp.gateW (base + k))).mul (Conversion.widen xq))
      CostedWith.op .sparseForward (ps', qs'))
    fun (p64, q64) =>
      let p := admitCsluOp ops (Conversion.narrow p64)
      let q := admitCsluOp ops (Conversion.narrow q64)
      let f := sparseUnit32 (unitKindOf u) p q
      CostedWith.op .sparseForward (f, p, q)

@[expose, noinline] def forwardPool1UnitCosted (ops : CsluOps) (cfg : Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cross : CrossExtra)
    (obs hNext : Array Binary32) (u : Nat) :
    CostedWith CsluSite (Binary32 × Binary32 × Binary32) :=
  let halfB := cfg.baseCfg.bankSize / 2
  let halfFan := cfg.baseCfg.fanIn / 2
  let pu := u - halfB
  let ch := getNat cross.pool1ValIdx pu
  let xj := getB32 obs ch
  let p0 := Conversion.widen (admitCsluOp ops (getB32 sp.valB u))
  let p64 :=
    if xj == .zero then p0
    else p0.add ((Conversion.widen (getB32 sp.valW (u * halfFan))).mul (Conversion.widen xj))
  let q0 := Conversion.widen (admitCsluOp ops (getB32 sp.gateB u))
  CostedWith.bind
    (dotWideCosted cross.gateWMem hNext cfg.memUnits (pu * cfg.memUnits) q0)
    fun q64 =>
      let p := admitCsluOp ops (Conversion.narrow p64)
      let q := admitCsluOp ops (Conversion.narrow q64)
      let f := sparseUnit32 .bilinear p q
      CostedWith.op .sparseForward (f, p, q)

@[expose, noinline] def forwardBankCsluCosted (ops : CsluOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) (obs hNext : Array Binary32) :
    CostedWith CsluSite (Array Binary32 × Array Binary32 × Array Binary32) :=
  let cfg := state.cfg
  let bankSz := cfg.baseCfg.bankSize
  let halfB := bankSz / 2
  let init : Array Binary32 × Array Binary32 × Array Binary32 :=
    (Array.mkEmpty bankSz, Array.mkEmpty bankSz, Array.mkEmpty bankSz)
  foldNatCosted bankSz init fun (fs, ps, qs) u =>
    CostedWith.bind
      (CostedWith.ite (decide (u < halfB))
        (fun _ => forwardPool0UnitCosted ops cfg state.sparse obs u)
        (fun _ => forwardPool1UnitCosted ops cfg state.sparse state.cross obs hNext u))
      fun (f, p, q) =>
        CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q)

@[expose, noinline] def evalQValuesCsluCosted (ops : CsluOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) (obs feats hNext : Array Binary32) :
    CostedWith CsluSite (Array Binary32) :=
  let cfg := state.cfg
  let hd := state.head
  let actCount := w.iface.maxActions.word.toNat
  foldNatCosted actCount (Array.mkEmpty actCount) fun out a =>
    let q0 := Conversion.widen (admitCsluOp ops (getB32 hd.wBias a))
    CostedWith.bind (dotWideCosted hd.wLin obs cfg.baseCfg.obsDim (a * cfg.baseCfg.obsDim) q0)
      fun q1 =>
        CostedWith.bind (dotWideCosted hd.wNl feats cfg.baseCfg.bankSize (a * cfg.baseCfg.bankSize) q1)
          fun q2 =>
            CostedWith.bind (dotWideCosted state.memHead.wMem hNext cfg.memUnits (a * cfg.memUnits) q2)
              fun q3 =>
                CostedWith.op .readoutDot (out.push (admitCsluOp ops (Conversion.narrow q3)))

@[expose, noinline] def computeJPrevCosted (ops : CsluOps) (cfg : Config)
    (wMem oldWNl gateWMem prevP prevQ : Array Binary32) (pa : Nat) :
    CostedWith CsluSite (Array Binary32) :=
  let h := cfg.memUnits
  let bankSz := cfg.baseCfg.bankSize
  let halfB := bankSz / 2
  let memBase := pa * h
  let nlBase := pa * bankSz
  CostedWith.bind
    (foldNatCosted h (Array.mkEmpty h) fun acc i =>
      CostedWith.op .read (acc.push (Conversion.widen (getB32 wMem (memBase + i)))))
    fun jInit =>
      CostedWith.bind
        (foldNatCosted halfB jInit fun jArr pu =>
          let u := halfB + pu
          let wOut := getB32 oldWNl (nlBase + u)
          CostedWith.ite (wOut == .zero)
            (fun _ => CostedWith.op .scalarOp jArr)
            (fun _ =>
              let tp := admitCsluOp ops (Portable.tanh (getB32 prevP u))
              let tq := admitCsluOp ops (Portable.tanh (getB32 prevQ u))
              let dtq := admitCsluOp ops (Binary32.one.sub (tq.mul tq))
              let dQdq := Conversion.widen (admitCsluOp ops ((wOut.mul tp).mul dtq))
              foldNatCosted h jArr fun arr i =>
                let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
                let gw := Conversion.widen (getB32 gateWMem (pu * h + i))
                let nxt := cur.add (dQdq.mul gw)
                let arr' := if hI : i < arr.size then arr.set i nxt hI else arr
                CostedWith.op .sparseBackprop arr'))
        fun j64 =>
          foldNatCosted h (Array.mkEmpty h) fun out i =>
            let v := if hI : i < j64.size then j64[i]'hI else PortableTrig.zero64
            CostedWith.op .sparseBackprop (out.push (admitCsluOp ops (Conversion.narrow v)))

@[expose, noinline] def updateReadoutCsluCosted {actCount : Nat} (ops : CsluOps) (cfg : Config)
    (hd : Acorn.R2A2Cap.ReadoutParams) (mh : MemReadout)
    (pr : CsluPrevRecord actCount) (td : Binary32) :
    CostedWith CsluSite (Acorn.R2A2Cap.ReadoutParams × MemReadout) :=
  let rOps := r2a2OpsFor ops cfg
  let bCfg := cfg.baseCfg
  let pa := pr.base.action.val
  let wLo := bCfg.weightBound.negate
  let wHi := bCfg.weightBound
  let (vBiasNew, dBBias) :=
    computeDb rOps bCfg td Binary32.one (getB32 hd.hBias pa) (getB32 hd.vBias pa)
  let bBias0 := updateBeta32 bCfg .bias (getB32 hd.betaBias pa) dBBias
  let aBias0 := stepSize32 bBias0
  let (bBiasNew, effABias) :=
    if bCfg.etaBias.less aBias0 then
      let sc := admitCsluOp ops (bCfg.etaBias.div aBias0)
      (updateBeta32 bCfg .bias bBias0 (admitCsluOp ops (Portable.ln sc)),
        admitCsluOp ops (aBias0.mul sc))
    else (bBias0, aBias0)
  let stepBias := effABias.mul td
  let wBiasNew := ((getB32 hd.wBias pa).add stepBias).saturate wLo wHi
  let hBiasNew := (((getB32 hd.hBias pa).mul
    (clampNonneg32 (Binary32.one.sub effABias))).add stepBias).saturate wLo wHi
  CostedWith.bind
    (updateBlockBetasCosted rOps bCfg .linear bCfg.obsDim (pa * bCfg.obsDim) td
      pr.base.obs hd.betaLin hd.hLin hd.vLin)
    fun linU =>
      CostedWith.bind
        (updateBlockBetasCosted rOps bCfg .nonlinear bCfg.bankSize (pa * bCfg.bankSize) td
          pr.base.feats hd.betaNl hd.hNl hd.vNl)
        fun nlU =>
          CostedWith.bind
            (updateBlockBetasCosted rOps bCfg .linear cfg.memUnits (pa * cfg.memUnits) td
              pr.prevH mh.betaMem mh.hMem mh.vMem)
            fun memU =>
              CostedWith.bind
                (updateWeightSliceCosted rOps wLo wHi td linU.2.2.1 bCfg.obsDim (pa * bCfg.obsDim)
                  pr.base.obs hd.wLin linU.1 hd.hLin)
                fun (wLin', hLin') =>
                  CostedWith.bind
                    (updateWeightSliceCosted rOps wLo wHi td nlU.2.2.1 bCfg.bankSize
                      (pa * bCfg.bankSize) pr.base.feats hd.wNl nlU.1 hd.hNl)
                    fun (wNl', hNl') =>
                      CostedWith.bind
                        (updateWeightSliceCosted rOps wLo wHi td memU.2.2.1 cfg.memUnits
                          (pa * cfg.memUnits) pr.prevH mh.wMem memU.1 mh.hMem)
                        fun (wMem', hMem') =>
                          CostedWith.op .weightUpdate
                            ({ wLin := wLin', betaLin := linU.2.1, hLin := hLin', vLin := linU.2.2.2
                               wNl := wNl', betaNl := nlU.2.1, hNl := hNl', vNl := nlU.2.2.2
                               wBias := setB32 hd.wBias pa wBiasNew
                               betaBias := setB32 hd.betaBias pa bBiasNew
                               hBias := setB32 hd.hBias pa hBiasNew
                               vBias := setB32 hd.vBias pa vBiasNew },
                             { wMem := wMem', betaMem := memU.2.1, hMem := hMem', vMem := memU.2.2.2 })

@[expose, noinline] def bankUnitSteps (ops : CsluOps) (cfg : Config)
    (td wOut pPre qPre spLr vSpOld : Binary32) (isBilinear : Bool) :
    Binary32 × Binary32 × Binary32 :=
  let tp := admitCsluOp ops (Portable.tanh pPre)
  let dTp := admitCsluOp ops (Binary32.one.sub (tp.mul tp))
  let baseG := admitCsluOp ops (td.mul wOut)
  let (gP, gQ) :=
    if isBilinear then
      let tq := admitCsluOp ops (Portable.tanh qPre)
      let dTq := admitCsluOp ops (Binary32.one.sub (tq.mul tq))
      (admitCsluOp ops ((baseG.mul tq).mul dTp), admitCsluOp ops ((baseG.mul tp).mul dTq))
    else
      let sq := admitCsluOp ops (Portable.sigmoid qPre)
      let dSq := admitCsluOp ops (sq.mul (Binary32.one.sub sq))
      (admitCsluOp ops ((baseG.mul sq).mul dTp), admitCsluOp ops ((baseG.mul tp).mul dSq))
  let ap := abs32 gP
  let aq := abs32 gQ
  let gMag := if ap.less aq then aq else ap
  let vSp' := admitNonneg32 (ops.slotScaleUpdate cfg vSpOld gMag)
  let denom := (Conversion.widen vSp').add (Conversion.widen (admitNonneg32 cfg.epsSlot))
  let rp := (Conversion.narrow ((Conversion.widen gP).div denom)).saturate
    Binary32.one.negate Binary32.one
  let rq := (Conversion.narrow ((Conversion.widen gQ).div denom)).saturate
    Binary32.one.negate Binary32.one
  (admitCsluOp ops (spLr.mul rp), admitCsluOp ops (spLr.mul rq), vSp')

@[expose, noinline] def updatePool0BackpropCosted (ops : CsluOps) (cfg : Config)
    (sp : Acorn.R2A2Cap.SparseParams) (prevObs : Array Binary32)
    (u : Nat) (stepP stepQ vSp' : Binary32) : CostedWith CsluSite Acorn.R2A2Cap.SparseParams :=
  let obsDim := max 1 cfg.baseCfg.obsDim
  let halfFan := cfg.baseCfg.fanIn / 2
  let base := u * halfFan
  CostedWith.bind
    (foldNatCosted halfFan (sp.valW, sp.gateW) fun (vw, gw) k =>
      let idxP := (u * 17 + k * 5) % obsDim
      let idxQ := (u * 17 + (halfFan + k) * 5) % obsDim
      let wvNew := ops.clampParam cfg .weight
        ((getB32 vw (base + k)).add (stepP.mul (getB32 prevObs idxP)))
      let wgNew := ops.clampParam cfg .weight
        ((getB32 gw (base + k)).add (stepQ.mul (getB32 prevObs idxQ)))
      CostedWith.op .sparseBackprop (setB32 vw (base + k) wvNew, setB32 gw (base + k) wgNew))
    fun (vw', gw') =>
      let vbNew := ops.clampParam cfg .weight ((getB32 sp.valB u).add stepP)
      let gbNew := ops.clampParam cfg .weight ((getB32 sp.gateB u).add stepQ)
      CostedWith.op .sparseBackprop
        { valW := vw', valB := setB32 sp.valB u vbNew,
          gateW := gw', gateB := setB32 sp.gateB u gbNew,
          vSp := setB32 sp.vSp u vSp' }

@[expose, noinline] def updatePool1BackpropCosted (ops : CsluOps) (cfg : Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cross : CrossExtra) (prevObs prevH : Array Binary32)
    (u : Nat) (stepP stepQ vSp' : Binary32) :
    CostedWith CsluSite (Acorn.R2A2Cap.SparseParams × CrossExtra) :=
  let halfB := cfg.baseCfg.bankSize / 2
  let halfFan := cfg.baseCfg.fanIn / 2
  let pu := u - halfB
  let ch := getNat cross.pool1ValIdx pu
  let vwNew := ops.clampParam cfg .weight
    ((getB32 sp.valW (u * halfFan)).add (stepP.mul (getB32 prevObs ch)))
  let gbNew := ops.clampParam cfg .weight ((getB32 sp.gateB u).add stepQ)
  CostedWith.bind
    (foldNatCosted cfg.memUnits cross.gateWMem fun gwArr i =>
      let idx := pu * cfg.memUnits + i
      let wNew := ops.clampParam cfg .weight
        ((getB32 gwArr idx).add (stepQ.mul (getB32 prevH i)))
      CostedWith.op .sparseBackprop (setB32 gwArr idx wNew))
    fun gwMem' =>
      CostedWith.op .sparseBackprop
        ({ sp with
            valW := setB32 sp.valW (u * halfFan) vwNew
            gateB := setB32 sp.gateB u gbNew
            vSp := setB32 sp.vSp u vSp' },
         { cross with gateWMem := gwMem' })

@[expose, noinline] def updateBankBackpropCosted {actCount : Nat} (ops : CsluOps) (cfg : Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cross : CrossExtra) (oldWNl : Array Binary32)
    (pr : CsluPrevRecord actCount) (td : Binary32) :
    CostedWith CsluSite (Acorn.R2A2Cap.SparseParams × CrossExtra) :=
  let bankSz := cfg.baseCfg.bankSize
  let halfB := bankSz / 2
  let nlBase := pr.base.action.val * bankSz
  let spLr := admitCsluOp ops (cfg.baseCfg.etaSparse.div
    (Binary32.ofUInt64 (max 1 cfg.baseCfg.fanIn).toUInt64))
  foldNatCosted bankSz (sp, cross) fun (curSp, curCr) u =>
    let wOut := getB32 oldWNl (nlBase + u)
    CostedWith.ite (wOut == .zero)
      (fun _ => CostedWith.op .scalarOp (curSp, curCr))
      (fun _ =>
        let isPool1 := decide (halfB ≤ u)
        let isBil := isPool1 || (u % 2 == 0)
        let (stepP, stepQ, vSp') :=
          bankUnitSteps ops cfg td wOut (getB32 pr.base.pPre u) (getB32 pr.base.qPre u)
            spLr (getB32 curSp.vSp u) isBil
        CostedWith.ite isPool1
          (fun _ => updatePool1BackpropCosted ops cfg curSp curCr pr.base.obs pr.prevH u stepP stepQ vSp')
          (fun _ =>
            CostedWith.bind
              (updatePool0BackpropCosted ops cfg curSp pr.base.obs u stepP stepQ vSp')
              fun sp' => CostedWith.op .sparseBackprop (sp', curCr)))

@[expose, noinline] def learnFromPrevCsluCosted (ops : CsluOps) (pOps : ProposerOps)
    {w : Acorn.Wire.WireInterface} (state : CsluState w)
    (pr : CsluPrevRecord w.iface.maxActions.word.toNat) (rewNorm qAct : Binary32) :
    CostedWith CsluSite (CsluState w) :=
  let cfg := state.cfg
  let tdRaw := admitCsluOp ops (rewNorm.add ((cfg.baseCfg.gamma.mul qAct).sub pr.base.qVal))
  let td := tdRaw.project defaultTdClip
  let oldWNl := state.head.wNl
  let pa := pr.base.action.val
  CostedWith.bind
    (computeJPrevCosted ops cfg state.memHead.wMem oldWNl state.cross.gateWMem
      pr.base.pPre pr.base.qPre pa)
    fun jPrev =>
      CostedWith.bind (proposerUpdateLearnCosted ops pOps cfg state.prop pa td pr.base.obs)
        fun prop' =>
          CostedWith.bind (updateReadoutCsluCosted ops cfg state.head state.memHead pr td)
            fun (hd', mh') =>
              CostedWith.bind
                (updateBankBackpropCosted ops cfg state.sparse state.cross oldWNl pr td)
                fun (sp', cr') =>
                  CostedWith.bind (recLearnCosted ops cfg state.mem jPrev td)
                    fun rec' =>
                      CostedWith.op .scalarOp
                        { state with
                          sparse := sp', cross := cr', head := hd', memHead := mh',
                          mem := rec', prop := prop' }

@[expose, noinline] def updateBankUtilitiesCsluCosted (cfg : Config) (actCount : Nat)
    (wNl feats hCur : Array Binary32) (st : Acorn.R2A2Cap.UnitStats) :
    CostedWith CsluSite Acorn.R2A2Cap.UnitStats :=
  let bCfg := cfg.baseCfg
  let halfB := bCfg.bankSize / 2
  CostedWith.bind
    (foldNatCosted cfg.memUnits false fun active i =>
      let hit := i % 2 == 1 && defaultMemActiveFloor.less (abs32 (getB32 hCur i))
      CostedWith.op .read (active || hit))
    fun memActive =>
      CostedWith.bind
        (foldNatCosted bCfg.bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge)
          fun (fm, fv, ru, age) u =>
            let fu := admit32 (getB32 feats u)
            let oldM := getB32 fm u
            let diff := admit32 (fu.sub oldM)
            let newM := admit32 (oldM.add (bCfg.oneMinusUtilDecay.mul diff))
            let diff2 := admit32 (fu.sub newM)
            let newV := admitNonneg32 ((bCfg.utilDecay.mul (admitNonneg32 (getB32 fv u))).add
              (bCfg.oneMinusUtilDecay.mul (diff.mul diff2)))
            let sig := admitNonneg32 (Portable.sqrt newV)
            CostedWith.bind
              (foldNatCosted actCount Binary32.zero fun s a =>
                CostedWith.op .utilUpdate
                  (admitNonneg32 (s.add (abs32 (getB32 wNl (a * bCfg.bankSize + u))))))
              fun ws =>
                let inst := perturbationUtil32 sig ws
                let newRu := admitNonneg32 ((bCfg.utilDecay.mul (admitNonneg32 (getB32 ru u))).add
                  (bCfg.oneMinusUtilDecay.mul inst))
                let inc := if u < halfB || memActive then 1 else 0
                CostedWith.op .utilUpdate
                  (setB32 fm u newM, setB32 fv u newV, setB32 ru u newRu,
                    setNat age u (getNat age u + inc)))
        fun (fm', fv', ru', age') =>
          CostedWith.op .utilUpdate { fMean := fm', fVar := fv', rankUtil := ru', unitAge := age' }

@[expose, noinline] def findBankPoolVictimCosted (ops : CsluOps) (cfg : Config)
    (actCount uStart count : Nat)
    (betaNl : Array Binary32) (st : Acorn.R2A2Cap.UnitStats) :
    CostedWith CsluSite (Option Nat) :=
  let bCfg := cfg.baseCfg
  let rOps := r2a2OpsFor ops cfg
  let actF := Binary32.ofUInt64 (max 1 actCount).toUInt64
  CostedWith.bind
    (foldNatCosted count (Array.mkEmpty count, Array.mkEmpty count) fun (mA, pU) idx =>
      let u := uStart + idx
      CostedWith.bind
        (foldNatCosted actCount Binary32.zero fun s a =>
          CostedWith.op .gtVictim
            (admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * bCfg.bankSize + u))))))
        fun sumA =>
          CostedWith.op .gtVictim (mA.push (admitNonneg32 (sumA.div actF)), pU.push (getB32 st.rankUtil u)))
    fun (meanAlphas, poolUtils) =>
      CostedWith.bind (CostedWith.arrayToList meanAlphas) fun mList =>
        CostedWith.bind (median32Costed rOps mList) fun medA =>
          CostedWith.bind (CostedWith.arrayToList poolUtils) fun uList =>
            CostedWith.bind (median32Costed rOps uList) fun medU =>
              CostedWith.bind
                (foldNatCosted count (none : Option (Nat × Int)) fun best? idx =>
                  let u := uStart + idx
                  let ru := getB32 st.rankUtil u
                  let q : GtQuery32 :=
                    { age := getNat st.unitAge u
                      meanAlpha := getB32 meanAlphas idx
                      medAlpha := medA
                      rankUtil := ru
                      medUtil := medU
                      accrualReady := true }
                  let next :=
                    if gtEligible32 bCfg q then
                      let qRu := gtTieBucket ru defaultBankTieScale64
                      match best? with
                      | none => some (u, qRu)
                      | some (_, bq) => if qRu < bq then some (u, qRu) else best?
                    else best?
                  CostedWith.op .gtVictim next)
                fun best? => CostedWith.op .scalarOp (best?.map Prod.fst)

@[expose, noinline] def resetPool1UnitCosted (ops : CsluOps) (cfg : Config)
    (actCount u : Nat) (urRng : Acorn.Rng.Xoshiro256) (hd : Acorn.R2A2Cap.ReadoutParams)
    (sp : Acorn.R2A2Cap.SparseParams) (cr : CrossExtra) (prop : ProposerState) :
    CostedWith CsluSite (Acorn.R2A2Cap.ReadoutParams × Acorn.R2A2Cap.SparseParams × CrossExtra) :=
  let halfB := cfg.baseCfg.bankSize / 2
  let halfFan := cfg.baseCfg.fanIn / 2
  let pu := u - halfB
  CostedWith.bind
    (foldNatCosted actCount (hd.wNl, PortableTrig.zero64, urRng) fun (arr, s, r) a =>
      let (v, r1) := unifWeight ops defaultWnlScale r
      CostedWith.op .gtReplace
        (setB32 arr (a * cfg.baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1))
    fun (wNl1, sum64, rng1) =>
      let mean64 := sum64.div (Binary64.ofUInt64 (max 1 actCount).toUInt64)
      CostedWith.bind
        (foldNatCosted actCount wNl1 fun arr a =>
          let idx := a * cfg.baseCfg.bankSize + u
          let v := admitCsluOp ops (Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub mean64))
          CostedWith.op .gtReplace (setB32 arr idx v))
        fun wNl2 =>
          let p1Idx :=
            if 0 < prop.scores.topVarCount then
              let vc := min 8 prop.scores.topVarCount
              setNat cr.pool1ValIdx pu (getNat prop.scores.topVarChans (pu % vc))
            else cr.pool1ValIdx
          CostedWith.bind
            (foldNatCosted cfg.memUnits (cr.gateWMem, rng1) fun (gw, r) i =>
              let idx := pu * cfg.memUnits + i
              if i % 2 == 1 then
                let (v, r1) := unifWeight ops defaultGwScale r
                CostedWith.op .gtReplace (setB32 gw idx v, r1)
              else
                CostedWith.op .gtReplace (setB32 gw idx .zero, r))
            fun (gwMem', _) =>
              CostedWith.op .gtReplace
                ({ hd with wNl := wNl2 },
                 { sp with valW := setB32 sp.valW (u * halfFan) Binary32.one },
                 { cr with
                   pool1ValIdx := p1Idx
                   gateWMem := gwMem'
                   crossBound := setBool cr.crossBound pu false })

@[expose, noinline] def runBankGtPoolCosted (ops : CsluOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) (uStart count : Nat) (accrual : Binary32) (isCross : Bool) :
    CostedWith CsluSite (CsluState w × Binary32 × Option Nat) :=
  let cfg := state.cfg
  let bCfg := cfg.baseCfg
  let acc1 :=
    if bCfg.maturity ≤ state.stepCount then
      let inc := admitNonneg32 (bCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64))
      ((admitNonneg32 accrual).add inc).saturate .zero Binary32.one
    else admitNonneg32 accrual
  CostedWith.ite (acc1.less Binary32.one = true)
    (fun _ => CostedWith.op .scalarOp (state, acc1, none))
    (fun _ =>
      CostedWith.bind
        (findBankPoolVictimCosted ops cfg w.iface.maxActions.word.toNat uStart count state.head.betaNl state.stats)
        fun victim? =>
          match victim? with
          | none => CostedWith.op .scalarOp (state, acc1, none)
          | some u =>
            let bcnt := getU32 state.cross.bankResetCnt u + 1
            let urRng := Acorn.Rng.Xoshiro256.seed
              (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^ bcnt.toUInt64)
            let fm := getB32 state.stats.fMean u
            let rOps := r2a2OpsFor ops cfg
            CostedWith.bind
              (replaceGtHeadCosted rOps bCfg w.iface.maxActions.word.toNat u fm state.head)
              fun hd1 =>
                CostedWith.bind
                  (CostedWith.ite isCross
                    (fun _ =>
                      resetPool1UnitCosted ops cfg w.iface.maxActions.word.toNat u urRng hd1
                        state.sparse state.cross state.prop)
                    (fun _ =>
                      CostedWith.bind (replaceGtSparseCosted rOps bCfg u state.sparse urRng)
                        fun (sp1, _) => CostedWith.op .gtReplace (hd1, sp1, state.cross)))
                  fun (hd2, sp2, cr1) =>
                    let sp3 : Acorn.R2A2Cap.SparseParams :=
                      { sp2 with
                        valB := setB32 sp2.valB u .zero
                        gateB := setB32 sp2.gateB u .zero
                        vSp := setB32 sp2.vSp u .zero }
                    let cr2 := { cr1 with bankResetCnt := setU32 cr1.bankResetCnt u bcnt }
                    let st' := resetGtStats u state.stats
                    let acc2 := admitNonneg32 (acc1.sub Binary32.one)
                    CostedWith.op .gtReplace
                      ({ state with sparse := sp3, cross := cr2, head := hd2, stats := st' },
                        acc2, some u))

@[expose, noinline] def crossBindPool1Costed (cfg : Config)
    (sp : Acorn.R2A2Cap.SparseParams) (cr : CrossExtra)
    (rankUtil : Array Binary32) (prop : ProposerState) :
    CostedWith CsluSite (Acorn.R2A2Cap.SparseParams × CrossExtra) :=
  let halfB := cfg.baseCfg.bankSize / 2
  let halfFan := cfg.baseCfg.fanIn / 2
  let vc := min 8 prop.scores.topVarCount
  CostedWith.ite (decide (0 < vc))
    (fun _ =>
      foldNatCosted halfB (sp, cr) fun (curSp, curCr) pu =>
        let u := halfB + pu
        let ru := admitNonneg32 (getB32 rankUtil u)
        let next :=
          if ru.less defaultCrossUtilFloor then
            let curCh := getNat curCr.pool1ValIdx pu
            let targetCh := getNat prop.scores.topVarChans (pu % vc)
            let bound := getBool curCr.crossBound pu
            let weakVar := (admitNonneg32 (getB32 prop.scores.varScore curCh)).less defaultCrossVarFloor
            if !bound || weakVar then
              let cr' :=
                { curCr with
                  pool1ValIdx := setNat curCr.pool1ValIdx pu targetCh
                  crossBound := setBool curCr.crossBound pu true }
              let sp' :=
                if curCh != targetCh then
                  { curSp with
                    valW := setB32 curSp.valW (u * halfFan) Binary32.one
                    valB := setB32 curSp.valB u .zero
                    vSp := setB32 curSp.vSp u .zero }
                else curSp
              (sp', cr')
            else (curSp, curCr)
          else (curSp, curCr)
        CostedWith.op .gtReplace next)
    (fun _ => CostedWith.op .scalarOp (sp, cr))

@[expose, noinline] def recSlotAndCrossGtStepCosted (pOps : ProposerOps)
    {w : Acorn.Wire.WireInterface} (state : CsluState w) :
    CostedWith CsluSite (CsluState w) :=
  let cfg := state.cfg
  CostedWith.bind (updateSlotUtilitiesCosted cfg state.mem state.prop.traces.x2Ema) fun wr1 =>
    let rec1 := { state.mem with wiring := wr1 }
    CostedWith.ite (decide (state.stepCount % 128 = 0))
      (fun _ =>
        CostedWith.bind
          (proposerRefreshScoresCosted pOps cfg w.iface.maxActions.word.toNat
            state.head.wLin state.prop)
          fun prop1 =>
            CostedWith.bind
              (CostedWith.ite (decide (cfg.proposer.minSlotAge ≤ state.stepCount))
                (fun _ => recSlotRewireBatchCosted pOps cfg state.stepCount rec1 prop1)
                (fun _ => CostedWith.op .scalarOp rec1))
              fun rec2 =>
                CostedWith.bind
                  (CostedWith.ite (decide (512 ≤ state.stepCount ∧ state.stepCount % 512 = 0))
                    (fun _ => crossBindPool1Costed cfg state.sparse state.cross state.stats.rankUtil prop1)
                    (fun _ => CostedWith.op .scalarOp (state.sparse, state.cross)))
                  fun (sp1, cr1) =>
                    CostedWith.op .gtReplace
                      { state with sparse := sp1, cross := cr1, mem := rec2, prop := prop1 })
      (fun _ => CostedWith.op .scalarOp { state with mem := rec1 })

@[expose, noinline] def recUnitGtStepCosted (ops : CsluOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) : CostedWith CsluSite (CsluState w) :=
  let cfg := state.cfg
  let actCount := w.iface.maxActions.word.toNat
  CostedWith.bind
    (updateRecUnitStatsCosted cfg actCount state.mem state.memHead.wMem state.head.wNl state.cross.gateWMem)
    fun dyn1 =>
      let rec1 := { state.mem with dyn := dyn1 }
      CostedWith.ite (decide (6000 ≤ state.stepCount ∧ state.stepCount % 2500 = 0))
        (fun _ =>
          CostedWith.bind
            (foldNatCosted 2 (state.head.wBias, state.memHead, rec1) fun (wb, mh, rCur) parity =>
              CostedWith.bind (findDeadRecVictimCosted ops cfg rCur.dyn parity) fun victim? =>
                match victim? with
                | none => CostedWith.op .scalarOp (wb, mh, rCur)
                | some v =>
                  recResetUnitCosted ops cfg actCount v state.baseSeed wb mh rCur state.prop)
            fun (wb', mh', rec2) =>
              CostedWith.op .gtReplace
                { state with head := { state.head with wBias := wb' }, memHead := mh', mem := rec2 })
        (fun _ => CostedWith.op .scalarOp { state with mem := rec1 })

@[expose, noinline] def stepCorePostLearnCosted (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (st2 : CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32) :
    CostedWith CsluSite (Fin w.iface.maxActions.word.toNat × CsluState w) :=
  CostedWith.bind (recAdvanceTracesCosted ops st2.cfg st2.mem obs fwdG fwdV fwdHNext) fun rec3 =>
    CostedWith.bind (pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG) fun gBcast =>
      CostedWith.bind (proposerAdvanceTracesCosted ops st2.cfg st2.prop obs gBcast) fun prop3 =>
        CostedWith.bind
          (updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
            st2.head.wNl feats rec3.dyn.hCur st2.stats)
          fun stats3 =>
            let st3 : CsluState w :=
              { st2 with
                mem := rec3
                prop := prop3
                stats := stats3
                stepCount := st2.stepCount + 1 }
            let halfB := st3.cfg.baseCfg.bankSize / 2
            CostedWith.bind (runBankGtPoolCosted ops st3 0 halfB st3.gtAccrualP0 false)
              fun (st4, acc0', rep0?) =>
                CostedWith.bind
                  (runBankGtPoolCosted ops { st4 with gtAccrualP0 := acc0' }
                    halfB (st3.cfg.baseCfg.bankSize - halfB) st4.gtAccrualP1 true)
                  fun (st5, acc1', rep1?) =>
                    CostedWith.bind
                      (recSlotAndCrossGtStepCosted pOps { st5 with gtAccrualP1 := acc1' })
                      fun st6 =>
                        CostedWith.bind (recUnitGtStepCosted ops st6) fun st7 =>
                          let (f1, p1, q1) := match rep0? with
                            | none => (feats, pPre, qPre)
                            | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
                          let (f2, p2, q2) := match rep1? with
                            | none => (f1, p1, q1)
                            | some u => (setB32 f1 u .zero, setB32 p1 u .zero, setB32 q1 u .zero)
                          let nextPrev : CsluPrevRecord w.iface.maxActions.word.toNat :=
                            { base := { obs := obs, feats := f2, pPre := p2, qPre := q2,
                                        action := action, qVal := qAct },
                              prevH := st7.mem.dyn.hCur }
                          CostedWith.op .stepClose (action, { st7 with prev := some nextPrev })

@[expose, noinline] def stepCoreUpdateCsluCosted (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (admittedReward : Binary32) :
    CostedWith CsluSite (Fin w.iface.maxActions.word.toNat × CsluState w) :=
  let rOps := r2a2OpsFor ops state.cfg
  CostedWith.bind
    (match state.prev with
     | none => CostedWith.pure { state with actRng := rng1 }
     | some pr =>
       CostedWith.bind
         (CostedWith.op .scalarOp (applyRewNorm rOps state.cfg.baseCfg state.sigmaR admittedReward))
         fun rn =>
           learnFromPrevCsluCosted ops pOps { state with actRng := rng1, sigmaR := rn.1 } pr rn.2 qAct)
    fun st2 =>
      stepCorePostLearnCosted ops pOps w st2 obs fwdG fwdV fwdHNext feats pPre qPre action qAct

@[expose, noinline] def stepCoreCsluCosted (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : CsluState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (admittedReward : Binary32) :
    CostedWith CsluSite (Fin w.iface.maxActions.word.toNat × CsluState w) :=
  let rOps := r2a2OpsFor ops state.cfg
  CostedWith.bind (encodeObsCosted rOps state.cfg.baseCfg rawObs) fun obs =>
    CostedWith.bind (recForwardCosted ops state.cfg state.mem obs) fun (fwdG, fwdV, fwdHNext) =>
      CostedWith.bind (forwardBankCsluCosted ops state obs fwdHNext) fun (feats, pPre, qPre) =>
        CostedWith.bind (evalQValuesCsluCosted ops state obs feats fwdHNext) fun qVals =>
          CostedWith.bind (selectActionRawCosted rOps state.cfg.baseCfg qVals available state.actRng)
            fun (rawAct, rng1) =>
              CostedWith.bind
                (CostedWith.ite (available.allowed[rawAct] = true)
                  (fun _ => CostedWith.pure rawAct)
                  (fun _ => firstLegalCosted available))
                fun action =>
                  let qAct := getB32 qVals action.val
                  stepCoreUpdateCsluCosted ops pOps w state obs fwdG fwdV fwdHNext
                    feats pPre qPre action qAct rng1 admittedReward

@[noinline] private def stepCoreCslu (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : CsluState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (admittedReward : Binary32) :
    Fin w.iface.maxActions.word.toNat × CsluState w :=
  (stepCoreCsluCosted ops pOps w state rawObs available admittedReward).val

@[expose] def csluMaxStateBytes (cfg : Config) : Nat :=
  24576 + 3584 * cfg.baseCfg.actCount

@[expose] def csluAgentId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨"acorn-cslu".toUTF8.data.toList, by decide⟩

@[expose] def csluBuildId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨"cslu-v1".toUTF8.data.toList, by decide⟩

@[expose] def csluEnvelope (w : Acorn.Wire.WireInterface) : Acorn.Wire.ResourceEnvelope :=
  let cfg := Config.forWire w
  ⟨(csluMaxStateBytes cfg).toUInt64, cfg.workPerStep.toUInt64⟩

@[noinline] def csluStepCostedWith (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    CostedWith CsluSite (Acorn.Poly.PolyAction w.iface × WireState w) :=
  let cfg := state.cfg
  CostedWith.bind (CostedWith.op .scalarOp (admitCsluOp ops percept.reward)) fun admittedReward =>
    CostedWith.bind
      (stepCoreCsluCosted ops pOps w state percept.obs percept.available admittedReward) fun res =>
        CostedWith.bind
          (CostedWith.ite (percept.available.allowed[res.1] = true)
            (fun _ => CostedWith.pure res.1)
            (fun _ => firstLegalCosted percept.available))
          fun act =>
            CostedWith.op .stepClose (act, { res.2 with cfg := cfg })

@[noinline] def csluStepCosted (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    CostedWith CsluSite (Acorn.Poly.PolyAction w.iface × WireState w) :=
  csluStepCostedWith defaultCsluOps defaultProposerOps w state percept

abbrev stepCosted := csluStepCosted

@[noinline] def csluStepWith (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  let cfg := state.cfg
  let admittedReward := admitCsluOp ops percept.reward
  let res := stepCoreCslu ops pOps w state percept.obs percept.available admittedReward
  let act := if percept.available.allowed[res.1] = true then res.1 else percept.available.firstLegal
  (act, { res.2 with cfg := cfg })

@[noinline] def csluStep (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  csluStepWith defaultCsluOps defaultProposerOps w state percept

@[noinline] def csluWireInitWith (ops : CsluOps) (w : Acorn.Wire.WireInterface)
    (seed : UInt64) : WireState w :=
  CsluState.initialWith ops w (Config.forWire w) seed

@[noinline] def csluWireInit (w : Acorn.Wire.WireInterface) (seed : UInt64) : WireState w :=
  csluWireInitWith defaultCsluOps w seed

@[noinline] def mkCsluFactory (ops : CsluOps) (pOps : ProposerOps) :
    Acorn.Wire.PolyWireFactory WireState where
  agentId := csluAgentId
  buildId := csluBuildId
  envelope := csluEnvelope
  admitInterface _ := true
  init := csluWireInitWith ops
  step := csluStepWith ops pOps

@[noinline] def csluWireFactory : Acorn.Wire.PolyWireFactory WireState :=
  mkCsluFactory defaultCsluOps defaultProposerOps

structure CsluKernel where
  ops : CsluOps
  proposerOps : ProposerOps
  factory : Acorn.Wire.PolyWireFactory WireState

@[noinline] def csluKernel : CsluKernel where
  ops := defaultCsluOps
  proposerOps := defaultProposerOps
  factory := csluWireFactory

theorem csluKernel_fields :
    csluKernel.factory = mkCsluFactory csluKernel.ops csluKernel.proposerOps ∧
    csluKernel.factory = csluWireFactory ∧
    csluKernel.ops = defaultCsluOps ∧
    csluKernel.proposerOps = defaultProposerOps := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem mkCsluFactory_init_cfg (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    ((mkCsluFactory ops pOps).init w seed).cfg = Config.forWire w := by rfl

theorem csluWireFactory_eq_mk :
    csluWireFactory = mkCsluFactory defaultCsluOps defaultProposerOps := by rfl

theorem csluWireFactory_agentId_eq : csluWireFactory.agentId = csluAgentId := by rfl
theorem csluWireFactory_buildId_eq : csluWireFactory.buildId = csluBuildId := by rfl
theorem csluWireFactory_envelope_eq (w : Acorn.Wire.WireInterface) :
    csluWireFactory.envelope w = csluEnvelope w := by rfl
theorem csluWireFactory_admitInterface_eq (w : Acorn.Wire.WireInterface) :
    csluWireFactory.admitInterface w = true := by rfl
theorem csluWireFactory_init_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    csluWireFactory.init w seed = CsluState.initial w (Config.forWire w) seed := by rfl
theorem csluWireFactory_init_cfg (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (csluWireFactory.init w seed).cfg = Config.forWire w := by rfl
theorem csluWireFactory_step_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    csluWireFactory.step w state percept = csluStep w state percept := by rfl

theorem csluStepCostedWith_eq (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    csluStepCostedWith ops pOps w state percept =
      CostedWith.bind (CostedWith.op .scalarOp (admitCsluOp ops percept.reward)) fun admittedReward =>
        CostedWith.bind
          (stepCoreCsluCosted ops pOps w state percept.obs percept.available admittedReward) fun res =>
            CostedWith.bind
              (CostedWith.ite (percept.available.allowed[res.1] = true)
                (fun _ => CostedWith.pure res.1)
                (fun _ => firstLegalCosted percept.available))
              fun act =>
                CostedWith.op .stepClose (act, { res.2 with cfg := state.cfg }) := by rfl

theorem csluStepCosted_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    csluStepCosted w state percept =
      csluStepCostedWith defaultCsluOps defaultProposerOps w state percept := by rfl

theorem csluStepCostedWith_val (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluStepCostedWith ops pOps w state percept).val = csluStepWith ops pOps w state percept := by
  unfold csluStepCostedWith csluStepWith stepCoreCslu
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  rfl

theorem csluStepCosted_val (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluStepCosted w state percept).val = csluStep w state percept :=
  csluStepCostedWith_val defaultCsluOps defaultProposerOps w state percept

theorem stepCosted_val_eq_factory (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (stepCosted w state percept).val = csluWireFactory.step w state percept :=
  csluStepCosted_val w state percept

theorem csluStep_cfg_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluStep w state percept).2.cfg = state.cfg := by rfl

theorem csluStep_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (csluStep w state percept).1 := by
  unfold Acorn.Poly.PolyAction.Legal csluStep csluStepWith
  dsimp only
  split
  · assumption
  · exact percept.available.firstLegal_allowed

theorem csluWireFactory_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (csluWireFactory.step w state percept).1 := by
  rw [csluWireFactory_step_eq]
  exact csluStep_legal w state percept

theorem csluStep_prev_isSome (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluStep w state percept).2.prev.isSome = true := by
  unfold csluStep csluStepWith stepCoreCslu stepCoreCsluCosted stepCoreUpdateCsluCosted
    stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  rfl

theorem csluStep_prev_obs_size (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluStep w state percept).2.prev.map (·.base.obs.size) = some state.cfg.baseCfg.obsDim := by
  unfold csluStep csluStepWith stepCoreCslu stepCoreCsluCosted stepCoreUpdateCsluCosted
    stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact congrArg some (encodeObs_size (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg percept.obs)

private theorem runBankGtPool_stepCount (ops : CsluOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) (uStart count : Nat) (accrual : Binary32) (isCross : Bool) :
    (runBankGtPoolCosted ops state uStart count accrual isCross).val.1.stepCount = state.stepCount := by
  unfold runBankGtPoolCosted
  dsimp only
  generalize (if state.cfg.baseCfg.maturity ≤ state.stepCount then
    ((admitNonneg32 accrual).add
      (admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
      Binary32.zero Binary32.one
    else admitNonneg32 accrual) = acc1
  rw [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]
  · rw [costedBind_val]
    cases (findBankPoolVictimCosted ops state.cfg w.iface.maxActions.word.toNat uStart count
      state.head.betaNl state.stats).val with
    | none => simp only [CostedWith.op_val]
    | some _ => simp only [costedBind_val, CostedWith.op_val]

private theorem recSlotAndCrossGtStep_stepCount (pOps : ProposerOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) :
    (recSlotAndCrossGtStepCosted pOps state).val.stepCount = state.stepCount := by
  unfold recSlotAndCrossGtStepCosted
  simp only [costedBind_val, CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]
  · simp only [CostedWith.op_val]

private theorem recUnitGtStep_stepCount (ops : CsluOps) {w : Acorn.Wire.WireInterface}
    (state : CsluState w) :
    (recUnitGtStepCosted ops state).val.stepCount = state.stepCount := by
  unfold recUnitGtStepCosted
  simp only [costedBind_val, CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]
  · simp only [CostedWith.op_val]

theorem csluStep_stepCount (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluStep w state percept).2.stepCount = state.stepCount + 1 := by
  have hUpd : ∀ obs fwdG fwdV fwdH feats pPre qPre act qAct rng1 rew,
      (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w state
        obs fwdG fwdV fwdH feats pPre qPre act qAct rng1 rew).val.2.stepCount =
        state.stepCount + 1 := by
    intro obs fwdG fwdV fwdH feats pPre qPre act qAct rng1 rew
    unfold stepCoreUpdateCsluCosted stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
    rw [recUnitGtStep_stepCount, recSlotAndCrossGtStep_stepCount,
      runBankGtPool_stepCount, runBankGtPool_stepCount]
    dsimp only
    cases state.prev with
    | none => simp only [CostedWith.pure_val]
    | some pr =>
      unfold learnFromPrevCsluCosted
      simp only [costedBind_val, CostedWith.op_val]
  unfold csluStep csluStepWith stepCoreCslu stepCoreCsluCosted
  simp only [costedBind_val]
  exact hUpd _ _ _ _ _ _ _ _ _ _ _

private theorem stepCoreCslu_congr_reward (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (state : WireState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (r1 r2 : Binary32) (hr : r1 = r2) :
    (let res := stepCoreCslu ops pOps w state rawObs available r1
     let act := if available.allowed[res.1] = true then res.1 else available.firstLegal
     (act, { res.2 with cfg := state.cfg })) =
    (let res := stepCoreCslu ops pOps w state rawObs available r2
     let act := if available.allowed[res.1] = true then res.1 else available.firstLegal
     (act, { res.2 with cfg := state.cfg })) := by
  subst hr
  rfl

theorem csluStep_nonfinite_reward_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hNonFin : isFiniteBits32 percept.reward.bits = false) :
    csluStep w state percept = csluStep w state { percept with reward := .zero } := by
  have hAdmitEq : admitCsluOp defaultCsluOps percept.reward =
      admitCsluOp defaultCsluOps Binary32.zero := by
    have hZ : admitCsluOp defaultCsluOps Binary32.zero = .zero := by
      unfold admitCsluOp defaultCsluOps
      decide
    have hN : admitCsluOp defaultCsluOps percept.reward = .zero := by
      unfold admitCsluOp defaultCsluOps admitWord32
      dsimp only
      rw [hNonFin]
      rfl
    exact hN.trans hZ.symm
  exact stepCoreCslu_congr_reward defaultCsluOps defaultProposerOps w state percept.obs
    percept.available (admitCsluOp defaultCsluOps percept.reward)
    (admitCsluOp defaultCsluOps Binary32.zero) hAdmitEq

end Acorn.Cslu
