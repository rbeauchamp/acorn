module

public import AcornPrimitives.R2A2CapCore

public section

namespace Acorn.R2A2Cap

@[noinline] private def admitBy (ops : R2A2CapOps) (x : Binary32) : Binary32 :=
  ⟨ops.admitWord x.bits⟩

@[expose, noinline] def encodeObsCosted {maxTokens maxScalars : Nat} (ops : R2A2CapOps)
    (cfg : Config) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    CostedWith R2A2CapSite (Array Binary32) :=
  let tokBuckets := max 1 cfg.tokenBuckets
  let scalBuckets := max 1 cfg.scalarBuckets
  CostedWith.bind (replicateArrayCosted tokBuckets PortableTrig.zero64) fun tokInit =>
    CostedWith.bind
      (CostedWith.foldl (fun (acc : Array Binary64) word =>
        let b := (tokenHash word).toNat % tokBuckets
        let next :=
          if h : b < acc.size then
            acc.set b ((acc[b]'h).add (tokenContribution64 word)) h
          else acc
        CostedWith.op .encodeToken next) tokInit obs.tokens)
      fun tokAcc =>
        CostedWith.bind (replicateArrayCosted scalBuckets PortableTrig.zero64) fun sInit1 =>
          CostedWith.bind (replicateArrayCosted scalBuckets PortableTrig.zero64) fun sInit2 =>
            CostedWith.bind
              (foldNatCosted maxScalars (sInit1, sInit2) fun acc i =>
                let next :=
                  if hI : i < maxScalars then
                    let idx : Fin maxScalars := ⟨i, hI⟩
                    if obs.scalarMask.get idx = true then
                      let b := i % scalBuckets
                      let vArr := if h : b < acc.1.size then
                        acc.1.set b ((acc.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
                      else acc.1
                      let mArr := if h : b < acc.2.size then
                        acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h
                      else acc.2
                      (vArr, mArr)
                    else acc
                  else acc
                CostedWith.op .encodeScalar next)
              fun scalPair =>
                foldNatCosted cfg.obsDim (Array.mkEmpty cfg.obsDim) fun out idx =>
                  let raw64 :=
                    if hTok : idx < tokAcc.size then tokAcc[idx]'hTok
                    else if hVal : idx - tokAcc.size < scalPair.1.size then
                      scalPair.1[idx - tokAcc.size]'hVal
                    else
                      let mIdx := idx - (tokAcc.size + scalPair.1.size)
                      if hM : mIdx < scalPair.2.size then scalPair.2[mIdx]'hM else PortableTrig.zero64
                  CostedWith.op .encodeOut (out.push (admitOp ops (narrowTanh64 raw64)))

@[expose, inline] def encodeObs {maxTokens maxScalars : Nat} (ops : R2A2CapOps) (cfg : Config)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) : Array Binary32 :=
  (encodeObsCosted ops cfg obs).val


@[expose, noinline] def forwardBankCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs : Array Binary32) :
    CostedWith R2A2CapSite (Array Binary32 × Array Binary32 × Array Binary32) :=
  let cfg := state.cfg
  let sp := state.sparse
  let halfFan := cfg.fanIn / 2
  let init : Array Binary32 × Array Binary32 × Array Binary32 :=
    (Array.mkEmpty cfg.bankSize, Array.mkEmpty cfg.bankSize, Array.mkEmpty cfg.bankSize)
  foldRowsRecCosted cfg.bankSize 0 cfg.fanInIndices init fun acc u row =>
    let base := u * halfFan
    CostedWith.bind
      (foldFanInHalfRecCosted cfg.obsDim u 0 halfFan 0 row (getB32 sp.valB u) fun s k idx =>
        CostedWith.op .sparseForward
          (admitOp ops (s.add ((getB32 sp.valW (base + k)).mul (getB32 obs idx)))))
      fun (pSum, qRow) =>
        CostedWith.bind
          (foldFanInHalfRecCosted cfg.obsDim u halfFan halfFan 0 qRow (getB32 sp.gateB u) fun s k idx =>
            CostedWith.op .sparseForward
              (admitOp ops (s.add ((getB32 sp.gateW (base + k)).mul (getB32 obs idx)))))
          fun (qSum, _) =>
            let act := sparseUnitOp ops (unitKindOf u) pSum qSum
            CostedWith.op .sparseForward (acc.1.push act, acc.2.1.push pSum, acc.2.2.push qSum)

@[expose, noinline] def evalQValuesCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs feats : Array Binary32) :
    CostedWith R2A2CapSite (Array Binary32) :=
  let cfg := state.cfg
  let hd := state.head
  let actCount := w.iface.maxActions.word.toNat
  foldNatCosted actCount (Array.mkEmpty actCount) fun out a =>
    let linBase := a * cfg.obsDim
    let nlBase := a * cfg.bankSize
    let q0 := getB32 hd.wBias a
    CostedWith.bind
      (foldNatCosted cfg.obsDim q0 fun s i =>
        let wi := getB32 hd.wLin (linBase + i)
        CostedWith.op .readoutDot
          (if wi == .zero then s else admitOp ops (s.add (wi.mul (getB32 obs i)))))
      fun q1 =>
        CostedWith.bind
          (foldNatCosted cfg.bankSize q1 fun s u =>
            let wu := getB32 hd.wNl (nlBase + u)
            CostedWith.op .readoutDot
              (if wu == .zero then s else admitOp ops (s.add (wu.mul (getB32 feats u)))))
          fun q2 =>
            CostedWith.op .readoutDot (out.push q2)

@[expose, inline] def evalQValues {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs feats : Array Binary32) : Array Binary32 :=
  (evalQValuesCosted ops state obs feats).val

@[expose] def pickFromArray {n : Nat} (items : Array (Fin n)) (fallback : Fin n)
    (rng : Acorn.Rng.Xoshiro256) : Fin n × Acorn.Rng.Xoshiro256 :=
  let (word, nextRng) := rng.next
  if h : 0 < items.size then
    let idx := word.toNat % items.size
    (items[idx]'(Nat.mod_lt _ h), nextRng)
  else
    (fallback, nextRng)

@[expose, noinline] def selectActionRawCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (rng : Acorn.Rng.Xoshiro256) :
    CostedWith R2A2CapSite (Fin w.iface.maxActions.word.toNat × Acorn.Rng.Xoshiro256) :=
  let n := w.iface.maxActions.word.toNat
  CostedWith.bind (firstLegalCosted mask) fun firstLegal =>
    CostedWith.bind
      (foldNatCosted n (getB32 qVals firstLegal.val) fun best i =>
        let next :=
          if h : i < n then
            let a : Fin n := ⟨i, h⟩
            if mask.allowed[a] = true then
              let q := getB32 qVals i
              if best.less q then q else best
            else best
          else best
        CostedWith.op .actionSelect next)
      fun qMax =>
        CostedWith.bind
          (foldNatCosted n (#[], #[]) fun (tAcc, lAcc) i =>
            let next :=
              if h : i < n then
                let a : Fin n := ⟨i, h⟩
                if mask.allowed[a] = true then
                  let tAcc' := if selectTieOp ops cfg (getB32 qVals i) qMax then tAcc.push a else tAcc
                  (tAcc', lAcc.push a)
                else (tAcc, lAcc)
              else (tAcc, lAcc)
            CostedWith.op .actionSelect next)
          fun (tied, legals) =>
            let (u, rng1) := rng.nextF64
            let picked :=
              if u.less (Conversion.widen (admitOp ops cfg.epsilon)) then
                pickFromArray legals firstLegal rng1
              else
                pickFromArray tied firstLegal rng1
            CostedWith.op .actionSelect picked

@[expose] def insertSorted32Costed (x : Binary32) :
    List Binary32 → CostedWith R2A2CapSite (List Binary32)
  | [] => CostedWith.op .compare [x]
  | y :: ys =>
    CostedWith.charge .compare <|
      CostedWith.ite (x.less y = true)
        (fun _ => CostedWith.pure (x :: y :: ys))
        (fun _ =>
          CostedWith.bind (insertSorted32Costed x ys) fun rest =>
            CostedWith.pure (y :: rest))

@[expose] def sort32Costed :
    List Binary32 → List Binary32 → CostedWith R2A2CapSite (List Binary32)
  | acc, [] => CostedWith.op .visit acc
  | acc, x :: xs =>
    CostedWith.charge .visit <|
      CostedWith.bind (insertSorted32Costed x acc) fun acc' =>
        sort32Costed acc' xs

@[expose, noinline] def median32Costed (ops : R2A2CapOps) (xs : List Binary32) :
    CostedWith R2A2CapSite Binary32 :=
  CostedWith.bind (sort32Costed [] xs) fun sorted =>
    CostedWith.bind (CostedWith.length sorted) fun len =>
      CostedWith.bind (listGetCosted sorted (len / 2)) fun picked =>
        match picked with
        | some v => CostedWith.op .scalarOp (admitOp ops v)
        | none => CostedWith.op .scalarOp .zero

@[expose, noinline] def findGtVictimCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (accrualReady : Bool) : CostedWith R2A2CapSite (Option Nat) :=
  let cfg := state.cfg
  let actCount := w.iface.maxActions.word.toNat
  let actCountF := Binary32.ofUInt64 (max 1 actCount).toUInt64
  CostedWith.bind
    (foldNatCosted cfg.bankSize (Array.mkEmpty cfg.bankSize) fun acc u =>
      CostedWith.bind
        (foldNatCosted actCount .zero fun s a =>
          CostedWith.op .gtVictim
            (admitOp ops (s.add (stepSizeOp ops (getB32 state.head.betaNl (a * cfg.bankSize + u))))))
        fun sumA =>
          CostedWith.op .gtVictim (acc.push (admitOp ops (sumA.div actCountF))))
    fun meanAlphas =>
      CostedWith.bind (CostedWith.arrayToList meanAlphas) fun meanList =>
        CostedWith.bind (median32Costed ops meanList) fun medAlpha =>
          CostedWith.bind (CostedWith.arrayToList state.stats.rankUtil) fun utilList =>
            CostedWith.bind (median32Costed ops utilList) fun medUtil =>
              CostedWith.bind
                (foldNatCosted cfg.bankSize (none : Option (Nat × Binary32)) fun best? u =>
                  let ru := getB32 state.stats.rankUtil u
                  let q : GtQuery32 :=
                    { age := getNat state.stats.unitAge u
                      meanAlpha := getB32 meanAlphas u
                      medAlpha := medAlpha
                      rankUtil := ru
                      medUtil := medUtil
                      accrualReady := accrualReady }
                  let next :=
                    if gtEligibleOp ops cfg q then
                      match best? with
                      | none => some (u, ru)
                      | some (_, bestRu) => if ru.less bestRu then some (u, ru) else best?
                    else best?
                  CostedWith.op .gtVictim next)
                fun best? =>
                  CostedWith.op .scalarOp (best?.map Prod.fst)

@[expose, noinline] def replaceGtHeadCosted (ops : R2A2CapOps) (cfg : Config) (actCount u : Nat)
    (fm : Binary32) (hd : ReadoutParams) : CostedWith R2A2CapSite ReadoutParams :=
  let bNl0 := updateBetaOp ops cfg .nonlinear (Portable.ln cfg.alphaInitNl) .zero
  CostedWith.bind
    (foldNatCosted actCount hd
      fun cur a =>
        let idx := a * cfg.bankSize + u
        let wbNew := biasTransferOp ops cfg (getB32 cur.wBias a) fm (getB32 cur.wNl idx)
        CostedWith.op .gtReplace
          { cur with
            wBias := setB32 cur.wBias a wbNew
            wNl := setB32 cur.wNl idx .zero
            betaNl := setB32 cur.betaNl idx bNl0
            hNl := setB32 cur.hNl idx .zero })
    fun hd' =>
      CostedWith.op .gtReplace hd'

@[expose, noinline] def replaceGtSparseCosted (ops : R2A2CapOps) (cfg : Config) (u : Nat)
    (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) :
    CostedWith R2A2CapSite (SparseParams × Acorn.Rng.Xoshiro256) :=
  let halfFan := cfg.fanIn / 2
  let base := u * halfFan
  CostedWith.bind
    (foldNatCosted halfFan (sp.valW, sp.gateW, rng) fun (vw, gw, r) k =>
      let (wv, r1) := smallInitWeight ops r
      let (wg, r2) := smallInitWeight ops r1
      CostedWith.op .gtReplace (setB32 vw (base + k) wv, setB32 gw (base + k) wg, r2))
    fun (valW', gateW', rng') =>
      CostedWith.op .gtReplace
        ({ valW := valW', valB := setB32 sp.valB u .zero,
           gateW := gateW', gateB := setB32 sp.gateB u .zero }, rng')

@[expose, noinline] def resetGtStats (u : Nat) (st : UnitStats) : UnitStats :=
  { fMean := setB32 st.fMean u .zero
    fVar := setB32 st.fVar u .zero
    rankUtil := setB32 st.rankUtil u .zero
    unitAge := setNat st.unitAge u 0 }

@[expose, noinline] def applyGtReplacementCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) : CostedWith R2A2CapSite (AgentState w × Option Nat) :=
  let cfg := state.cfg
  let gtAccrual1 :=
    if cfg.maturity ≤ state.stepCount then
      let stepAccrual := admitOp ops (cfg.replaceRate.mul (Binary32.ofUInt64 cfg.bankSize.toUInt64))
      ((admitOp ops state.gtAccrual).add stepAccrual).saturate .zero Binary32.one
    else
      admitOp ops state.gtAccrual
  CostedWith.ite (gtAccrual1.less Binary32.one = true)
    (fun _ => CostedWith.op .scalarOp ({ state with gtAccrual := gtAccrual1 }, none))
    (fun _ =>
      CostedWith.bind (findGtVictimCosted ops state true) fun victim? =>
        match victim? with
        | none => CostedWith.op .scalarOp ({ state with gtAccrual := gtAccrual1 }, none)
        | some u =>
          let fm := getB32 state.stats.fMean u
          CostedWith.bind (replaceGtHeadCosted ops cfg w.iface.maxActions.word.toNat u fm state.head)
            fun hd' =>
              CostedWith.bind (replaceGtSparseCosted ops cfg u state.sparse state.rng)
                fun (sp', rng') =>
                  let st' := resetGtStats u state.stats
                  let gtAccrual2 := clampNonnegOp ops (gtAccrual1.sub Binary32.one)
                  CostedWith.op .gtReplace
                    ({ state with
                      rng := rng'
                      gtAccrual := gtAccrual2
                      sparse := sp'
                      head := hd'
                      stats := st' }, some u))

@[expose, inline] def applyGtReplacement {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) : AgentState w × Option Nat :=
  (applyGtReplacementCosted ops state).val

@[expose, noinline] def updateUtilitiesCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) : CostedWith R2A2CapSite (AgentState w) :=
  let cfg := state.cfg
  let actCount := w.iface.maxActions.word.toNat
  let st := state.stats
  CostedWith.bind
    (foldNatCosted cfg.bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge)
      fun (fmArr, fvArr, ruArr, ageArr) u =>
        let fu := admitOp ops (getB32 feats u)
        let oldM := getB32 fmArr u
        let diff := admitOp ops (fu.sub oldM)
        let newM := admitOp ops (oldM.add (cfg.oneMinusUtilDecay.mul diff))
        let diff2 := admitOp ops (fu.sub newM)
        let oldV := getB32 fvArr u
        let newV := clampNonnegOp ops
          ((cfg.utilDecay.mul oldV).add (cfg.oneMinusUtilDecay.mul (diff.mul diff2)))
        let sigma := admitOp ops (Portable.sqrt newV)
        CostedWith.bind
          (foldNatCosted actCount .zero fun s a =>
            CostedWith.op .utilUpdate
              (admitOp ops (s.add (abs32 (getB32 state.head.wNl (a * cfg.bankSize + u))))))
          fun ws =>
            let instUtil := perturbationUtilOp ops sigma ws
            let newRu := admitOp ops ((cfg.utilDecay.mul (getB32 ruArr u)).add
              (cfg.oneMinusUtilDecay.mul instUtil))
            CostedWith.op .utilUpdate
              (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
                setNat ageArr u (getNat ageArr u + 1)))
    fun (fMean', fVar', rankUtil', unitAge') =>
      CostedWith.op .utilUpdate
        { state with
          stats := { fMean := fMean', fVar := fVar', rankUtil := rankUtil', unitAge := unitAge' } }

@[expose, inline] def updateUtilities {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) : AgentState w :=
  (updateUtilitiesCosted ops state feats).val

structure HeadBetaUpdates where
  bBiasNew : Binary32
  effABias : Binary32
  betaLinPre : Array Binary32
  betaLinPost : Array Binary32
  scaleLin : Binary32
  betaNlPre : Array Binary32
  betaNlPost : Array Binary32
  scaleNl : Binary32

@[expose, noinline] def updateBlockBetasCosted (ops : R2A2CapOps) (cfg : Config) (block : Block)
    (count base : Nat) (td : Binary32) (xs betas hs : Array Binary32) :
    CostedWith R2A2CapSite (Array Binary32 × Array Binary32 × Binary32) :=
  CostedWith.bind
    (foldNatCosted count (betas, .zero) fun (bArr, acc) i =>
      let idx := base + i
      let xi := getB32 xs i
      let dB := admitOp ops (((cfg.metaStep.mul td).mul xi).mul (getB32 hs idx))
      let bNew := updateBetaOp ops cfg block (getB32 bArr idx) dB
      let term := admitOp ops ((stepSizeOp ops bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta (setB32 bArr idx bNew, admitOp ops (acc.add term)))
    fun (betas1, eff) =>
      let eta := cfg.etaOf block
      CostedWith.ite (eta.less eff = true)
        (fun _ =>
          let scale := admitOp ops (eta.div eff)
          let dDecay := admitOp ops (Portable.ln scale)
          CostedWith.bind
            (foldNatCosted count betas1 fun bArr i =>
              let idx := base + i
              CostedWith.op .metaBeta
                (setB32 bArr idx (updateBetaOp ops cfg block (getB32 bArr idx) dDecay)))
            fun betas2 =>
              CostedWith.op .scalarOp (betas1, betas2, scale))
        (fun _ => CostedWith.op .scalarOp (betas1, betas1, Binary32.one))

@[expose, noinline] def updateHeadBetasCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    CostedWith R2A2CapSite HeadBetaUpdates :=
  let cfg := state.cfg
  let hd := state.head
  let pa := pr.action.val
  let bBias0 := updateBetaOp ops cfg .bias (getB32 hd.betaBias pa)
    (admitOp ops ((cfg.metaStep.mul td).mul (getB32 hd.hBias pa)))
  let aBias0 := stepSizeOp ops bBias0
  let (bBiasNew, effABias) :=
    if cfg.etaBias.less aBias0 then
      let scaleBias := admitOp ops (cfg.etaBias.div aBias0)
      (updateBetaOp ops cfg .bias bBias0 (admitOp ops (Portable.ln scaleBias)),
        admitOp ops (aBias0.mul scaleBias))
    else
      (bBias0, aBias0)
  CostedWith.bind
    (updateBlockBetasCosted ops cfg .linear cfg.obsDim (pa * cfg.obsDim) td pr.obs hd.betaLin hd.hLin)
    fun (betaLinPre, betaLinPost, scaleLin) =>
      CostedWith.bind
        (updateBlockBetasCosted ops cfg .nonlinear cfg.bankSize (pa * cfg.bankSize) td pr.feats
          hd.betaNl hd.hNl)
        fun (betaNlPre, betaNlPost, scaleNl) =>
          CostedWith.op .metaBeta
            { bBiasNew := bBiasNew
              effABias := effABias
              betaLinPre := betaLinPre
              betaLinPost := betaLinPost
              scaleLin := scaleLin
              betaNlPre := betaNlPre
              betaNlPost := betaNlPost
              scaleNl := scaleNl }

@[expose, noinline] def updateWeightSliceCosted (ops : R2A2CapOps) (wLo wHi td scale : Binary32)
    (count base : Nat) (xs ws betas hs : Array Binary32) :
    CostedWith R2A2CapSite (Array Binary32 × Array Binary32) :=
  foldNatCosted count (ws, hs) fun (wArr, hArr) i =>
    let idx := base + i
    let xi := getB32 xs i
    let ai := admitOp ops ((stepSizeOp ops (getB32 betas idx)).mul scale)
    let wNew := ((getB32 wArr idx).add ((ai.mul td).mul xi)).saturate wLo wHi
    let decay := clampNonnegOp ops (Binary32.one.sub (ai.mul (xi.mul xi)))
    let hNew := (((getB32 hArr idx).mul decay).add ((ai.mul td).mul xi)).saturate wLo wHi
    CostedWith.op .weightUpdate (setB32 wArr idx wNew, setB32 hArr idx hNew)

@[expose, noinline] def updateReadoutWeightsCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat)
    (td : Binary32) (upd : HeadBetaUpdates) : CostedWith R2A2CapSite ReadoutParams :=
  let cfg := state.cfg
  let hd := state.head
  let pa := pr.action.val
  let wLo := cfg.weightBound.negate
  let wHi := cfg.weightBound
  let wBiasNew := ((getB32 hd.wBias pa).add (upd.effABias.mul td)).saturate wLo wHi
  let hBiasNew :=
    (((getB32 hd.hBias pa).mul (clampNonnegOp ops (Binary32.one.sub upd.effABias))).add
      (upd.effABias.mul td)).saturate wLo wHi
  CostedWith.bind
    (updateWeightSliceCosted ops wLo wHi td upd.scaleLin cfg.obsDim (pa * cfg.obsDim)
      pr.obs hd.wLin upd.betaLinPre hd.hLin)
    fun (wLin', hLin') =>
      CostedWith.bind
        (updateWeightSliceCosted ops wLo wHi td upd.scaleNl cfg.bankSize (pa * cfg.bankSize)
          pr.feats hd.wNl upd.betaNlPre hd.hNl)
        fun (wNl', hNl') =>
          CostedWith.op .weightUpdate
            { wLin := wLin'
              betaLin := upd.betaLinPost
              hLin := hLin'
              wNl := wNl'
              betaNl := upd.betaNlPost
              hNl := hNl'
              wBias := setB32 hd.wBias pa wBiasNew
              betaBias := setB32 hd.betaBias pa upd.bBiasNew
              hBias := setB32 hd.hBias pa hBiasNew }

@[expose, noinline] def sparseUnitSteps (ops : R2A2CapOps) (td wOut pPre qPre spLr : Binary32)
    (u : Nat) : Binary32 × Binary32 :=
  let tp := admitOp ops (Portable.tanh pPre)
  let dTp := admitOp ops (Binary32.one.sub (tp.mul tp))
  let (gP, gQ) := match unitKindOf u with
    | .bilinear =>
      let tq := admitOp ops (Portable.tanh qPre)
      let dTq := admitOp ops (Binary32.one.sub (tq.mul tq))
      (admitOp ops (((td.mul wOut).mul tq).mul dTp),
        admitOp ops (((td.mul wOut).mul tp).mul dTq))
    | .tanhGlu =>
      let sq := admitOp ops (Portable.sigmoid qPre)
      let dSq := admitOp ops (sq.mul (Binary32.one.sub sq))
      (admitOp ops (((td.mul wOut).mul sq).mul dTp),
        admitOp ops (((td.mul wOut).mul tp).mul dSq))
  (admitOp ops (spLr.mul gP), admitOp ops (spLr.mul gQ))

@[expose, noinline] def updateSparseBankWeightsCosted {w : Acorn.Wire.WireInterface}
    (ops : R2A2CapOps) (cfg : Config) (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    CostedWith R2A2CapSite SparseParams :=
  let wLo := cfg.weightBound.negate
  let wHi := cfg.weightBound
  let nlBase := pr.action.val * cfg.bankSize
  let halfFan := cfg.fanIn / 2
  let spDiv := Binary32.ofUInt64 (max 1 cfg.fanIn).toUInt64
  let spLr := admitOp ops (cfg.etaSparse.div spDiv)
  CostedWith.bind
    (foldRowsRecCosted cfg.bankSize 0 cfg.fanInIndices sp
      fun cur u row =>
        let wOut := getB32 oldWNl (nlBase + u)
        let (stepP, stepQ) := sparseUnitSteps ops td wOut (getB32 pr.pPre u) (getB32 pr.qPre u) spLr u
        let base := u * halfFan
        CostedWith.bind
          (foldFanInHalfRecCosted cfg.obsDim u 0 halfFan 0 row cur.valW fun vAcc k idxP =>
            let vNew :=
              ((getB32 vAcc (base + k)).add (stepP.mul (getB32 pr.obs idxP))).saturate wLo wHi
            CostedWith.op .sparseBackprop (setB32 vAcc (base + k) vNew))
          fun (vw1, qRow) =>
            CostedWith.bind
              (foldFanInHalfRecCosted cfg.obsDim u halfFan halfFan 0 qRow cur.gateW fun gAcc k idxQ =>
                let gNew :=
                  ((getB32 gAcc (base + k)).add (stepQ.mul (getB32 pr.obs idxQ))).saturate wLo wHi
                CostedWith.op .sparseBackprop (setB32 gAcc (base + k) gNew))
              fun (gw1, _) =>
                let vbNew := ((getB32 cur.valB u).add stepP).saturate wLo wHi
                let gbNew := ((getB32 cur.gateB u).add stepQ).saturate wLo wHi
                CostedWith.op .sparseBackprop
                  { valW := vw1, valB := setB32 cur.valB u vbNew,
                    gateW := gw1, gateB := setB32 cur.gateB u gbNew })
    fun sp' =>
      CostedWith.op .sparseBackprop sp'

@[expose, noinline] def learnFromPrevCosted {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat)
    (rewardAdmitted qAction : Binary32) : CostedWith R2A2CapSite (AgentState w) :=
  let cfg := state.cfg
  let tdRaw := rewardAdmitted.add ((cfg.gamma.mul qAction).sub pr.qVal)
  let td := tdRaw.project ⟨0x43800000⟩
  let oldWNl := state.head.wNl
  CostedWith.bind (updateHeadBetasCosted ops state pr td) fun upd =>
    CostedWith.bind (updateReadoutWeightsCosted ops state pr td upd) fun hd' =>
      CostedWith.bind (updateSparseBankWeightsCosted ops cfg state.sparse oldWNl pr td) fun sp' =>
        CostedWith.op .scalarOp { state with sparse := sp', head := hd' }

@[expose, inline] def learnFromPrev {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat)
    (rewardAdmitted qAction : Binary32) : AgentState w :=
  (learnFromPrevCosted ops state pr rewardAdmitted qAction).val

@[expose, noinline] def stepCoreUpdateCosted (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (obs feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (admittedReward : Binary32) :
    CostedWith R2A2CapSite (Fin w.iface.maxActions.word.toNat × AgentState w) :=
  let state1 := { state with rng := rng1 }
  CostedWith.bind
    (match state1.prev with
     | none => CostedWith.pure state1
     | some pr => learnFromPrevCosted ops state1 pr admittedReward qAct)
    fun state2 =>
      CostedWith.bind (updateUtilitiesCosted ops state2 feats) fun state3 =>
        CostedWith.bind (applyGtReplacementCosted ops { state3 with stepCount := state3.stepCount + 1 })
          fun (state4, replaced?) =>
            let (featsPrev, pPrev, qPrev) := match replaced? with
              | none => (feats, pPre, qPre)
              | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
            let nextPrev : PrevRecord w.iface.maxActions.word.toNat :=
              { obs := obs, feats := featsPrev, pPre := pPrev, qPre := qPrev, action := action,
                qVal := qAct }
            CostedWith.op .stepClose (action, { state4 with prev := some nextPrev })

@[expose, inline] def stepCoreUpdate (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (obs feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (admittedReward : Binary32) :
    Fin w.iface.maxActions.word.toNat × AgentState w :=
  (stepCoreUpdateCosted ops w state obs feats pPre qPre action qAct rng1 admittedReward).val

@[expose, noinline] def stepCoreCosted (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (admittedReward : Binary32) :
    CostedWith R2A2CapSite (Fin w.iface.maxActions.word.toNat × AgentState w) :=
  CostedWith.bind (encodeObsCosted ops state.cfg rawObs) fun obs =>
    CostedWith.bind (forwardBankCosted ops state obs) fun (feats, pPre, qPre) =>
      CostedWith.bind (evalQValuesCosted ops state obs feats) fun qVals =>
        CostedWith.bind (selectActionRawCosted ops state.cfg qVals available state.rng)
          fun (rawAct, rng1) =>
            CostedWith.bind
              (CostedWith.ite (available.allowed[rawAct] = true)
                (fun _ => CostedWith.pure rawAct)
                (fun _ => firstLegalCosted available))
              fun action =>
                let qAct := getB32 qVals action.val
                stepCoreUpdateCosted ops w state obs feats pPre qPre action qAct rng1 admittedReward


@[noinline] private def stepCore (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (admittedReward : Binary32) :
    Fin w.iface.maxActions.word.toNat × AgentState w :=
  (stepCoreCosted ops w state rawObs available admittedReward).val


@[expose] def r2a2CapMaxStateBytes (cfg : Config) : Nat :=
  256 + 4 * (cfg.bankSize * cfg.fanIn + 2 * cfg.bankSize +
    cfg.actCount * (3 * cfg.obsDim + 3 * cfg.bankSize + 3) + cfg.obsDim + 8 * cfg.bankSize)

@[expose] def r2a2CapAgentId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[97, 99, 111, 114, 110, 45, 114, 50, 97, 50, 99, 97, 112], by decide⟩

@[expose] def r2a2CapBuildId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[114, 50, 97, 50, 99, 97, 112, 45, 118, 49], by decide⟩

@[expose] def r2a2CapEnvelope (w : Acorn.Wire.WireInterface) : Acorn.Wire.ResourceEnvelope :=
  let cfg := Config.forWire w
  ⟨(r2a2CapMaxStateBytes cfg).toUInt64, cfg.workPerStep.toUInt64⟩

@[noinline] def r2a2CapStepCostedWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    CostedWith R2A2CapSite (Acorn.Poly.PolyAction w.iface × WireState w) :=
  CostedWith.bind (CostedWith.op .scalarOp (admitOp ops percept.reward)) fun admittedReward =>
    CostedWith.bind (stepCoreCosted ops w state percept.obs percept.available admittedReward) fun res =>
      CostedWith.bind
        (CostedWith.ite (percept.available.allowed[res.1] = true)
          (fun _ => CostedWith.pure res.1)
          (fun _ => firstLegalCosted percept.available))
        fun act =>
          CostedWith.op .stepClose (act, { res.2 with cfg := state.cfg })

@[noinline] def r2a2CapStepCosted (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    CostedWith R2A2CapSite (Acorn.Poly.PolyAction w.iface × WireState w) :=
  r2a2CapStepCostedWith defaultR2A2CapOps w state percept

abbrev stepCosted := r2a2CapStepCosted


@[noinline] def r2a2CapStepWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  let admittedReward := admitBy ops percept.reward
  let res := stepCore ops w state percept.obs percept.available admittedReward
  let act := if percept.available.allowed[res.1] = true then res.1 else percept.available.firstLegal
  (act, { res.2 with cfg := state.cfg })

@[noinline] def r2a2CapStep (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  r2a2CapStepWith defaultR2A2CapOps w state percept

@[noinline] def r2a2CapWireInitWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (seed : UInt64) : WireState w :=
  AgentState.initialWith ops w (Config.forWire w) seed

@[noinline] def r2a2CapWireInit (w : Acorn.Wire.WireInterface)
    (seed : UInt64) : WireState w :=
  r2a2CapWireInitWith defaultR2A2CapOps w seed

@[noinline] def mkR2A2CapFactory (ops : R2A2CapOps) : Acorn.Wire.PolyWireFactory WireState where
  agentId := r2a2CapAgentId
  buildId := r2a2CapBuildId
  envelope := r2a2CapEnvelope
  admitInterface _ := true
  init := r2a2CapWireInitWith ops
  step := r2a2CapStepWith ops

@[noinline] def r2a2CapWireFactory : Acorn.Wire.PolyWireFactory WireState :=
  mkR2A2CapFactory defaultR2A2CapOps

@[noinline] def r2a2CapKernel : R2A2CapKernel where
  ops := defaultR2A2CapOps
  factory := r2a2CapWireFactory


theorem r2a2CapStepCostedWith_eq (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    r2a2CapStepCostedWith ops w state percept =
      CostedWith.bind (CostedWith.op .scalarOp (admitOp ops percept.reward)) fun admittedReward =>
        CostedWith.bind (stepCoreCosted ops w state percept.obs percept.available admittedReward) fun res =>
          CostedWith.bind
            (CostedWith.ite (percept.available.allowed[res.1] = true)
              (fun _ => CostedWith.pure res.1)
              (fun _ => firstLegalCosted percept.available))
            fun act =>
              CostedWith.op .stepClose (act, { res.2 with cfg := state.cfg }) := by rfl

theorem r2a2CapStepCosted_eq_with (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    r2a2CapStepCosted w state percept = r2a2CapStepCostedWith defaultR2A2CapOps w state percept := by
  rfl

theorem r2a2CapStepWith_eq_costed_val (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    r2a2CapStepWith ops w state percept =
      let res := (stepCoreCosted ops w state percept.obs percept.available (admitOp ops percept.reward)).val
      let act := if percept.available.allowed[res.1] = true then res.1 else percept.available.firstLegal
      (act, { res.2 with cfg := state.cfg }) := by rfl

theorem r2a2CapStep_eq_with (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    r2a2CapStep w state percept = r2a2CapStepWith defaultR2A2CapOps w state percept := by rfl

theorem encodeObs_size {maxTokens maxScalars : Nat} (ops : R2A2CapOps) (cfg : Config)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeObs ops cfg obs).size = cfg.obsDim := by
  unfold encodeObs encodeObsCosted
  simp only [costedBind_val]
  rw [foldNatCosted_val]
  unfold foldNat
  rw [foldNatRec_size_push _ _ _ _ (fun _ _ => by simp only [CostedWith.op_val, Array.size_push])]
  simp


private theorem evalQValues_zero_weights {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs feats : Array Binary32)
    (hBias : ∀ a, getB32 state.head.wBias a = .zero)
    (hLin : ∀ i, getB32 state.head.wLin i = .zero)
    (hNl : ∀ i, getB32 state.head.wNl i = .zero) :
    ∀ idx, getB32 (evalQValues ops state obs feats) idx = .zero := by
  have hStep : ∀ a : Nat,
      (let linBase := a * state.cfg.obsDim
       let nlBase := a * state.cfg.bankSize
       let q0 := getB32 state.head.wBias a
       let q1 := foldNat state.cfg.obsDim q0 fun s i =>
         let wi := getB32 state.head.wLin (linBase + i)
         if wi == .zero then s else admitOp ops (s.add (wi.mul (getB32 obs i)))
       foldNat state.cfg.bankSize q1 fun s u =>
         let wu := getB32 state.head.wNl (nlBase + u)
         if wu == .zero then s else admitOp ops (s.add (wu.mul (getB32 feats u)))) = .zero := by
    intro a
    dsimp only
    rw [hBias a]
    have hq1 : foldNat state.cfg.obsDim Binary32.zero (fun s i =>
        let wi := getB32 state.head.wLin (a * state.cfg.obsDim + i)
        if wi == Binary32.zero then s else admitOp ops (s.add (wi.mul (getB32 obs i)))) =
        Binary32.zero := by
      unfold foldNat
      exact foldNatRec_const state.cfg.obsDim 0 Binary32.zero _
        (fun k => by rw [hLin]; simp)
    rw [hq1]
    unfold foldNat
    exact foldNatRec_const state.cfg.bankSize 0 Binary32.zero _
      (fun k => by rw [hNl]; simp)
  intro idx
  unfold evalQValues evalQValuesCosted
  rw [foldNatCosted_val]
  unfold foldNat
  let actCount := w.iface.maxActions.word.toNat
  let body : Array Binary32 → Nat → Array Binary32 := fun out a =>
    let linBase := a * state.cfg.obsDim
    let nlBase := a * state.cfg.bankSize
    let q0 := getB32 state.head.wBias a
    let q1 := foldNat state.cfg.obsDim q0 fun s i =>
      let wi := getB32 state.head.wLin (linBase + i)
      if wi == .zero then s else admitOp ops (s.add (wi.mul (getB32 obs i)))
    let q2 := foldNat state.cfg.bankSize q1 fun s u =>
      let wu := getB32 state.head.wNl (nlBase + u)
      if wu == .zero then s else admitOp ops (s.add (wu.mul (getB32 feats u)))
    out.push q2
  have hBodyEq : ∀ out a, body out a = out.push .zero := by
    intro out a
    dsimp only [body]
    rw [hStep a]
  have hValBody :
      (fun out a =>
        (CostedWith.bind
          (foldNatCosted state.cfg.obsDim (getB32 state.head.wBias a) fun s i =>
            let wi := getB32 state.head.wLin (a * state.cfg.obsDim + i)
            CostedWith.op .readoutDot
              (if wi == .zero then s else admitOp ops (s.add (wi.mul (getB32 obs i)))))
          fun q1 =>
            CostedWith.bind
              (foldNatCosted state.cfg.bankSize q1 fun s u =>
                let wu := getB32 state.head.wNl (a * state.cfg.bankSize + u)
                CostedWith.op .readoutDot
                  (if wu == .zero then s else admitOp ops (s.add (wu.mul (getB32 feats u)))))
              fun q2 => CostedWith.op .readoutDot (out.push q2)).val) = body := by
    funext out a
    simp only [costedBind_val, CostedWith.op_val, body, foldNatCosted_val]
  rw [hValBody]
  have hSz : (foldNatRec actCount 0 (Array.mkEmpty actCount) body).size = actCount := by
    have h := foldNatRec_size_push actCount 0 (Array.mkEmpty actCount) body
      (fun a k => by rw [hBodyEq, Array.size_push])
    simpa using h
  change getB32 (foldNatRec actCount 0 (Array.mkEmpty actCount) body) idx = .zero
  unfold getB32
  split
  · rename_i hlt
    have hEmpty : (@Array.mkEmpty Binary32 actCount).size = 0 := rfl
    have hlt' : idx < (@Array.mkEmpty Binary32 actCount).size + actCount := by
      rw [hEmpty, Nat.zero_add, ← hSz]
      exact hlt
    have hOpt := foldNatRec_push_const actCount 0 (Array.mkEmpty actCount) .zero body hBodyEq idx hlt'
      (fun j hj => by simp at hj)
    have hGet : (foldNatRec actCount 0 (Array.mkEmpty actCount) body)[idx]? =
        some ((foldNatRec actCount 0 (Array.mkEmpty actCount) body)[idx]'hlt) :=
      Array.getElem?_eq_getElem hlt
    rw [hGet] at hOpt
    exact Option.some.inj hOpt
  · rfl

private theorem updateUtilities_head {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).head = state.head := by
  unfold updateUtilities updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem updateUtilities_cfg {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).cfg = state.cfg := by
  unfold updateUtilities updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem updateUtilities_stepCount {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).stepCount = state.stepCount := by
  unfold updateUtilities updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem updateUtilities_gtAccrual {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).gtAccrual = state.gtAccrual := by
  unfold updateUtilities updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]

theorem learnFromPrev_cfg {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev ops state pr rew qAct).cfg = state.cfg := by
  unfold learnFromPrev learnFromPrevCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem learnFromPrev_stepCount {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev ops state pr rew qAct).stepCount = state.stepCount := by
  unfold learnFromPrev learnFromPrevCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem learnFromPrev_gtAccrual {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev ops state pr rew qAct).gtAccrual = state.gtAccrual := by
  unfold learnFromPrev learnFromPrevCosted
  simp only [costedBind_val, CostedWith.op_val]

@[expose] def biasStepFormula (betaMin betaMaxBias etaBias metaStep gamma weightBound
    bInit hInit wInit rew qAct qPrev : Binary32) : Binary32 :=
  let tdRaw := rew.add ((gamma.mul qAct).sub qPrev)
  let td := tdRaw.project ⟨0x43800000⟩
  let bBias0 := ((admit32 bInit).add (admit32 (admit32 ((metaStep.mul td).mul hInit)))).saturate
    betaMin betaMaxBias
  let aBias0 := stepSize32 bBias0
  let effABias :=
    if etaBias.less aBias0 then
      admit32 (aBias0.mul (admit32 (etaBias.div aBias0)))
    else aBias0
  (wInit.add (effABias.mul td)).saturate weightBound.negate weightBound

private theorem learnFromPrev_head_wBias {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias =
      setB32 state.head.wBias pr.action.val
        (biasStepFormula state.cfg.betaMin (state.cfg.betaMaxOf .bias) state.cfg.etaBias
          state.cfg.metaStep state.cfg.gamma state.cfg.weightBound
          (getB32 state.head.betaBias pr.action.val)
          (getB32 state.head.hBias pr.action.val)
          (getB32 state.head.wBias pr.action.val) rew qAct pr.qVal) := by
  unfold learnFromPrev learnFromPrevCosted updateReadoutWeightsCosted updateHeadBetasCosted
    biasStepFormula
  simp only [costedBind_val, CostedWith.op_val, admitBy_default, stepSizeBy_default,
    updateBetaBy_default, updateBeta32]
  split <;> simp

private theorem applyGtReplacement_stepCount {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) :
    (applyGtReplacement ops state).1.stepCount = state.stepCount := by
  unfold applyGtReplacement applyGtReplacementCosted
  simp only [CostedWith.ite_val, costedBind_val, CostedWith.op_val]
  generalize (if state.cfg.maturity ≤ state.stepCount then
      ((admitOp ops state.gtAccrual).add
        (admitOp ops (state.cfg.replaceRate.mul (Binary32.ofUInt64 state.cfg.bankSize.toUInt64)))).saturate
        .zero Binary32.one
    else admitOp ops state.gtAccrual) = gtA
  cases h1 : gtA.less Binary32.one with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (findGtVictimCosted ops state true).val with
    | none => simp only [CostedWith.op_val]
    | some u => simp only [costedBind_val, CostedWith.op_val]

private theorem applyGtReplacement_early {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (hLt : state.stepCount < state.cfg.maturity) (hAcc : state.gtAccrual = .zero) :
    applyGtReplacement defaultR2A2CapOps state = ({ state with gtAccrual := .zero }, none) := by
  unfold applyGtReplacement applyGtReplacementCosted admitOp defaultR2A2CapOps
  have hNotLe : ¬ state.cfg.maturity ≤ state.stepCount := Nat.not_le_of_lt hLt
  have hAdmitZero : (⟨admitWord32 Binary32.zero.bits⟩ : Binary32) = .zero := by decide
  have hZeroLess : Binary32.zero.less Binary32.one = true := by decide
  simp only [CostedWith.ite_val, CostedWith.op_val, hNotLe, hAcc, hAdmitZero, hZeroLess, ↓reduceIte]

@[expose] def twoStepBiasNewConst : Binary32 :=
  biasStepFormula defaultBetaMin (Portable.ln defaultEtaBias) defaultEtaBias defaultMetaStep
    defaultGamma defaultWeightBound
    (((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)).saturate
      defaultBetaMin (Portable.ln defaultEtaBias))
    .zero .zero Binary32.one .zero .zero


theorem mkR2A2CapFactory_init_cfg (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (seed : UInt64) :
    ((mkR2A2CapFactory ops).init w seed).cfg = Config.forWire w := by rfl

theorem r2a2CapWireFactory_eq_mk :
    r2a2CapWireFactory = mkR2A2CapFactory defaultR2A2CapOps := by rfl

theorem r2a2CapWireInit_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    r2a2CapWireInit w seed = AgentState.initial w (Config.forWire w) seed := by rfl

theorem r2a2CapKernel_fields :
    r2a2CapKernel.factory = mkR2A2CapFactory r2a2CapKernel.ops ∧
    r2a2CapKernel.factory = r2a2CapWireFactory ∧
    r2a2CapKernel.ops = defaultR2A2CapOps ∧
    r2a2CapKernel.ops.admitWord = admitWord32 ∧
    r2a2CapKernel.ops.sparseUnit = sparseUnit32 ∧
    r2a2CapKernel.ops.stepSize = stepSize32 ∧
    r2a2CapKernel.ops.updateBeta = updateBeta32 ∧
    r2a2CapKernel.ops.perturbationUtil = perturbationUtil32 ∧
    r2a2CapKernel.ops.gtEligible = gtEligible32 ∧
    r2a2CapKernel.ops.biasTransfer = biasTransfer32 ∧
    r2a2CapKernel.ops.selectTie = selectTie32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r2a2CapWireFactory_agentId_eq :
    r2a2CapWireFactory.agentId = r2a2CapAgentId := by rfl

theorem r2a2CapWireFactory_buildId_eq :
    r2a2CapWireFactory.buildId = r2a2CapBuildId := by rfl

theorem r2a2CapWireFactory_init_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    r2a2CapWireFactory.init w seed = AgentState.initial w (Config.forWire w) seed := by rfl

theorem r2a2CapWireFactory_init_cfg (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (r2a2CapWireFactory.init w seed).cfg = Config.forWire w := by rfl

theorem r2a2CapWireFactory_step_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    r2a2CapWireFactory.step w state percept = r2a2CapStep w state percept := by rfl

theorem r2a2CapWireFactory_envelope_eq (w : Acorn.Wire.WireInterface) :
    r2a2CapWireFactory.envelope w = r2a2CapEnvelope w := by rfl

theorem r2a2CapWireFactory_admitInterface_eq (w : Acorn.Wire.WireInterface) :
    r2a2CapWireFactory.admitInterface w = true := by rfl

theorem r2a2CapStep_cfg_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.cfg = state.cfg := by rfl

theorem r2a2CapStep_stepCount (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.stepCount = state.stepCount + 1 := by
  have hUpd : ∀ obs feats pPre qPre act qAct rng1 rew,
      (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2.stepCount =
        state.stepCount + 1 := by
    intro obs feats pPre qPre act qAct rng1 rew
    unfold stepCoreUpdate stepCoreUpdateCosted
    simp only [costedBind_val, CostedWith.op_val]
    have hGt := applyGtReplacement_stepCount defaultR2A2CapOps
      { (updateUtilitiesCosted defaultR2A2CapOps
          (match ({ state with rng := rng1 } : AgentState w).prev with
           | none => CostedWith.pure { state with rng := rng1 }
           | some pr => learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1 } pr rew qAct).val
          feats).val with
        stepCount :=
          (updateUtilitiesCosted defaultR2A2CapOps
            (match ({ state with rng := rng1 } : AgentState w).prev with
             | none => CostedWith.pure { state with rng := rng1 }
             | some pr => learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1 } pr rew qAct).val
            feats).val.stepCount + 1 }
    unfold applyGtReplacement at hGt
    rw [hGt]
    dsimp only
    have hU := updateUtilities_stepCount defaultR2A2CapOps
      (match ({ state with rng := rng1 } : AgentState w).prev with
       | none => CostedWith.pure { state with rng := rng1 }
       | some pr => learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1 } pr rew qAct).val
      feats
    unfold updateUtilities at hU
    rw [hU]
    cases state.prev with
    | none => simp only [CostedWith.pure_val]
    | some pr =>
      exact congrArg (· + 1) (learnFromPrev_stepCount defaultR2A2CapOps _ pr _ _)
  unfold r2a2CapStep r2a2CapStepWith stepCore stepCoreCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  exact hUpd _ _ _ _ _ _ _ _

theorem r2a2CapStep_prev_isSome (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.prev.isSome = true := by
  unfold r2a2CapStep r2a2CapStepWith stepCore stepCoreCosted stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  rfl

theorem r2a2CapStep_prev_obs_size (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.prev.map (·.obs.size) = some state.cfg.obsDim := by
  unfold r2a2CapStep r2a2CapStepWith stepCore stepCoreCosted stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  exact congrArg some (encodeObs_size defaultR2A2CapOps state.cfg percept.obs)

private theorem stepCore_congr_reward (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (r1 r2 : Binary32) (hr : r1 = r2) :
    (let res := stepCore ops w state rawObs available r1
     let act := if available.allowed[res.1] = true then res.1 else available.firstLegal
     (act, { res.2 with cfg := state.cfg })) =
    (let res := stepCore ops w state rawObs available r2
     let act := if available.allowed[res.1] = true then res.1 else available.firstLegal
     (act, { res.2 with cfg := state.cfg })) := by
  subst hr
  rfl

theorem r2a2CapStep_nonfinite_reward_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hNonFin : isFiniteBits32 percept.reward.bits = false) :
    r2a2CapStep w state percept = r2a2CapStep w state { percept with reward := .zero } := by
  have hAdmitEq : admitOp defaultR2A2CapOps percept.reward =
      admitOp defaultR2A2CapOps Binary32.zero := by
    have hZ : admitOp defaultR2A2CapOps Binary32.zero = .zero := by
      unfold admitOp defaultR2A2CapOps
      decide
    have hN : admitOp defaultR2A2CapOps percept.reward = .zero := by
      unfold admitOp defaultR2A2CapOps admitWord32
      dsimp only
      rw [hNonFin]
      rfl
    exact hN.trans hZ.symm
  exact stepCore_congr_reward defaultR2A2CapOps w state percept.obs percept.available
    (admitOp defaultR2A2CapOps percept.reward) (admitOp defaultR2A2CapOps Binary32.zero) hAdmitEq

theorem r2a2CapStep_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (r2a2CapStep w state percept).1 := by
  unfold Acorn.Poly.PolyAction.Legal r2a2CapStep r2a2CapStepWith
  dsimp only
  split
  · assumption
  · exact percept.available.firstLegal_allowed

theorem r2a2CapWireFactory_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (r2a2CapWireFactory.step w state percept).1 := by
  rw [r2a2CapWireFactory_step_eq]
  exact r2a2CapStep_legal w state percept

private theorem stepCoreUpdate_none_early {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hPrev : state.prev = none) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero) :
    let out := (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2
    out.head = state.head ∧ out.cfg = state.cfg ∧ out.stepCount = state.stepCount + 1 ∧
      out.gtAccrual = .zero ∧ ∃ pr1, out.prev = some pr1 ∧ pr1.qVal = qAct := by
  unfold stepCoreUpdate stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  let st1 : AgentState w := { state with rng := rng1 }
  have hStepLt : (updateUtilities defaultR2A2CapOps st1 feats).stepCount + 1 <
      (updateUtilities defaultR2A2CapOps st1 feats).cfg.maturity := by
    rw [updateUtilities_stepCount, updateUtilities_cfg]
    exact hLt
  have hAcc0 : (updateUtilities defaultR2A2CapOps st1 feats).gtAccrual = .zero := by
    rw [updateUtilities_gtAccrual]
    exact hAcc
  have hEarly := applyGtReplacement_early
    { (updateUtilities defaultR2A2CapOps st1 feats) with
      stepCount := (updateUtilities defaultR2A2CapOps st1 feats).stepCount + 1 }
    hStepLt hAcc0
  unfold applyGtReplacement updateUtilities at hEarly
  rw [hPrev]
  simp only [CostedWith.pure_val]
  have hSt1Eq : AgentState.mk state.cfg rng1 state.stepCount state.gtAccrual
      state.sparse state.head state.stats none = st1 := by
    cases state
    simp only [st1] at hPrev ⊢
    cases hPrev
    rfl
  rw [hSt1Eq, hEarly]
  exact ⟨updateUtilities_head defaultR2A2CapOps st1 feats,
    updateUtilities_cfg defaultR2A2CapOps st1 feats,
    congrArg (· + 1) (updateUtilities_stepCount defaultR2A2CapOps st1 feats), rfl, _, rfl, rfl⟩

private theorem stepCoreUpdate_some_early_wBias_aux {w : Acorn.Wire.WireInterface}
    (state st2 st3 : AgentState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat)
    (hPrev : state.prev = some pr)
    (hSt2 : (learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1 } pr rew qAct).val = st2)
    (hSt3 : (updateUtilitiesCosted defaultR2A2CapOps st2 feats).val = st3)
    (hLt : st3.stepCount + 1 < st3.cfg.maturity) (hAcc : st3.gtAccrual = .zero)
    (hHead3 : st3.head = st2.head)
    (hWBias2 : st2.head.wBias = (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias) :
    (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2.head.wBias =
      (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias := by
  unfold stepCoreUpdate stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hMatch : (match ({ state with rng := rng1 } : AgentState w).prev with
      | none => CostedWith.pure (σ := R2A2CapSite) { state with rng := rng1 }
      | some pr => learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1 } pr rew qAct).val =
      st2 := by
    change (match state.prev with
      | none => CostedWith.pure (σ := R2A2CapSite) { state with rng := rng1 }
      | some pr => learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1 } pr rew qAct).val =
      st2
    rw [hPrev]
    dsimp only
    rw [← hPrev]
    exact hSt2
  rw [hMatch, hSt3]
  have hEarly := applyGtReplacement_early { st3 with stepCount := st3.stepCount + 1 } hLt hAcc
  unfold applyGtReplacement at hEarly
  rw [hEarly]
  exact (congrArg ReadoutParams.wBias hHead3).trans hWBias2

private theorem stepCoreUpdate_some_early_wBias {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat)
    (hPrev : state.prev = some pr) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero) :
    (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2.head.wBias =
      (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias := by
  let st1 : AgentState w := { state with rng := rng1 }
  let st2 := learnFromPrev defaultR2A2CapOps st1 pr rew qAct
  let st3 := updateUtilities defaultR2A2CapOps st2 feats
  exact stepCoreUpdate_some_early_wBias_aux state st2 st3 obs feats pPre qPre act qAct rng1 rew pr
    hPrev rfl rfl
    (by
      dsimp only [st3, st2]
      rw [updateUtilities_stepCount, updateUtilities_cfg, learnFromPrev_stepCount, learnFromPrev_cfg]
      exact hLt)
    (by
      dsimp only [st3, st2]
      rw [updateUtilities_gtAccrual, learnFromPrev_gtAccrual]
      exact hAcc)
    (updateUtilities_head defaultR2A2CapOps st2 feats)
    ((learnFromPrev_head_wBias st1 pr rew qAct).trans (learnFromPrev_head_wBias state pr rew qAct).symm)

private theorem r2a2CapStep_none_early {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hPrev : state.prev = none) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero)
    (hQ : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps state obs feats) idx = .zero) :
    let out := (r2a2CapStep w state percept).2
    out.head = state.head ∧ out.cfg = state.cfg ∧ out.stepCount = state.stepCount + 1 ∧
      out.gtAccrual = .zero ∧ ∃ pr1, out.prev = some pr1 ∧ pr1.qVal = .zero := by
  unfold evalQValues at hQ
  unfold r2a2CapStep r2a2CapStepWith stepCore stepCoreCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  let obs := (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps state obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps state obs fwd.1).val
  let sel := (selectActionRawCosted defaultR2A2CapOps state.cfg qVals percept.available state.rng).val
  let act := if percept.available.allowed[sel.1] = true then sel.1 else percept.available.firstLegal
  have hCore := stepCoreUpdate_none_early state obs fwd.1 fwd.2.1 fwd.2.2 act
    (getB32 qVals act.val) sel.2 (admitOp defaultR2A2CapOps percept.reward) hPrev hLt hAcc
  rcases hCore with ⟨hH, _, hSt, hA, pr1, hPr, hQVal⟩
  exact ⟨hH, trivial, hSt, hA, pr1, hPr, hQVal.trans (hQ obs fwd.1 act.val)⟩

private theorem r2a2CapStep_some_early_wBias {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (pr : PrevRecord w.iface.maxActions.word.toNat)
    (hPrev : state.prev = some pr) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero)
    (hQ : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps state obs feats) idx = .zero) :
    (r2a2CapStep w state percept).2.head.wBias =
      (learnFromPrev defaultR2A2CapOps state pr (admit32 percept.reward) .zero).head.wBias := by
  have hGen : ∀ obs feats pPre qPre act qAct rng1,
      qAct = .zero →
      (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1
        (admitOp defaultR2A2CapOps percept.reward)).2.head.wBias =
        (learnFromPrev defaultR2A2CapOps state pr (admit32 percept.reward) .zero).head.wBias := by
    intro obs feats pPre qPre act qAct rng1 hq
    rw [hq]
    exact stepCoreUpdate_some_early_wBias state obs feats pPre qPre act .zero rng1
      (admit32 percept.reward) pr hPrev hLt hAcc
  unfold r2a2CapStep r2a2CapStepWith stepCore stepCoreCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  exact hGen _ _ _ _ _ _ _ (hQ _ _ _)

theorem r2a2CapStep_twoStep_wBias_entry (w : Acorn.Wire.WireInterface) (seed : UInt64)
    (p0 p1 : Acorn.Poly.PolyPercept w.iface) (hRew : p1.reward = Binary32.one) :
    let s0 := r2a2CapWireFactory.init w seed
    let s1 := (r2a2CapWireFactory.step w s0 p0).2
    let s2 := (r2a2CapWireFactory.step w s1 p1).2
    ∃ pa : Fin w.iface.maxActions.word.toNat,
      s1.head.wBias[pa.val]? = some .zero ∧
      s2.head.wBias[pa.val]? = some twoStepBiasNewConst := by
  intro s0 s1 s2
  have hs0Cfg : s0.cfg = Config.forWire w := rfl
  have hs0ZeroBias : ∀ a, getB32 s0.head.wBias a = .zero := fun a => getB32_replicate_zero _ a
  have hs0ZeroLin : ∀ i, getB32 s0.head.wLin i = .zero := fun i => getB32_replicate_zero _ i
  have hs0ZeroNl : ∀ i, getB32 s0.head.wNl i = .zero := fun i => getB32_replicate_zero _ i
  have hQ0 : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps s0 obs feats) idx = .zero :=
    fun obs feats idx =>
      evalQValues_zero_weights defaultR2A2CapOps s0 obs feats hs0ZeroBias hs0ZeroLin hs0ZeroNl idx
  have hs1Eq : s1 = (r2a2CapStep w s0 p0).2 := rfl
  have hs2Eq : s2 = (r2a2CapStep w s1 p1).2 := rfl
  have hs1Info := r2a2CapStep_none_early s0 p0 rfl (by change 1 < 400; decide) rfl hQ0
  rcases hs1Info with ⟨hs1Head0, hs1Cfg0, hs1Step0, hs1Acc0, pr1, hs1Prev0, hpr1Q⟩
  have hs1Head : s1.head = s0.head := by rw [hs1Eq]; exact hs1Head0
  have hs1Cfg : s1.cfg = Config.forWire w := by rw [hs1Eq]; exact hs1Cfg0.trans hs0Cfg
  have hs1Step : s1.stepCount = 1 := by rw [hs1Eq]; exact hs1Step0
  have hs1Acc : s1.gtAccrual = .zero := by rw [hs1Eq]; exact hs1Acc0
  have hs1Prev : s1.prev = some pr1 := by rw [hs1Eq]; exact hs1Prev0
  have hs1ZeroBias : ∀ a, getB32 s1.head.wBias a = .zero := by rw [hs1Head]; exact hs0ZeroBias
  have hs1ZeroLin : ∀ i, getB32 s1.head.wLin i = .zero := by rw [hs1Head]; exact hs0ZeroLin
  have hs1ZeroNl : ∀ i, getB32 s1.head.wNl i = .zero := by rw [hs1Head]; exact hs0ZeroNl
  have hQ1 : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps s1 obs feats) idx = .zero :=
    fun obs feats idx =>
      evalQValues_zero_weights defaultR2A2CapOps s1 obs feats hs1ZeroBias hs1ZeroLin hs1ZeroNl idx
  have hAdmitOne : admit32 p1.reward = Binary32.one := by rw [hRew]; decide
  have hs2Bias : s2.head.wBias = setB32 s1.head.wBias pr1.action.val twoStepBiasNewConst := by
    rw [hs2Eq]
    have hCore := r2a2CapStep_some_early_wBias s1 p1 pr1 hs1Prev
      (by rw [hs1Step, hs1Cfg]; change 2 < 400; decide) hs1Acc hQ1
    rw [hCore, hAdmitOne, learnFromPrev_head_wBias, hpr1Q, hs1Cfg, hs1Head]
    have hBetaEq : s0.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
        (updateBetaOp defaultR2A2CapOps (Config.forWire w) .bias
          (Portable.ln defaultAlphaInitBias) .zero) := rfl
    have hBetaPa : getB32 s0.head.betaBias pr1.action.val =
        updateBeta32 (Config.forWire w) .bias (Portable.ln defaultAlphaInitBias) .zero := by
      rw [hBetaEq, getB32_replicate_val _ _ _ pr1.action.isLt, updateBetaBy_default]
    have hHPa : getB32 s0.head.hBias pr1.action.val = .zero := getB32_replicate_zero _ _
    have hWPa : getB32 s0.head.wBias pr1.action.val = .zero := getB32_replicate_zero _ _
    rw [hBetaPa, hHPa, hWPa, ← hs1Head]
    unfold twoStepBiasNewConst updateBeta32 Config.betaMaxOf Config.forWire
    dsimp only
  have hPaLt : pr1.action.val < s1.head.wBias.size := by
    rw [hs1Head]
    change pr1.action.val < (Array.replicate w.iface.maxActions.word.toNat Binary32.zero).size
    rw [Array.size_replicate]
    exact pr1.action.isLt
  refine ⟨pr1.action, ?_, ?_⟩
  · rw [hs1Head]
    change (Array.replicate w.iface.maxActions.word.toNat Binary32.zero)[pr1.action.val]? = some .zero
    simp [pr1.action.isLt]
  · rw [hs2Bias]
    unfold setB32
    simp [hPaLt]

theorem r2a2CapStepCostedWith_val (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStepCostedWith ops w state percept).val = r2a2CapStepWith ops w state percept := by
  unfold r2a2CapStepCostedWith r2a2CapStepWith stepCore
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  rfl

theorem r2a2CapStepCosted_val (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStepCosted w state percept).val = r2a2CapStep w state percept :=
  r2a2CapStepCostedWith_val defaultR2A2CapOps w state percept

theorem stepCosted_val_eq_factory (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (stepCosted w state percept).val = r2a2CapWireFactory.step w state percept :=
  r2a2CapStepCosted_val w state percept


end Acorn.R2A2Cap
