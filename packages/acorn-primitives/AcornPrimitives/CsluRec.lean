module

public import AcornPrimitives.CsluProposer
public import AcornPrimitives.R2A2Cap

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

@[expose] def defaultSlotKeyWt : Binary32 := ⟨0x3d4ccccd⟩
@[expose] def defaultRecUtilDecay : Binary32 := ⟨0x3f7eb852⟩
@[expose] def defaultOneMinusRecUtilDecay : Binary32 := ⟨0x3ba3d70a⟩
@[expose] def defaultDeadAbs : Binary32 := ⟨0x3dcccccd⟩
@[expose] def defaultDeadPoolMax : Binary32 := ⟨0x3ecccccd⟩
@[expose] def defaultDeadRel : Binary32 := ⟨0x3da3d70a⟩
@[expose] def defaultXrEps : Binary32 := ⟨0x358637bd⟩
@[expose] def defaultSlotUtilDecay : Binary32 := ⟨0x3f7d70a4⟩
@[expose] def defaultOneMinusSlotUtilDecay : Binary32 := ⟨0x3c23d70a⟩

@[expose, noinline] def recForwardUnitCosted (ops : CsluOps) (cfg : Config)
    (rec : RecState) (obs : Array Binary32) (i : Nat) :
    CostedWith CsluSite (Binary32 × Binary32 × Binary32) :=
  let kIn := cfg.sparseFanIn
  let base := i * kIn
  let zg0 := Conversion.widen (admitCsluOp ops (getB32 rec.params.bg i))
  let zv0 := Conversion.widen (admitCsluOp ops (getB32 rec.params.bv i))
  CostedWith.bind
    (foldNatCosted kIn (zg0, zv0) fun (zg, zv) k =>
      let idx := base + k
      let ch := getNat rec.wiring.inIdx idx
      let xk := getB32 obs ch
      let next :=
        if xk == .zero then (zg, zv)
        else
          let x64 := Conversion.widen (admitCsluOp ops xk)
          let wg64 := Conversion.widen (admitCsluOp ops (getB32 rec.params.wg idx))
          let wv64 := Conversion.widen (admitCsluOp ops (getB32 rec.params.wv idx))
          (zg.add (wg64.mul x64), zv.add (wv64.mul x64))
      CostedWith.op .sparseForward next)
    fun (zg, zv) =>
      let g := ops.unitAct .gate (admitCsluOp ops (Conversion.narrow zg))
      let v := ops.unitAct .value (admitCsluOp ops (Conversion.narrow zv))
      let hNext := ops.csluStep (getB32 rec.dyn.hCur i) g v
      CostedWith.op .sparseForward (g, v, hNext)

@[expose, noinline] def recForwardCosted (ops : CsluOps) (cfg : Config)
    (rec : RecState) (obs : Array Binary32) :
    CostedWith CsluSite (Array Binary32 × Array Binary32 × Array Binary32) :=
  let h := cfg.memUnits
  let init : Array Binary32 × Array Binary32 × Array Binary32 :=
    (Array.mkEmpty h, Array.mkEmpty h, Array.mkEmpty h)
  foldNatCosted h init fun (gs, vs, hs) i =>
    CostedWith.bind (recForwardUnitCosted ops cfg rec obs i) fun (g, v, hNext) =>
      CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNext)

@[expose, noinline] def slotStepUpdate (ops : CsluOps) (cfg : Config) (td ji eVal vOld : Binary32) :
    Binary32 × Binary32 × Binary64 :=
  let ph := admitCsluOp ops (Conversion.narrow
    ((Conversion.widen (admitCsluOp ops ji)).mul (Conversion.widen (admitCsluOp ops eVal))))
  if ph == .zero then
    (vOld, .zero, PortableTrig.zero64)
  else
    let gp64 := (Conversion.widen (admitCsluOp ops td)).mul (Conversion.widen ph)
    let gp := admitCsluOp ops (Conversion.narrow gp64)
    let ag := abs32 gp
    let vNew := admitNonneg32 (ops.slotScaleUpdate cfg vOld ag)
    let stp := ops.slotNormStep cfg gp vNew
    let dq := (Conversion.widen ph).mul (Conversion.widen (admitCsluOp ops stp))
    (vNew, stp, dq)

@[expose, noinline] def recLearnBiasVecCosted (ops : CsluOps) (cfg : Config)
    (td : Binary32) (jPrev es vs : Array Binary32) (dq0 : Binary64) :
    CostedWith CsluSite (Array Binary32 × Array Binary32 × Binary64) :=
  let h := cfg.memUnits
  foldNatCosted h (vs, Array.mkEmpty h, dq0) fun (vArr, rsArr, dq) i =>
    let (vNew, stp, dqi) := slotStepUpdate ops cfg td (getB32 jPrev i) (getB32 es i) (getB32 vArr i)
    CostedWith.op .sparseBackprop (setB32 vArr i vNew, rsArr.push stp, dq.add dqi)

@[expose, noinline] def recLearnMatCosted (ops : CsluOps) (cfg : Config)
    (td : Binary32) (jPrev es vs : Array Binary32) (dq0 : Binary64) :
    CostedWith CsluSite (Array Binary32 × Array Binary32 × Binary64) :=
  let h := cfg.memUnits
  let kIn := cfg.sparseFanIn
  let nW := h * kIn
  foldNatCosted nW (vs, Array.mkEmpty nW, dq0) fun (vArr, rsArr, dq) idx =>
    let ji := getB32 jPrev (idx / kIn)
    let (vNew, stp, dqi) := slotStepUpdate ops cfg td ji (getB32 es idx) (getB32 vArr idx)
    CostedWith.op .sparseBackprop (setB32 vArr idx vNew, rsArr.push stp, dq.add dqi)

@[expose, noinline] def applyParamSliceCosted (ops : CsluOps) (cfg : Config) (k : ParamKind)
    (scale : Binary32) (count : Nat) (th rs : Array Binary32) :
    CostedWith CsluSite (Array Binary32) :=
  let sc64 := Conversion.widen (admitCsluOp ops scale)
  foldNatCosted count th fun arr idx =>
    let r := getB32 rs idx
    let next :=
      if r == .zero then arr
      else
        let cur := Conversion.widen (admitCsluOp ops (getB32 arr idx))
        let upd := Conversion.narrow (cur.add (sc64.mul (Conversion.widen (admitCsluOp ops r))))
        setB32 arr idx (ops.clampParam cfg k upd)
    CostedWith.op .sparseBackprop next

@[expose, noinline] def l2ProjectRowCosted (ops : CsluOps) (kIn base : Nat)
    (maxNorm : Binary32) (ws : Array Binary32) : CostedWith CsluSite (Array Binary32) :=
  CostedWith.bind
    (foldNatCosted kIn PortableTrig.zero64 fun sq k =>
      let w64 := Conversion.widen (admitCsluOp ops (getB32 ws (base + k)))
      CostedWith.op .sparseBackprop (sq.add (w64.mul w64)))
    fun sq64 =>
      let nrm := admitNonneg32 (Portable.sqrt (admitNonneg32 (Conversion.narrow sq64)))
      CostedWith.ite ((maxNorm.less nrm && defaultNormMin.less nrm) = true)
        (fun _ =>
          let sc := ops.capScale nrm maxNorm
          foldNatCosted kIn ws fun arr k =>
            let idx := base + k
            let wNew := admitCsluOp ops ((getB32 arr idx).mul sc)
            CostedWith.op .sparseBackprop (setB32 arr idx wNew))
        (fun _ => CostedWith.op .scalarOp ws)

@[expose, noinline] def l2ProjectMatrixCosted (ops : CsluOps) (h kIn : Nat)
    (maxNorm : Binary32) (ws : Array Binary32) : CostedWith CsluSite (Array Binary32) :=
  foldNatCosted h ws fun arr i =>
    l2ProjectRowCosted ops kIn (i * kIn) maxNorm arr

@[expose, noinline] def anyNonZeroCosted (arr : Array Binary32) (n : Nat) :
    CostedWith CsluSite Bool :=
  foldNatCosted n false fun found i =>
    CostedWith.op .read (found || getB32 arr i != .zero)

@[expose, noinline] def recLearnCoreCosted (ops : CsluOps) (cfg : Config)
    (rec : RecState) (jPrev : Array Binary32) (td : Binary32) :
    CostedWith CsluSite RecState :=
  let h := cfg.memUnits
  let kIn := cfg.sparseFanIn
  let tr := rec.traces
  CostedWith.bind (recLearnBiasVecCosted ops cfg td jPrev tr.eBg tr.vBg PortableTrig.zero64)
    fun (vBg', rsBg, dq1) =>
      CostedWith.bind (recLearnBiasVecCosted ops cfg td jPrev tr.eBv tr.vBv dq1)
        fun (vBv', rsBv, dq2) =>
          CostedWith.bind (recLearnMatCosted ops cfg td jPrev tr.eWg tr.vWg dq2)
            fun (vWg', rsWg, dq3) =>
              CostedWith.bind (recLearnMatCosted ops cfg td jPrev tr.eWv tr.vWv dq3)
                fun (vWv', rsWv, dq4) =>
                  let eff := admitCsluOp ops (Conversion.narrow
                    (dq4.div (Conversion.widen (admitCsluOp ops td))))
                  let sc := ops.capScale eff cfg.etaRec
                  let p := rec.params
                  CostedWith.bind (applyParamSliceCosted ops cfg .gateBias sc h p.bg rsBg)
                    fun bg' =>
                      CostedWith.bind (applyParamSliceCosted ops cfg .valBias sc h p.bv rsBv)
                        fun bv' =>
                          CostedWith.bind
                            (applyParamSliceCosted ops cfg .weight sc (h * kIn) p.wg rsWg)
                            fun wg1 =>
                              CostedWith.bind
                                (applyParamSliceCosted ops cfg .weight sc (h * kIn) p.wv rsWv)
                                fun wv1 =>
                                  CostedWith.bind (l2ProjectMatrixCosted ops h kIn cfg.gateL2Max wg1)
                                    fun wg2 =>
                                      CostedWith.bind
                                        (l2ProjectMatrixCosted ops h kIn cfg.valL2Max wv1)
                                        fun wv2 =>
                                          CostedWith.op .sparseBackprop
                                            { rec with
                                              params := { bg := bg', bv := bv', wg := wg2, wv := wv2 }
                                              traces :=
                                                { tr with
                                                  vBg := vBg', vBv := vBv', vWg := vWg', vWv := vWv' } }

@[expose, noinline] def recLearnCosted (ops : CsluOps) (cfg : Config)
    (rec : RecState) (jPrev : Array Binary32) (td : Binary32) :
    CostedWith CsluSite RecState :=
  CostedWith.ite (td == .zero)
    (fun _ => CostedWith.op .scalarOp rec)
    (fun _ =>
      CostedWith.bind (anyNonZeroCosted jPrev cfg.memUnits) fun hasJ =>
        CostedWith.ite hasJ
          (fun _ => recLearnCoreCosted ops cfg rec jPrev td)
          (fun _ => CostedWith.op .scalarOp rec))

@[expose, noinline] def recAdvanceUnitTracesCosted (ops : CsluOps) (kIn i : Nat)
    (g dg dv : Binary32) (inIdx : Array Nat) (obs eWg eWv : Array Binary32) :
    CostedWith CsluSite (Array Binary32 × Array Binary32) :=
  let base := i * kIn
  let dg64 := Conversion.widen (admitCsluOp ops dg)
  let dv64 := Conversion.widen (admitCsluOp ops dv)
  foldNatCosted kIn (eWg, eWv) fun (eg, ev) k =>
    let idx := base + k
    let xk64 := Conversion.widen (admitCsluOp ops (getB32 obs (getNat inIdx idx)))
    let locG := admitCsluOp ops (Conversion.narrow (dg64.mul xk64))
    let locV := admitCsluOp ops (Conversion.narrow (dv64.mul xk64))
    let eg' := setB32 eg idx (ops.rtrlTrace (getB32 eg idx) g locG)
    let ev' := setB32 ev idx (ops.rtrlTrace (getB32 ev idx) g locV)
    CostedWith.op .sparseBackprop (eg', ev')

@[expose, noinline] def recAdvanceTracesCosted (ops : CsluOps) (cfg : Config)
    (rec : RecState) (obs fwdG fwdV fwdHNext : Array Binary32) :
    CostedWith CsluSite RecState :=
  let h := cfg.memUnits
  let kIn := cfg.sparseFanIn
  let tr := rec.traces
  CostedWith.bind
    (foldNatCosted h (tr.eBg, tr.eBv, tr.eWg, tr.eWv) fun (eBg, eBv, eWg, eWv) i =>
      let g := getB32 fwdG i
      let v := getB32 fwdV i
      let g64 := Conversion.widen (admitCsluOp ops g)
      let v64 := Conversion.widen (admitCsluOp ops v)
      let h64 := Conversion.widen (admitCsluOp ops (getB32 rec.dyn.hCur i))
      let a64 := PortableTrig.one64.sub g64
      let dg := admitCsluOp ops (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      let dv := admitCsluOp ops (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      let eBg' := setB32 eBg i (ops.rtrlTrace (getB32 eBg i) g dg)
      let eBv' := setB32 eBv i (ops.rtrlTrace (getB32 eBv i) g dv)
      CostedWith.bind (recAdvanceUnitTracesCosted ops kIn i g dg dv rec.wiring.inIdx obs eWg eWv)
        fun (eWg', eWv') =>
          CostedWith.op .sparseBackprop (eBg', eBv', eWg', eWv'))
    fun (eBg', eBv', eWg', eWv') =>
      CostedWith.op .sparseBackprop
        { rec with
          traces := { tr with eBg := eBg', eBv := eBv', eWg := eWg', eWv := eWv' }
          dyn := { rec.dyn with hPrev := rec.dyn.hCur, hCur := fwdHNext } }

@[expose, noinline] def pickGBcastCosted (cfg : Config) (recUtil fwdG : Array Binary32) :
    CostedWith CsluSite Binary32 :=
  CostedWith.bind
    (foldNatCosted cfg.memUnits (none : Option (Nat × Binary32)) fun best? i =>
      let u := getB32 recUtil i
      let next :=
        match best? with
        | none => if defaultGBcastDefault.less u then some (i, u) else none
        | some (_, bu) => if bu.less u then some (i, u) else best?
      CostedWith.op .read next)
    fun best? =>
      match best? with
      | none => CostedWith.op .scalarOp defaultGBcastDefault
      | some (i, _) => CostedWith.op .scalarOp (getB32 fwdG i)

@[expose, noinline] def updateSlotUtilitiesCosted (cfg : Config) (rec : RecState)
    (x2Ema : Array Binary32) : CostedWith CsluSite RecWiring :=
  let nW := cfg.memUnits * cfg.sparseFanIn
  let wr := rec.wiring
  CostedWith.bind
    (foldNatCosted nW (wr.slotUtil, wr.slotAge) fun (suArr, saArr) idx =>
      let ch := getNat wr.inIdx idx
      let x2 := admitNonneg32 (getB32 x2Ema ch)
      let xr := admitNonneg32 (Portable.sqrt (admitNonneg32 (x2.add defaultXrEps)))
      let wMag := admitNonneg32 ((abs32 (getB32 rec.params.wg idx)).add
        (abs32 (getB32 rec.params.wv idx)))
      let inst := admitNonneg32 (wMag.mul xr)
      let oldSu := admitNonneg32 (getB32 suArr idx)
      let newSu := admitNonneg32 ((defaultSlotUtilDecay.mul oldSu).add
        (defaultOneMinusSlotUtilDecay.mul inst))
      CostedWith.op .utilUpdate
        (setB32 suArr idx newSu, setNat saArr idx (getNat saArr idx + 1)))
    fun (su', sa') =>
      CostedWith.op .utilUpdate { wr with slotUtil := su', slotAge := sa' }

@[expose, noinline] def findRewireSlotCosted (pOps : ProposerOps) (cfg : Config)
    (wr : RecWiring) (prop : ProposerState) (base candCh : Nat) :
    CostedWith CsluSite (Option Nat) :=
  let nAdapt := min cfg.sparseFanIn cfg.adaptSlots
  let candScore := getB32 prop.scores.chanScore candCh
  CostedWith.bind
    (foldNatCosted nAdapt (none : Option (Nat × Int)) fun best? k =>
      let idx := base + k
      let su := getB32 wr.slotUtil idx
      let curScore := getB32 prop.scores.chanScore (getNat wr.inIdx idx)
      let q : SlotQuery32 :=
        { proposalReady := true
          slotAge := getNat wr.slotAge idx
          slotUtil := su
          currentChanScore := curScore
          candChanScore := candScore }
      let next :=
        if pOps.slotRewireEligible cfg.proposer q then
          let key := admitNonneg32 (su.add (admitNonneg32 (defaultSlotKeyWt.mul curScore)))
          let qKey := gtTieBucketHalf key defaultBankTieScale64
          match best? with
          | none => some (k, qKey)
          | some (_, bq) => if qKey < bq then some (k, qKey) else best?
        else best?
      CostedWith.op .gtVictim next)
    fun best? => CostedWith.op .scalarOp (best?.map Prod.fst)

@[expose, noinline] def rewireOneSlot (rec : RecState) (idx newCh : Nat) : RecState :=
  { rec with
    params :=
      { rec.params with
        wg := setB32 rec.params.wg idx .zero
        wv := setB32 rec.params.wv idx .zero }
    traces :=
      { rec.traces with
        eWg := setB32 rec.traces.eWg idx .zero
        eWv := setB32 rec.traces.eWv idx .zero
        vWg := setB32 rec.traces.vWg idx .zero
        vWv := setB32 rec.traces.vWv idx .zero }
    wiring :=
      { rec.wiring with
        inIdx := setNat rec.wiring.inIdx idx newCh
        slotUtil := setB32 rec.wiring.slotUtil idx .zero
        slotAge := setNat rec.wiring.slotAge idx 0 } }

@[expose, noinline] def recSlotRewireBatchCosted (pOps : ProposerOps) (cfg : Config)
    (stepCount : Nat) (rec : RecState) (prop : ProposerState) :
    CostedWith CsluSite RecState :=
  let h := max 1 cfg.memUnits
  let kIn := cfg.sparseFanIn
  let nBatch := min 4 cfg.memUnits
  let batchStart := ((stepCount / 128) * 4) % h
  foldNatCosted nBatch rec fun cur bi =>
    let u := (batchStart + bi) % h
    let base := u * kIn
    CostedWith.bind
      (proposerTopMissingCosted prop cur.wiring.inIdx base kIn cfg.proposer.minProposalScore)
      fun cand? =>
        match cand? with
        | none => CostedWith.op .scalarOp cur
        | some newCh =>
          CostedWith.bind (findRewireSlotCosted pOps cfg cur.wiring prop base newCh) fun slot? =>
            match slot? with
            | none => CostedWith.op .scalarOp cur
            | some k => CostedWith.op .gtReplace (rewireOneSlot cur (base + k) newCh)

@[expose, noinline] def computeRecUnitOutWeightCosted (cfg : Config) (actCount i : Nat)
    (wMem wNl gateWMem : Array Binary32) : CostedWith CsluSite Binary32 :=
  let h := cfg.memUnits
  let halfB := cfg.baseCfg.bankSize / 2
  CostedWith.bind
    (foldNatCosted actCount Binary32.zero fun s a =>
      CostedWith.op .utilUpdate (admitNonneg32 (s.add (abs32 (getB32 wMem (a * h + i))))))
    fun w0 =>
      foldNatCosted halfB w0 fun s pu =>
        let gw := abs32 (getB32 gateWMem (pu * h + i))
        CostedWith.ite (Binary32.zero.less gw = true)
          (fun _ =>
            CostedWith.bind
              (foldNatCosted actCount Binary32.zero fun wn a =>
                CostedWith.op .utilUpdate
                  (admitNonneg32 (wn.add (abs32 (getB32 wNl (a * cfg.baseCfg.bankSize + (halfB + pu)))))))
              fun wn =>
                CostedWith.op .utilUpdate (admitNonneg32 (s.add (admitNonneg32 (gw.mul wn)))))
          (fun _ => CostedWith.op .scalarOp s)

@[expose, noinline] def updateRecUnitStatsCosted (cfg : Config) (actCount : Nat)
    (rec : RecState) (wMem wNl gateWMem : Array Binary32) :
    CostedWith CsluSite RecDyn :=
  let d := rec.dyn
  CostedWith.bind
    (foldNatCosted cfg.memUnits (d.hMean, d.hVar, d.recUtil, d.recAge)
      fun (hm, hv, ru, ra) i =>
        let hi := admit32 (getB32 d.hCur i)
        let oldM := getB32 hm i
        let diff := admit32 (hi.sub oldM)
        let newM := admit32 (oldM.add (defaultOneMinusSlotUtilDecay.mul diff))
        let diff2 := admit32 (hi.sub newM)
        let oldV := admitNonneg32 (getB32 hv i)
        let newV := admitNonneg32 ((defaultSlotUtilDecay.mul oldV).add
          (defaultOneMinusSlotUtilDecay.mul (diff.mul diff2)))
        let hstd := admitNonneg32 (Portable.sqrt newV)
        CostedWith.bind (computeRecUnitOutWeightCosted cfg actCount i wMem wNl gateWMem)
          fun wOut =>
            let newRu := admitNonneg32 ((defaultRecUtilDecay.mul (admitNonneg32 (getB32 ru i))).add
              (defaultOneMinusRecUtilDecay.mul (admitNonneg32 (hstd.mul wOut))))
            CostedWith.op .utilUpdate
              (setB32 hm i newM, setB32 hv i newV, setB32 ru i newRu,
                setNat ra i (getNat ra i + 1)))
    fun (hm', hv', ru', ra') =>
      CostedWith.op .utilUpdate { d with hMean := hm', hVar := hv', recUtil := ru', recAge := ra' }

@[expose, noinline] def findDeadRecVictimCosted (ops : CsluOps) (cfg : Config)
    (dyn : RecDyn) (parity : Nat) :
    CostedWith CsluSite (Option Nat) :=
  let h := cfg.memUnits
  CostedWith.bind
    (foldNatCosted h (Array.mkEmpty (h / 2), Binary32.zero) fun (arr, pMax) i =>
      let next :=
        if i % 2 == parity then
          let u := admitNonneg32 (getB32 dyn.recUtil i)
          let pm := if pMax.less u then u else pMax
          (arr.push u, pm)
        else (arr, pMax)
      CostedWith.op .gtVictim next)
    fun (poolArr, poolMax) =>
      CostedWith.bind (CostedWith.arrayToList poolArr) fun poolList =>
        CostedWith.bind (median32Costed (r2a2OpsFor ops cfg) poolList) fun medU =>
          let relThr := admitNonneg32 (defaultDeadRel.mul poolMax)
          CostedWith.bind
            (foldNatCosted h (none : Option (Nat × Int)) fun best? i =>
              let next :=
                if i % 2 == parity && decide (6000 ≤ getNat dyn.recAge i) then
                  let u := admitNonneg32 (getB32 dyn.recUtil i)
                  let leMed := !medU.less u
                  let isDead := u.less defaultDeadAbs ||
                    (defaultDeadPoolMax.less poolMax && u.less relThr)
                  if leMed && isDead then
                    let qU := gtTieBucket u defaultRecTieScale64
                    match best? with
                    | none => some (i, qU)
                    | some (_, bq) => if qU < bq then some (i, qU) else best?
                  else best?
                else best?
              CostedWith.op .gtVictim next)
            fun best? => CostedWith.op .scalarOp (best?.map Prod.fst)

@[expose, noinline] def resetRecUnitReadoutCosted (ops : CsluOps) (cfg : Config)
    (actCount victim : Nat) (hMeanV : Binary32) (urRng : Acorn.Rng.Xoshiro256)
    (wBias : Array Binary32) (memHd : MemReadout) :
    CostedWith CsluSite (Array Binary32 × MemReadout) :=
  let h := cfg.memUnits
  let bMem0 := updateBeta32 cfg.baseCfg .linear (Portable.ln cfg.alphaInitMem) .zero
  CostedWith.bind
    (foldNatCosted actCount (wBias, memHd) fun (wb, mh) a =>
      let idx := a * h + victim
      let wbNew := biasTransfer32 cfg.baseCfg (getB32 wb a) hMeanV (getB32 mh.wMem idx)
      CostedWith.op .gtReplace
        (setB32 wb a wbNew,
          { wMem := setB32 mh.wMem idx .zero
            betaMem := setB32 mh.betaMem idx bMem0
            hMem := setB32 mh.hMem idx .zero
            vMem := setB32 mh.vMem idx .zero }))
    fun (wb1, mh1) =>
      CostedWith.ite (victim % 2 == 0)
        (fun _ =>
          CostedWith.bind
            (foldNatCosted actCount (mh1.wMem, PortableTrig.zero64, urRng) fun (arr, s, r) a =>
              let (v, r1) := unifWeight ops defaultWmScale r
              CostedWith.op .gtReplace
                (setB32 arr (a * h + victim) v, s.add (Conversion.widen v), r1))
            fun (wm1, sum64, _) =>
              let mean64 := sum64.div (Binary64.ofUInt64 (max 1 actCount).toUInt64)
              CostedWith.bind
                (foldNatCosted actCount wm1 fun arr a =>
                  let idx := a * h + victim
                  let v := admitCsluOp ops (Conversion.narrow
                    ((Conversion.widen (getB32 arr idx)).sub mean64))
                  CostedWith.op .gtReplace (setB32 arr idx v))
                fun wm2 => CostedWith.op .gtReplace (wb1, { mh1 with wMem := wm2 }))
        (fun _ => CostedWith.op .scalarOp (wb1, mh1))

@[expose, noinline] def resetRecUnitWeightsCosted (cfg : Config) (victim : Nat)
    (rec : RecState) (rcnt : UInt32) : CostedWith CsluSite RecState :=
  let kIn := cfg.sparseFanIn
  let base := victim * kIn
  let p := rec.params
  let tr := rec.traces
  let wr := rec.wiring
  CostedWith.bind
    (foldNatCosted kIn (p.wg, p.wv, tr.eWg, tr.eWv, tr.vWg, tr.vWv, wr.slotUtil, wr.slotAge)
      fun (wg, wv, eWg, eWv, vWg, vWv, su, sa) k =>
        let idx := base + k
        CostedWith.op .gtReplace
          (setB32 wg idx .zero, setB32 wv idx .zero,
            setB32 eWg idx .zero, setB32 eWv idx .zero,
            setB32 vWg idx .zero, setB32 vWv idx .zero,
            setB32 su idx .zero, setNat sa idx 0))
    fun (wg', wv', eWg', eWv', vWg', vWv', su', sa') =>
      CostedWith.op .gtReplace
        { params :=
            { bg := setB32 p.bg victim (initBgForUnit victim)
              bv := setB32 p.bv victim .zero
              wg := wg', wv := wv' }
          traces :=
            { eBg := setB32 tr.eBg victim .zero
              eBv := setB32 tr.eBv victim .zero
              eWg := eWg', eWv := eWv'
              vBg := setB32 tr.vBg victim .zero
              vBv := setB32 tr.vBv victim .zero
              vWg := vWg', vWv := vWv' }
          dyn :=
            { hCur := setB32 rec.dyn.hCur victim .zero
              hPrev := setB32 rec.dyn.hPrev victim .zero
              hMean := setB32 rec.dyn.hMean victim .zero
              hVar := setB32 rec.dyn.hVar victim .zero
              recUtil := setB32 rec.dyn.recUtil victim .zero
              recAge := setNat rec.dyn.recAge victim 0 }
          wiring :=
            { wr with
              slotUtil := su', slotAge := sa',
              recResetCnt := setU32 wr.recResetCnt victim rcnt } }

@[expose, noinline] def reloadRecAdaptSlotsCosted (cfg : Config) (victim : Nat)
    (rec : RecState) (prop : ProposerState) : CostedWith CsluSite RecState :=
  let kIn := cfg.sparseFanIn
  let nAdapt := min kIn cfg.adaptSlots
  let base := victim * kIn
  CostedWith.bind
    (foldNatCosted nAdapt rec.wiring.inIdx fun idxArr k =>
      CostedWith.bind
        (proposerTopMissingCosted prop idxArr base kIn cfg.proposer.resetMinProposalScore)
        fun cand? =>
          match cand? with
          | none => CostedWith.op .scalarOp idxArr
          | some ch => CostedWith.op .gtReplace (setNat idxArr (base + k) ch))
    fun idxArr' =>
      CostedWith.op .gtReplace { rec with wiring := { rec.wiring with inIdx := idxArr' } }

@[expose, noinline] def recResetUnitCosted (ops : CsluOps) (cfg : Config)
    (actCount victim : Nat) (baseSeed : UInt64) (wBias : Array Binary32)
    (memHd : MemReadout) (rec : RecState) (prop : ProposerState) :
    CostedWith CsluSite (Array Binary32 × MemReadout × RecState) :=
  let rcnt := getU32 rec.wiring.recResetCnt victim + 1
  let urRng := Acorn.Rng.Xoshiro256.seed
    (baseSeed ^^^ (0x5162738495a6b7c8 : UInt64) ^^^ (victim.toUInt64 <<< 32) ^^^ rcnt.toUInt64)
  let hMeanV := getB32 rec.dyn.hMean victim
  CostedWith.bind (resetRecUnitReadoutCosted ops cfg actCount victim hMeanV urRng wBias memHd)
    fun (wb', mh') =>
      CostedWith.bind (resetRecUnitWeightsCosted cfg victim rec rcnt) fun rec1 =>
        CostedWith.bind (reloadRecAdaptSlotsCosted cfg victim rec1 prop) fun rec2 =>
          CostedWith.op .gtReplace (wb', mh', rec2)

end Acorn.Cslu
