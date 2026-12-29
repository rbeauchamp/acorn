module

public import AcornPrimitives.Or3Core
public import AcornPrimitives.Or2Alloc

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

structure PolicyPiCounts where
  nLegal : Nat
  nTied : Nat

structure EvtArrays where
  evtO : Array Binary64
  evtE : Array Binary64
  evtGen : Array UInt32

structure TiltSumAcc where
  sumUn : Binary64
  unPa : Binary64

structure EvtUpdateOut where
  evtO : Array Binary64
  evtE : Array Binary64
  evtGen : Array UInt32
  evalEvt : UInt64
  evtL : Binary64

structure Rule2Out where
  trTag : Array UInt32
  trGen : Array UInt32
  trPred : Array UInt64
  trLru : Array UInt64
  naTag : Array UInt32
  naGen : Array UInt32
  naPred : Array UInt64
  naLru : Array UInt64
  eval1 : UInt64
  zs : ZStats
  trHit : Bool
  revDetChg : Bool

structure AutArrays where
  autChg : Array UInt16
  autPTries : Array UInt16
  autQRev : Array UInt16
  autRTries : Array UInt16
  autAdm : Array UInt8
  autGen : Array UInt32

structure PrevTokScratch where
  prevPresent : Array Bool
  prevTokVal : Array UInt64

structure StateChanLoopAcc where
  disc : Or3DiscoverState
  scratch : PrevTokScratch

structure CtrlRebuildAcc where
  ctrl : Array Or3CtrlChan
  ctrlChans : Array UInt16
  newHash : UInt64
  aut : AutArrays

@[expose] def updateAutEma (val cnt : UInt16) (obs : Bool) (shift : Nat) : UInt16 × UInt16 :=
  let cnt' : UInt16 := if cnt < 65535 then cnt + 1 else 65535
  let nEffMax : Nat := (2 <<< shift) - 1
  let target : Nat := if obs then autEmaOne.toNat else 0
  let cur : Nat := val.toNat
  let nxt : Nat :=
    if cnt'.toNat ≤ nEffMax then
      if cur ≤ target then cur + (target - cur) / cnt'.toNat
      else cur - (cur - target) / cnt'.toNat
    else
      let mult : Nat := (1 <<< shift) - 1
      let halfRound : Nat := if 0 < shift then 1 <<< (shift - 1) else 0
      (cur * mult + target + halfRound) >>> shift
  ((min nxt autEmaOne.toNat).toUInt16, cnt')

@[expose] def passesHoeffdingHalf (val cnt : UInt16) (minEval nEffMax : Nat)
    (tauSqScaled64 : Binary64) : Bool :=
  if cnt.toNat < minEval || val ≤ autEmaHalf then false
  else
    let diff : UInt64 := (2 * val.toNat - autEmaOne.toNat).toUInt64
    let nEff : UInt64 := (min cnt.toNat nEffMax).toUInt64
    let lhs64 := Binary64.ofUInt64 (diff * diff * nEff)
    tauSqScaled64.less lhs64

@[expose, noinline] def resetAutSlotCosted (actCount slot : Nat) (cGen : UInt32)
    (aut : AutArrays) : CostedWith Or3Site AutArrays :=
  let { autChg, autPTries, autQRev, autRTries, autAdm, autGen } := aut
  let autGen' := setU32 autGen slot cGen
  let aBase := slot * actCount
  or3FoldNatCosted actCount
    (AutArrays.mk autChg autPTries autQRev autRTries autAdm autGen') fun acc a =>
      let { autChg := chg, autPTries := pt, autQRev := qr,
            autRTries := rt, autAdm := adm, autGen := gen } := acc
      let idx := aBase + a
      CostedWith.op .discoverUpdate
        { autChg := setU16 chg idx 0
          autPTries := setU16 pt idx 0
          autQRev := setU16 qr idx 0
          autRTries := setU16 rt idx 0
          autAdm := setU8 adm idx 0
          autGen := gen }

@[expose, noinline] def evalAutChanCosted (actCount aBase nEffMax : Nat)
    (tauSqScaled64 : Binary64)
    (autChg autPTries autQRev autRTries : Array UInt16)
    (autAdm : Array UInt8) : CostedWith Or3Site (Array UInt8 × Bool) :=
  or3FoldNatCosted actCount (autAdm, false) fun acc a =>
    let (adm, autActive) := acc
    let sa := aBase + a
    let chg := getU16 autChg sa
    let pT := getU16 autPTries sa
    let qR := getU16 autQRev sa
    let rT := getU16 autRTries sa
    let strictPass :=
      passesHoeffdingHalf chg pT or3MinEvalSeen nEffMax tauSqScaled64 &&
      passesHoeffdingHalf qR rT or3MinEvalSeen nEffMax tauSqScaled64
    let holdPass :=
      (getU8 adm sa != 0) &&
      decide (or3MinEvalSeen ≤ pT.toNat) && decide (autEmaHalf < chg) &&
      decide (or3MinEvalSeen ≤ rT.toNat) && decide (autEmaHalf < qR)
    let passA := strictPass || holdPass
    let adm' := setU8 adm sa (if passA then 1 else 0)
    CostedWith.op .ctrlRebuild (adm', autActive || passA)

@[expose, noinline] def clearAutAdmSlotCosted (actCount aBase : Nat)
    (autAdm : Array UInt8) : CostedWith Or3Site (Array UInt8 × Bool) :=
  or3FoldNatCosted actCount (autAdm, false) fun acc a =>
    let (adm, _) := acc
    CostedWith.op .ctrlRebuild (setU8 adm (aBase + a) 0, false)

@[expose] def or3FindLegalRecCosted {n : Nat} (allowed : Vector Bool n) :
    Nat → Nat → CostedWith Or3Site (Option (Fin n))
  | 0, _ => CostedWith.op .read none
  | rem + 1, i =>
    CostedWith.charge .visit <|
      if h : i < n then
        if allowed[i] = true then CostedWith.op .read (some ⟨i, h⟩)
        else or3FindLegalRecCosted allowed rem (i + 1)
      else CostedWith.op .read none

@[expose, noinline] def or3FirstLegalCosted {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    CostedWith Or3Site (Fin maxActions.word.toNat) :=
  CostedWith.bind (or3FindLegalRecCosted mask.allowed maxActions.word.toNat 0) fun found =>
    match found with
    | some a => CostedWith.op .policyPi a
    | none => CostedWith.op .policyPi ⟨0, maxActions.positive⟩

@[expose, noinline] def policyPiQMaxCosted {maxActions : Word.Count}
    (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions) (firstLegal : Nat) :
    CostedWith Or3Site Binary32 :=
  let n := maxActions.word.toNat
  or3FoldNatCosted n (getB32 qVals firstLegal) fun best i =>
    let next :=
      if h : i < n then
        if mask.allowed[i]'h = true then
          let q := getB32 qVals i
          if best.less q then q else best
        else best
      else best
    CostedWith.op .policyPi next

@[expose, noinline] def policyPiCountsCosted {maxActions : Word.Count}
    (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions) (qMax : Binary32) :
    CostedWith Or3Site PolicyPiCounts :=
  let n := maxActions.word.toNat
  or3FoldNatCosted n (PolicyPiCounts.mk 0 0) fun acc i =>
    let next :=
      if h : i < n then
        if mask.allowed[i]'h = true then
          let tied := or3SelectTie32 (getB32 qVals i) qMax
          { nLegal := acc.nLegal + 1, nTied := if tied then acc.nTied + 1 else acc.nTied }
        else acc
      else acc
    CostedWith.op .policyPi next

@[expose, noinline] def recordPolicyPiCosted {maxActions : Word.Count}
    (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions) :
    CostedWith Or3Site (Array Binary64) :=
  let n := maxActions.word.toNat
  CostedWith.bind (or3FirstLegalCosted mask) fun firstLegal =>
    CostedWith.bind (policyPiQMaxCosted qVals mask firstLegal.val) fun qMax =>
      CostedWith.bind (policyPiCountsCosted qVals mask qMax) fun counts =>
        let eps64 := or2Widen (or2Admit32 or3Epsilon)
        let omEps64 := or2Sub64 PortableTrig.one64 eps64
        let pExp :=
          if 0 < counts.nLegal then or2Div64 eps64 (Binary64.ofUInt64 counts.nLegal.toUInt64)
          else PortableTrig.zero64
        let pGrd :=
          if 0 < counts.nTied then or2Div64 omEps64 (Binary64.ofUInt64 counts.nTied.toUInt64)
          else PortableTrig.zero64
        let pTied := or2AdmitNonneg64 (or2Add64 pExp pGrd)
        let pExpSafe := or2AdmitNonneg64 pExp
        or3FoldNatCosted n (Array.mkEmpty n) fun out i =>
          let v :=
            if h : i < n then
              if mask.allowed[i]'h = true then
                if or3SelectTie32 (getB32 qVals i) qMax then pTied else pExpSafe
              else PortableTrig.zero64
            else PortableTrig.zero64
          CostedWith.op .policyPi (out.push v)

structure FourWayScan where
  hit : Bool
  hitWay : Nat
  victim : Nat
  minLru : UInt64

@[expose, noinline] def or3Lookup4Way (tagArr genArr : Array UInt32) (lruArr : Array UInt64)
    (baseCell : Nat) (cGen tag : UInt32) : ChanCellHitRes :=
  let step (acc : FourWayScan) (w : Nat) : FourWayScan :=
    if acc.hit then acc
    else
      let idx := baseCell + w
      let g := getU32 genArr idx
      if g == cGen && getU32 tagArr idx == tag then
        { acc with hit := true, hitWay := w }
      else
        let lu := if g == cGen then getU64 lruArr idx else 0
        if lu < acc.minLru then { acc with victim := w, minLru := lu } else acc
  let s0 : FourWayScan := ⟨false, 0, 0, or2U64Max⟩
  let r := step (step (step (step s0 0) 1) 2) 3
  if r.hit then ⟨true, r.hitWay⟩ else ⟨false, r.victim⟩

@[expose, noinline] def resetSlotEvtCosted (actCount aBase : Nat) (cGen : UInt32)
    (evtO evtE : Array Binary64) (evtGen : Array UInt32) : CostedWith Or3Site EvtArrays :=
  or3FoldNatCosted actCount (EvtArrays.mk evtO evtE evtGen) fun acc a =>
    let { evtO := eo, evtE := ee, evtGen := eg } := acc
    let idx := aBase + a
    CostedWith.op .discoverUpdate
      { evtO := setB64 eo idx PortableTrig.zero64
        evtE := setB64 ee idx PortableTrig.zero64
        evtGen := setU32 eg idx cGen }

@[expose, noinline] def computeTiltSumsCosted (actCount aBase pa : Nat) (epsPrior64 : Binary64)
    (evtO evtE prevPolicyPi : Array Binary64) : CostedWith Or3Site TiltSumAcc :=
  or3FoldNatCosted actCount (TiltSumAcc.mk PortableTrig.zero64 PortableTrig.zero64) fun acc a =>
    let idx := aBase + a
    let num := or2Add64 (getB64 evtO idx) epsPrior64
    let den := or2Add64 (getB64 evtE idx) epsPrior64
    let wa := or2Div64 num den
    let ua := or2Mul64 wa (getB64 prevPolicyPi a)
    let sumUn' := or2Add64 acc.sumUn ua
    let unPa' := if a == pa then ua else acc.unPa
    CostedWith.op .discoverUpdate { sumUn := sumUn', unPa := unPa' }

@[expose, noinline] def updateSlotEvtCountsCosted (actCount aBase pa : Nat) (om64 : Binary64)
    (evtO evtE prevPolicyPi : Array Binary64) (evtGen : Array UInt32) :
    CostedWith Or3Site EvtArrays :=
  or3FoldNatCosted actCount (EvtArrays.mk evtO evtE evtGen) fun acc a =>
    let { evtO := eo, evtE := ee, evtGen := eg } := acc
    let idx := aBase + a
    let incO := if a == pa then PortableTrig.one64 else PortableTrig.zero64
    let o' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 (getB64 eo idx)) incO)
    let e' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 (getB64 ee idx)) (getB64 prevPolicyPi a))
    CostedWith.op .discoverUpdate { evtO := setB64 eo idx o', evtE := setB64 ee idx e', evtGen := eg }

structure Rule2Ctx where
  slot : Nat
  pa : Nat
  cGen : UInt32
  vPrev : UInt64
  vCur : UInt64
  stepIdx : UInt64
  changed : Bool
  lu64 : Binary64
  om64 : Binary64

structure Rule2Tables where
  trTag : Array UInt32
  trGen : Array UInt32
  trPred : Array UInt64
  trLru : Array UInt64
  naTag : Array UInt32
  naGen : Array UInt32
  naPred : Array UInt64
  naLru : Array UInt64

@[expose, noinline] def updateSlotEvtCosted (actCount slot pa : Nat) (cGen : UInt32)
    (om64 : Binary64) (evalEvt : UInt64) (evtL : Binary64)
    (ev : EvtArrays) (prevPolicyPi : Array Binary64) :
    CostedWith Or3Site EvtUpdateOut :=
  CostedWith.ite (decide (cMax ≤ slot) || decide (actCount ≤ pa))
    (fun _ =>
      CostedWith.op .discoverUpdate
        { evtO := ev.evtO, evtE := ev.evtE, evtGen := ev.evtGen,
          evalEvt := evalEvt, evtL := evtL })
    (fun _ =>
      let aBase := slot * actCount
      CostedWith.bind
        (CostedWith.ite (getU32 ev.evtGen aBase != cGen)
          (fun _ => resetSlotEvtCosted actCount aBase cGen ev.evtO ev.evtE ev.evtGen)
          (fun _ => CostedWith.op .discoverUpdate ev))
        fun ev1 =>
          let piPa := getB64 prevPolicyPi pa
          CostedWith.bind
            (CostedWith.ite (or3S1Min64.less piPa)
              (fun _ =>
                let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
                CostedWith.bind
                  (computeTiltSumsCosted actCount aBase pa epsPrior64 ev1.evtO ev1.evtE prevPolicyPi)
                  fun ts =>
                    if isFiniteBits64 ts.sumUn.bits && isFiniteBits64 ts.unPa.bits &&
                        or3S1Min64.less ts.sumUn && or3S1Min64.less ts.unPa then
                      let qTiltPa := or2Div64 ts.unPa ts.sumUn
                      if isFiniteBits64 qTiltPa.bits && PortableTrig.zero64.less qTiltPa then
                        let gEvt := or2Sub64 (PortableTrig.lnWide64 qTiltPa) (PortableTrig.lnWide64 piPa)
                        let evtL' := or2Admit64 (or2Add64 (or2Mul64 om64 evtL) gEvt)
                        CostedWith.op .discoverUpdate (satIncU64 evalEvt, evtL')
                      else
                        CostedWith.op .discoverUpdate (evalEvt, evtL)
                    else
                      CostedWith.op .discoverUpdate (evalEvt, evtL))
              (fun _ => CostedWith.op .discoverUpdate (evalEvt, evtL)))
            fun (evalEvt', evtL') =>
              CostedWith.bind
                (updateSlotEvtCountsCosted actCount aBase pa om64 ev1.evtO ev1.evtE prevPolicyPi ev1.evtGen)
                fun ev2 =>
                  CostedWith.op .discoverUpdate
                    { evtO := ev2.evtO
                      evtE := ev2.evtE
                      evtGen := ev2.evtGen
                      evalEvt := evalEvt'
                      evtL := evtL' })

@[expose, noinline] def updateSlotRule2 (ctx : Rule2Ctx) (c : Or3CtrlChan)
    (tbl : Rule2Tables) : Rule2Out :=
  let { trTag, trGen, trPred, trLru, naTag, naGen, naPred, naLru } := tbl
  let hNa := naCellHash ctx.vPrev
  let naSet := (hNa &&& (noActSets - 1).toUInt64).toNat
  let naT := (hNa >>> 32).toUInt32
  let naBase := (ctx.slot * noActSets + naSet) * noActWays
  let naRes := or3Lookup4Way naTag naGen naLru naBase ctx.cGen naT
  let naIdx := naBase + naRes.way
  let hitNoAct := (!ctx.changed) || (naRes.hit && getU64 naPred naIdx == ctx.vCur)
  let naTag' := setU32 naTag naIdx naT
  let naGen' := setU32 naGen naIdx ctx.cGen
  let naPred' := setU64 naPred naIdx ctx.vCur
  let naLru' := setU64 naLru naIdx ctx.stepIdx
  let hTr := trCellHash ctx.vPrev ctx.pa
  let trSet := (hTr &&& (ctrlSets - 1).toUInt64).toNat
  let trT := (hTr >>> 32).toUInt32
  let trBase := (ctx.slot * ctrlSets + trSet) * ctrlWays
  let trRes := lookup2WayCell trTag trGen trLru trBase ctx.cGen trT
  let trIdx := trBase + trRes.way
  let trPredHit := getU64 trPred trIdx == ctx.vCur
  let revDetChg := ctx.changed && trRes.hit && trPredHit
  let g1 :=
    if trRes.hit then
      or2Sub64 (if trPredHit then PortableTrig.one64 else PortableTrig.zero64)
        (if hitNoAct then PortableTrig.one64 else PortableTrig.zero64)
    else PortableTrig.zero64
  let eval1' := if trRes.hit then satIncU64 c.eval1 else c.eval1
  let trTag' := setU32 trTag trIdx trT
  let trGen' := setU32 trGen trIdx ctx.cGen
  let trPred' := setU64 trPred trIdx ctx.vCur
  let trLru' := setU64 trLru trIdx ctx.stepIdx
  let zs := updateZStats g1 ctx.lu64 ctx.om64 ⟨c.m1, c.s21, c.s11, c.w21, c.z1⟩ eval1'
  { trTag := trTag', trGen := trGen', trPred := trPred', trLru := trLru',
    naTag := naTag', naGen := naGen', naPred := naPred', naLru := naLru',
    eval1 := eval1', zs := zs, trHit := trRes.hit, revDetChg := revDetChg }

@[expose, noinline] def updateAutChanArrays (actCount slot pa : Nat)
    (changed trHit revDetChg : Bool) (aut : AutArrays) : AutArrays :=
  let { autChg := chg1, autPTries := pt1, autQRev := qr1,
        autRTries := rt1, autAdm := adm1, autGen := gen1 } := aut
  let sa := slot * actCount + pa
  let pUpd := updateAutEma (getU16 chg1 sa) (getU16 pt1 sa) changed autEmaShift
  let chg2 := setU16 chg1 sa pUpd.1
  let pt2 := setU16 pt1 sa pUpd.2
  if trHit then
    let rUpd := updateAutEma (getU16 qr1 sa) (getU16 rt1 sa) revDetChg autEmaShift
    ⟨chg2, pt2, setU16 qr1 sa rUpd.1, setU16 rt1 sa rUpd.2, adm1, gen1⟩
  else
    ⟨chg2, pt2, qr1, rt1, adm1, gen1⟩

@[expose, noinline] def updateOneStateChanCosted (cfg : Or3Config) (or2Chans : Array Or2ChanInfo)
    (stepIdx : UInt64) (pa : Nat) (lu64 om64 : Binary64) (acc : StateChanLoopAcc)
    (ct : Or2PrevTok) : CostedWith Or3Site StateChanLoopAcc :=
  let slot := ct.slot.toNat
  let oc := getChan or2Chans slot
  let skip := decide (cMax ≤ slot) || decide (cfg.actCount ≤ pa) ||
    !getBool acc.scratch.prevPresent slot || !oc.valid || oc.gen == 0
  CostedWith.ite skip
    (fun _ => CostedWith.op .discoverUpdate acc)
    (fun _ =>
      let { disc, scratch } := acc
      let { prevPresent, prevTokVal } := scratch
      let prevPresent' := setBool prevPresent slot false
      let vPrev := getU64 prevTokVal slot
      let vCur := ct.val
      let cGen := oc.gen
      let { ctrl, evtO, evtE, evtGen, prevPolicyPi,
            trTag, trGen, trPred, trLru, naTag, naGen, naPred, naLru,
            ctrlChans, activeSetHash,
            everOverflowed, autChg, autPTries, autQRev, autRTries, autAdm, autGen } := disc
      let c0 := getCtrlChan ctrl slot
      let needReset := c0.gen != cGen
      CostedWith.ite needReset
        (fun _ =>
          CostedWith.bind
            (resetSlotEvtCosted cfg.actCount (slot * cfg.actCount) cGen evtO evtE evtGen)
            fun evR =>
              CostedWith.bind
                (resetAutSlotCosted cfg.actCount slot cGen
                  ⟨autChg, autPTries, autQRev, autRTries, autAdm, autGen⟩)
                fun autR =>
                  CostedWith.op .discoverUpdate
                    { disc :=
                        { ctrl := setCtrlChan ctrl slot { Or3CtrlChan.empty with gen := cGen }
                          evtO := evR.evtO
                          evtE := evR.evtE
                          evtGen := evR.evtGen
                          prevPolicyPi := prevPolicyPi
                          trTag := trTag, trGen := trGen, trPred := trPred, trLru := trLru
                          naTag := naTag, naGen := naGen, naPred := naPred, naLru := naLru
                          ctrlChans := ctrlChans
                          activeSetHash := activeSetHash
                          everOverflowed := everOverflowed
                          autChg := autR.autChg
                          autPTries := autR.autPTries
                          autQRev := autR.autQRev
                          autRTries := autR.autRTries
                          autAdm := autR.autAdm
                          autGen := autR.autGen }
                      scratch := { prevPresent := prevPresent', prevTokVal := prevTokVal } })
        (fun _ =>
          let needAutReset := getU32 autGen slot != cGen
          let aut0 := AutArrays.mk autChg autPTries autQRev autRTries autAdm autGen
          CostedWith.bind
            (CostedWith.ite needAutReset
              (fun _ => resetAutSlotCosted cfg.actCount slot cGen aut0)
              (fun _ => CostedWith.op .discoverUpdate aut0))
            fun aut1 =>
              let ev1 := EvtArrays.mk evtO evtE evtGen
              let changed := vCur != vPrev
              let stayed := if changed then PortableTrig.zero64 else PortableTrig.one64
              let stayM' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 c0.stayM) (or2Mul64 lu64 stayed))
              let stayS1' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 c0.stayS1) lu64)
              let staySeen' := satIncU64 c0.staySeen
              CostedWith.bind
                (CostedWith.ite changed
                  (fun _ =>
                    updateSlotEvtCosted cfg.actCount slot pa cGen om64 c0.evalEvt c0.evtL
                      ev1 prevPolicyPi)
                  (fun _ =>
                    CostedWith.op .discoverUpdate
                      { evtO := ev1.evtO, evtE := ev1.evtE, evtGen := ev1.evtGen,
                        evalEvt := c0.evalEvt, evtL := c0.evtL }))
                fun evOut =>
                  let r2 := updateSlotRule2
                    ⟨slot, pa, cGen, vPrev, vCur, stepIdx, changed, lu64, om64⟩ c0
                    ⟨trTag, trGen, trPred, trLru, naTag, naGen, naPred, naLru⟩
                  let aut2 := updateAutChanArrays cfg.actCount slot pa changed r2.trHit r2.revDetChg aut1
                  let c2 : Or3CtrlChan :=
                    { c0 with
                      staySeen := staySeen'
                      stayM := stayM'
                      stayS1 := stayS1'
                      evalEvt := evOut.evalEvt
                      evtL := evOut.evtL
                      eval1 := r2.eval1
                      m1 := r2.zs.m
                      s21 := r2.zs.s2
                      s11 := r2.zs.s1
                      w21 := r2.zs.w2
                      z1 := r2.zs.z }
                  CostedWith.op .discoverUpdate
                    { disc :=
                        { ctrl := setCtrlChan ctrl slot c2
                          evtO := evOut.evtO
                          evtE := evOut.evtE
                          evtGen := evOut.evtGen
                          prevPolicyPi := prevPolicyPi
                          trTag := r2.trTag, trGen := r2.trGen, trPred := r2.trPred, trLru := r2.trLru
                          naTag := r2.naTag, naGen := r2.naGen, naPred := r2.naPred, naLru := r2.naLru
                          ctrlChans := ctrlChans
                          activeSetHash := activeSetHash
                          everOverflowed := everOverflowed
                          autChg := aut2.autChg
                          autPTries := aut2.autPTries
                          autQRev := aut2.autQRev
                          autRTries := aut2.autRTries
                          autAdm := aut2.autAdm
                          autGen := aut2.autGen }
                      scratch := { prevPresent := prevPresent', prevTokVal := prevTokVal } }))

@[expose, noinline] def buildPrevTokScratchCosted (prevToks : Array Or2PrevTok) :
    CostedWith Or3Site PrevTokScratch :=
  CostedWith.bind (or3ReplicateArrayCosted cMax false) fun pres =>
    CostedWith.bind (or3ReplicateArrayCosted cMax (0 : UInt64)) fun vals =>
      or3FoldNatCosted prevToks.size (PrevTokScratch.mk pres vals) fun acc k =>
        let pt := getTok prevToks k
        let sl := pt.slot.toNat
        let next :=
          if sl < cMax then
            { prevPresent := setBool acc.prevPresent sl true
              prevTokVal := setU64 acc.prevTokVal sl pt.val }
          else acc
        CostedWith.op .discoverUpdate next

@[expose, noinline] def updateCtrlChanFlags (c : Or3CtrlChan)
    (tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 : Binary64) : Or3CtrlChan :=
  let persistent' :=
    if or3MinEvalSeen ≤ c.staySeen.toNat && or3S1Min64.less c.stayS1 then
      let stayHat := or2Div64 c.stayM c.stayS1
      if !c.persistent then stayHi64.less stayHat else stayLo64.less stayHat
    else c.persistent
  let passEvt := tauSq64.less c.evtL
  let failEvt := !PortableTrig.zero64.less c.evtL
  let actEvtCtrl' :=
    if !c.actEvtCtrl then passEvt
    else !(failEvt || !persistent')
  let pass1 := decide (or3MinEvalSeen ≤ c.eval1.toNat) && tauCh64.less c.z1
  let hold1 := decide (or3MinEvalSeen ≤ c.eval1.toNat) && halfTau64.less c.z1
  let fastCtrl' := if !c.fastCtrl then pass1 else hold1
  let inState' := (persistent' && actEvtCtrl') || fastCtrl'
  { c with persistent := persistent', actEvtCtrl := actEvtCtrl',
           fastCtrl := fastCtrl', inState := inState' }

@[expose, noinline] def rebuildCtrlChansCosted (actCount : Nat)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (disc : Or3DiscoverState) : CostedWith Or3Site (Or3DiscoverState × Bool) :=
  let nBound := min cMax or2NChans.toNat
  let tauCh64 := bonferroniThreshold64 (2 * max 2 nBound)
  let tauSq64 := or2Mul64 tauCh64 tauCh64
  let halfTau64 := or2Mul64 (or2Widen or3ItoKappa) tauCh64
  let stayHi64 := or2Widen or3DetThresh
  let stayLo64 := or2Widen or3EvtEps
  let tauSqScaled64 := or2Mul64 tauSq64 autScale30
  let { ctrl, evtO, evtE, evtGen, prevPolicyPi,
        trTag, trGen, trPred, trLru, naTag, naGen, naPred, naLru,
        ctrlChans := _, activeSetHash,
        everOverflowed, autChg, autPTries, autQRev, autRTries, autAdm, autGen } := disc
  let initAut : AutArrays := ⟨autChg, autPTries, autQRev, autRTries, autAdm, autGen⟩
  let init : CtrlRebuildAcc := ⟨ctrl, Array.mkEmpty nBound, 0, initAut⟩
  CostedWith.bind
    (or3FoldNatCosted nBound init fun acc s =>
      let { ctrl := curCtrl, ctrlChans := curList, newHash := curHash, aut := curAut } := acc
      let oc := getChan or2Chans s
      let c := getCtrlChan curCtrl s
      CostedWith.ite (!oc.valid || oc.gen == 0)
        (fun _ =>
          CostedWith.op .ctrlRebuild
            { ctrl := setCtrlChan curCtrl s { c with inState := false }
              ctrlChans := curList
              newHash := curHash
              aut := curAut })
        (fun _ =>
          CostedWith.ite (c.gen != oc.gen)
            (fun _ =>
              CostedWith.bind (resetAutSlotCosted actCount s oc.gen curAut) fun autR =>
                CostedWith.op .ctrlRebuild
                  { ctrl := setCtrlChan curCtrl s { Or3CtrlChan.empty with gen := oc.gen }
                    ctrlChans := curList
                    newHash := curHash
                    aut := autR })
            (fun _ =>
              let c' := updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64
              let ctrl' := setCtrlChan curCtrl s c'
              CostedWith.ite everOverflowed
                (fun _ =>
                  let { autChg := chg, autPTries := pt, autQRev := qr,
                        autRTries := rt, autAdm := adm, autGen := gen } := curAut
                  let aBase := s * actCount
                  CostedWith.bind
                    (CostedWith.ite c'.inState
                      (fun _ => evalAutChanCosted actCount aBase autNEffMax tauSqScaled64 chg pt qr rt adm)
                      (fun _ => clearAutAdmSlotCosted actCount aBase adm))
                    fun autEval =>
                      let (adm', autActive) := autEval
                      let inGraph := c'.inState && autActive
                      let list' := if inGraph then curList.push s.toUInt16 else curList
                      let hash' := if inGraph then curHash ^^^ ctrlChanHashPart oc.chId else curHash
                      CostedWith.op .ctrlRebuild
                        { ctrl := ctrl'
                          ctrlChans := list'
                          newHash := hash'
                          aut := ⟨chg, pt, qr, rt, adm', gen⟩ })
                (fun _ =>
                  let list' := if c'.inState then curList.push s.toUInt16 else curList
                  let hash' := if c'.inState then curHash ^^^ ctrlChanHashPart oc.chId else curHash
                  CostedWith.op .ctrlRebuild
                    { ctrl := ctrl'
                      ctrlChans := list'
                      newHash := hash'
                      aut := curAut }))))
    fun res =>
      let hashChanged := res.newHash != activeSetHash
      CostedWith.op .ctrlRebuild
        ({ ctrl := res.ctrl
           evtO := evtO, evtE := evtE, evtGen := evtGen, prevPolicyPi := prevPolicyPi
           trTag := trTag, trGen := trGen, trPred := trPred, trLru := trLru
           naTag := naTag, naGen := naGen, naPred := naPred, naLru := naLru
           ctrlChans := res.ctrlChans
           activeSetHash := res.newHash
           everOverflowed := everOverflowed
           autChg := res.aut.autChg
           autPTries := res.aut.autPTries
           autQRev := res.aut.autQRev
           autRTries := res.aut.autRTries
           autAdm := res.aut.autAdm
           autGen := res.aut.autGen },
         hashChanged)

@[expose, noinline] def updateStateChannelsCosted (cfg : Or3Config)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (disc : Or3DiscoverState) : CostedWith Or3Site (Or3DiscoverState × Bool) :=
  CostedWith.ite (prevToks.isEmpty || curToks.isEmpty || decide (cfg.actCount ≤ pa))
    (fun _ => CostedWith.op .discoverUpdate (disc, false))
    (fun _ =>
      let lu64 := or2Widen (or2AdmitNonneg32 cfg.lambdaU)
      let om64 := or2Sub64 PortableTrig.one64 lu64
      CostedWith.bind (buildPrevTokScratchCosted prevToks) fun scratch =>
        CostedWith.bind
          (or3FoldNatCosted curToks.size (StateChanLoopAcc.mk disc scratch) fun acc k =>
            updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 acc (getTok curToks k))
          fun res => rebuildCtrlChansCosted cfg.actCount or2Chans or2NChans res.disc)

@[expose, noinline] def computeStateKeyCosted (or2Chans : Array Or2ChanInfo)
    (ctrl : Array Or3CtrlChan) (curPresent : Array Bool) (curSlotVal : Array UInt64)
    (ctrlChans : Array UInt16) (activeSetHash : UInt64) : CostedWith Or3Site UInt64 :=
  let initH : UInt64 := 0x517cc1b727220a95 ^^^ activeSetHash
  CostedWith.bind
    (or3FoldNatCosted ctrlChans.size initH fun h k =>
      let s := (getU16 ctrlChans k).toNat
      let oc := getChan or2Chans s
      let cc := getCtrlChan ctrl s
      let h' :=
        if s < cMax && getBool curPresent s && oc.valid && cc.inState && cc.gen == oc.gen then
          h ^^^ stateKeyChanPart oc.chId (getU64 curSlotVal s)
        else h
      CostedWith.op .stateKey h')
    fun hFinal => CostedWith.op .stateKey (Acorn.Rng.mix64 hFinal)

end Acorn.Or3
