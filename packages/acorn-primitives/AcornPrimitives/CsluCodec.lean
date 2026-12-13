module

public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornPrimitives.CompactTrunk
public import AcornPrimitives.DiagonalRtu
public import AcornPrimitives.R2A2CapCodec
public import AcornPrimitives.CsluStep

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

@[expose] def csluMemSlots : Nat := 256
@[expose] def csluTopChans : Nat := 32
@[expose] def csluTopVar : Nat := 16
@[expose] def csluStepCountCap : Nat := 326000
@[expose] def csluStepPeriod : Nat := 320000
@[expose] def csluRecAgeCap : Nat := 6001
@[expose] def csluSlotAgeCap : Nat := 513
@[expose] def csluActSeenCap : Nat := 17
@[expose] def csluVarSeenCap : Nat := 65
@[expose] def csluTopVarCountCap : Nat := 17
@[expose] def csluObsIdxCap : Nat := 64
@[expose] def csluVarChanCap : Nat := 65

@[expose] def satStepCount (n : Nat) : Fin csluStepCountCap :=
  ⟨if n < 6000 then n else 6000 + (n - 6000) % csluStepPeriod, by
    unfold csluStepCountCap csluStepPeriod
    split <;> omega⟩

@[expose] def satRecAge (n : Nat) : Fin csluRecAgeCap :=
  ⟨min 6000 n, by unfold csluRecAgeCap; omega⟩

@[expose] def satSlotAge (n : Nat) : Fin csluSlotAgeCap :=
  ⟨min 512 n, by unfold csluSlotAgeCap; omega⟩

@[expose] def satActSeen (n : Nat) : Fin csluActSeenCap :=
  ⟨min 16 n, by unfold csluActSeenCap; omega⟩

@[expose] def satVarSeen (n : Nat) : Fin csluVarSeenCap :=
  ⟨min 64 n, by unfold csluVarSeenCap; omega⟩

@[expose] def satTopVarCount (n : Nat) : Fin csluTopVarCountCap :=
  ⟨min 16 n, by unfold csluTopVarCountCap; omega⟩

theorem satStepCount_self (x : Fin csluStepCountCap) : satStepCount x.val = x := by
  apply Fin.ext
  have hx : x.val < 326000 := x.isLt
  unfold satStepCount csluStepPeriod
  dsimp only
  split
  · rfl
  · omega

theorem satStepCount_idemp (n : Nat) : satStepCount (satStepCount n).val = satStepCount n :=
  satStepCount_self (satStepCount n)

theorem satStepCount_succ_congr {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    satStepCount (n1 + 1) = satStepCount (n2 + 1) := by
  have hv := congrArg Fin.val h
  apply Fin.ext
  unfold satStepCount csluStepPeriod at hv ⊢
  dsimp only at hv ⊢
  by_cases h1 : n1 < 6000 <;> by_cases h2 : n2 < 6000
  · simp only [h1, h2, ↓reduceIte] at hv
    subst hv
    rfl
  · simp only [h1, h2, ↓reduceIte] at hv
    omega
  · simp only [h1, h2, ↓reduceIte] at hv
    omega
  · simp only [h1, h2, ↓reduceIte] at hv
    have h1' : ¬ (n1 + 1 < 6000) := by omega
    have h2' : ¬ (n2 + 1 < 6000) := by omega
    simp only [h1', h2', ↓reduceIte]
    have hMod : (n1 - 6000) % 320000 = (n2 - 6000) % 320000 := by omega
    have hEq1 : n1 + 1 - 6000 = (n1 - 6000) + 1 := Nat.sub_add_comm (Nat.not_lt.mp h1)
    have hEq2 : n2 + 1 - 6000 = (n2 - 6000) + 1 := Nat.sub_add_comm (Nat.not_lt.mp h2)
    rw [hEq1, hEq2, Nat.add_mod, Nat.add_mod (n2 - 6000), hMod]

theorem satStepCount_ge_400_iff (n : Nat) : 400 ≤ (satStepCount n).val ↔ 400 ≤ n := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satStepCount_ge_512_iff (n : Nat) : 512 ≤ (satStepCount n).val ↔ 512 ≤ n := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satStepCount_ge_6000_iff (n : Nat) : 6000 ≤ (satStepCount n).val ↔ 6000 ≤ n := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satStepCount_mod_128 (n : Nat) : (satStepCount n).val % 128 = n % 128 := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satStepCount_mod_512 (n : Nat) : (satStepCount n).val % 512 = n % 512 := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satStepCount_mod_2500 (n : Nat) : (satStepCount n).val % 2500 = n % 2500 := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satStepCount_batchStart (n : Nat) :
    (((satStepCount n).val / 128) * 4) % 16 = ((n / 128) * 4) % 16 := by
  unfold satStepCount csluStepPeriod; dsimp only; split <;> omega

theorem satRecAge_val (n : Nat) : (satRecAge n).val = min 6000 n := rfl
theorem satSlotAge_val (n : Nat) : (satSlotAge n).val = min 512 n := rfl
theorem satActSeen_val (n : Nat) : (satActSeen n).val = min 16 n := rfl
theorem satVarSeen_val (n : Nat) : (satVarSeen n).val = min 64 n := rfl
theorem satTopVarCount_val (n : Nat) : (satTopVarCount n).val = min 16 n := rfl

@[expose] def csluBgRange : Interval32 where
  lower := defaultBgMin
  upper := defaultBgMax
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def csluBvRange : Interval32 where
  lower := defaultBvBound.negate
  upper := defaultBvBound
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

abbrev CsluMetaSnapshot :=
  UInt64 × (Acorn.CompactTrunk.NonZeroXoshiro ×
    (Fin csluStepCountCap × (Acorn.DiagonalRtu.Finite32 ×
      (Acorn.DiagonalRtu.Finite32 × NonnegFinite32))))

abbrev CrossExtraSnapshot :=
  Vector (Fin csluVarChanCap) csluHalfBank ×
    (Vector Acorn.DiagonalRtu.Finite32 r2a2CapSparseCount ×
      (Vector Bool csluHalfBank × Vector UInt32 csluBankSize))

abbrev MemReadoutSnapshot (actCount : Nat) :=
  ReadoutQuad r2a2CapBetaLinRange (actCount * csluMemUnits)

abbrev RecParamsSnapshot :=
  Vector (Bounded32 csluBgRange) csluMemUnits ×
    (Vector (Bounded32 csluBvRange) csluMemUnits ×
      (Vector Acorn.DiagonalRtu.Finite32 csluMemSlots ×
        Vector Acorn.DiagonalRtu.Finite32 csluMemSlots))

abbrev RecTracesSnapshot :=
  (Vector Acorn.DiagonalRtu.Finite32 csluMemUnits ×
    (Vector Acorn.DiagonalRtu.Finite32 csluMemUnits ×
      (Vector Acorn.DiagonalRtu.Finite32 csluMemSlots ×
        Vector Acorn.DiagonalRtu.Finite32 csluMemSlots))) ×
  (Vector NonnegFinite32 csluMemUnits ×
    (Vector NonnegFinite32 csluMemUnits ×
      (Vector NonnegFinite32 csluMemSlots ×
        Vector NonnegFinite32 csluMemSlots)))

abbrev RecDynSnapshot :=
  (Vector Acorn.DiagonalRtu.Finite32 csluMemUnits ×
    (Vector Acorn.DiagonalRtu.Finite32 csluMemUnits ×
      Vector Acorn.DiagonalRtu.Finite32 csluMemUnits)) ×
  (Vector NonnegFinite32 csluMemUnits ×
    (Vector NonnegFinite32 csluMemUnits ×
      Vector (Fin csluRecAgeCap) csluMemUnits))

abbrev RecWiringSnapshot :=
  Vector (Fin csluObsIdxCap) csluMemSlots ×
    (Vector NonnegFinite32 csluMemSlots ×
      (Vector (Fin csluSlotAgeCap) csluMemSlots ×
        Vector UInt32 csluMemUnits))

abbrev RecSnapshot :=
  (RecParamsSnapshot × RecTracesSnapshot) × (RecDynSnapshot × RecWiringSnapshot)

abbrev ProposerTracesSnapshot (actCount : Nat) :=
  (Vector Acorn.DiagonalRtu.Finite32 csluObsDim ×
    (Vector Acorn.DiagonalRtu.Finite32 csluObsDim ×
      Vector NonnegFinite32 csluObsDim)) ×
  ((Vector Acorn.DiagonalRtu.Finite32 (actCount * csluObsDim) ×
      Vector NonnegFinite32 (actCount * csluObsDim)) ×
    (Vector Acorn.DiagonalRtu.Finite32 (actCount * csluObsDim) ×
      Vector NonnegFinite32 (actCount * csluObsDim)))

abbrev ProposerVarSnapshot :=
  Vector Acorn.DiagonalRtu.Finite32 csluObsDim ×
    (Vector NonnegFinite32 csluObsDim ×
      (Vector NonnegFinite32 csluObsDim ×
        (Vector NonnegFinite32 csluObsDim × Vector NonnegFinite32 csluObsDim)))

abbrev ProposerTdSnapshot (actCount : Nat) :=
  (NonnegFinite32 × (NonnegFinite32 × (NonnegFinite32 × Fin csluVarSeenCap))) ×
    (Vector Acorn.DiagonalRtu.Finite32 actCount ×
      (Vector NonnegFinite32 actCount × Vector (Fin csluActSeenCap) actCount))

abbrev ProposerScoresSnapshot :=
  (Vector NonnegFinite32 csluObsDim ×
    (Vector NonnegFinite32 csluObsDim × Vector NonnegFinite32 csluObsDim)) ×
  (Vector (Fin csluObsIdxCap) csluTopChans ×
    (Vector (Fin csluVarChanCap) csluTopVar × Fin csluTopVarCountCap))

abbrev ProposerSnapshot (actCount : Nat) :=
  (ProposerTracesSnapshot actCount × ProposerVarSnapshot) ×
    (ProposerTdSnapshot actCount × ProposerScoresSnapshot)

abbrev CsluPrevSnapshot (actCount : Nat) :=
  PrevSnapshot actCount × Vector Acorn.DiagonalRtu.Finite32 csluMemUnits

structure CsluSnapshot (w : Acorn.Wire.WireInterface) where
  coreMeta : CsluMetaSnapshot
  sparse : SparseSnapshot
  cross : CrossExtraSnapshot
  head : ReadoutSnapshot w.iface.maxActions.word.toNat
  memHead : MemReadoutSnapshot w.iface.maxActions.word.toNat
  stats : UnitStatsSnapshot
  mem : RecSnapshot
  prop : ProposerSnapshot w.iface.maxActions.word.toNat
  prev : Option (CsluPrevSnapshot w.iface.maxActions.word.toNat)

@[expose, noinline] def admitSatFinVec? {k : Nat} (f : Nat → Fin k) (n : Nat)
    (arr : Array Nat) : Option (Vector (Fin k) n) :=
  if h : arr.size = n then
    some (Vector.ofFn fun i : Fin n => f (arr[i.val]'(h.symm ▸ i.isLt)))
  else none

@[expose, noinline] def admitExactVec? {α : Type} (n : Nat) (arr : Array α) :
    Option (Vector α n) :=
  if h : arr.size = n then some ⟨arr, h⟩ else none

@[expose] def admitFinStrictRec? (k : Nat) (arr : Array Nat) :
    Nat → Nat → Array (Fin k) → Option (Array (Fin k))
  | 0, _, acc => some acc
  | rem + 1, i, acc =>
    if h : i < arr.size then
      let v := arr[i]'h
      if hv : v < k then admitFinStrictRec? k arr rem (i + 1) (acc.push ⟨v, hv⟩) else none
    else none

@[expose, noinline] def admitFinStrictVec? (k n : Nat) (arr : Array Nat) :
    Option (Vector (Fin k) n) :=
  if _ : arr.size = n then
    match admitFinStrictRec? k arr n 0 (Array.mkEmpty n) with
    | some out => if hOut : out.size = n then some ⟨out, hOut⟩ else none
    | none => none
  else none

@[expose, noinline] def crossOfState? (cr : CrossExtra) : Option CrossExtraSnapshot := do
  let p1 ← admitFinStrictVec? csluVarChanCap csluHalfBank cr.pool1ValIdx
  let gwm ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapSparseCount cr.gateWMem
  let cb ← admitExactVec? csluHalfBank cr.crossBound
  let brc ← admitExactVec? csluBankSize cr.bankResetCnt
  some (p1, (gwm, (cb, brc)))

@[expose, noinline] def crossToState (cr : CrossExtraSnapshot) : CrossExtra :=
  { pool1ValIdx := mapVectorToArray Fin.val cr.1
    gateWMem := mapVectorToArray Acorn.DiagonalRtu.Finite32.value cr.2.1
    crossBound := cr.2.2.1.toArray
    bankResetCnt := cr.2.2.2.toArray }

@[expose, noinline] def memHeadOfState? (actCount : Nat) (mh : MemReadout) :
    Option (MemReadoutSnapshot actCount) := do
  let n := actCount * csluMemUnits
  let wm ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n mh.wMem
  let bm ← admitArrayToVector? (Bounded32.admit r2a2CapBetaLinRange) n mh.betaMem
  let hm ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n mh.hMem
  let vm ← admitArrayToVector? NonnegFinite32.admit n mh.vMem
  some (wm, (bm, (hm, vm)))

@[expose, noinline] def memHeadToState {actCount : Nat} (mh : MemReadoutSnapshot actCount) :
    MemReadout :=
  { wMem := mapVectorToArray Acorn.DiagonalRtu.Finite32.value mh.1
    betaMem := mapVectorToArray Bounded32.value mh.2.1
    hMem := mapVectorToArray Acorn.DiagonalRtu.Finite32.value mh.2.2.1
    vMem := mapVectorToArray NonnegFinite32.value mh.2.2.2 }

@[expose, noinline] def recParamsOfState? (p : RecParams) : Option RecParamsSnapshot := do
  let bg ← admitArrayToVector? (Bounded32.admit csluBgRange) csluMemUnits p.bg
  let bv ← admitArrayToVector? (Bounded32.admit csluBvRange) csluMemUnits p.bv
  let wg ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemSlots p.wg
  let wv ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemSlots p.wv
  some (bg, (bv, (wg, wv)))

@[expose, noinline] def recParamsToState (p : RecParamsSnapshot) : RecParams :=
  { bg := mapVectorToArray Bounded32.value p.1
    bv := mapVectorToArray Bounded32.value p.2.1
    wg := mapVectorToArray Acorn.DiagonalRtu.Finite32.value p.2.2.1
    wv := mapVectorToArray Acorn.DiagonalRtu.Finite32.value p.2.2.2 }

@[expose, noinline] def recTracesOfState? (t : RecTraces) : Option RecTracesSnapshot := do
  let eBg ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemUnits t.eBg
  let eBv ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemUnits t.eBv
  let eWg ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemSlots t.eWg
  let eWv ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemSlots t.eWv
  let vBg ← admitArrayToVector? NonnegFinite32.admit csluMemUnits t.vBg
  let vBv ← admitArrayToVector? NonnegFinite32.admit csluMemUnits t.vBv
  let vWg ← admitArrayToVector? NonnegFinite32.admit csluMemSlots t.vWg
  let vWv ← admitArrayToVector? NonnegFinite32.admit csluMemSlots t.vWv
  some ((eBg, (eBv, (eWg, eWv))), (vBg, (vBv, (vWg, vWv))))

@[expose, noinline] def recTracesToState (t : RecTracesSnapshot) : RecTraces :=
  { eBg := mapVectorToArray Acorn.DiagonalRtu.Finite32.value t.1.1
    eBv := mapVectorToArray Acorn.DiagonalRtu.Finite32.value t.1.2.1
    eWg := mapVectorToArray Acorn.DiagonalRtu.Finite32.value t.1.2.2.1
    eWv := mapVectorToArray Acorn.DiagonalRtu.Finite32.value t.1.2.2.2
    vBg := mapVectorToArray NonnegFinite32.value t.2.1
    vBv := mapVectorToArray NonnegFinite32.value t.2.2.1
    vWg := mapVectorToArray NonnegFinite32.value t.2.2.2.1
    vWv := mapVectorToArray NonnegFinite32.value t.2.2.2.2 }

@[expose, noinline] def recDynOfState? (d : RecDyn) : Option RecDynSnapshot := do
  let hCur ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemUnits d.hCur
  let hPrev ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemUnits d.hPrev
  let hMean ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemUnits d.hMean
  let hVar ← admitArrayToVector? NonnegFinite32.admit csluMemUnits d.hVar
  let rUtil ← admitArrayToVector? NonnegFinite32.admit csluMemUnits d.recUtil
  let rAge ← admitSatFinVec? satRecAge csluMemUnits d.recAge
  some ((hCur, (hPrev, hMean)), (hVar, (rUtil, rAge)))

@[expose, noinline] def recDynToState (d : RecDynSnapshot) : RecDyn :=
  { hCur := mapVectorToArray Acorn.DiagonalRtu.Finite32.value d.1.1
    hPrev := mapVectorToArray Acorn.DiagonalRtu.Finite32.value d.1.2.1
    hMean := mapVectorToArray Acorn.DiagonalRtu.Finite32.value d.1.2.2
    hVar := mapVectorToArray NonnegFinite32.value d.2.1
    recUtil := mapVectorToArray NonnegFinite32.value d.2.2.1
    recAge := mapVectorToArray Fin.val d.2.2.2 }

@[expose, noinline] def recWiringOfState? (wr : RecWiring) : Option RecWiringSnapshot := do
  let inIdx ← admitFinStrictVec? csluObsIdxCap csluMemSlots wr.inIdx
  let sUtil ← admitArrayToVector? NonnegFinite32.admit csluMemSlots wr.slotUtil
  let sAge ← admitSatFinVec? satSlotAge csluMemSlots wr.slotAge
  let rCnt ← admitExactVec? csluMemUnits wr.recResetCnt
  some (inIdx, (sUtil, (sAge, rCnt)))

@[expose, noinline] def recWiringToState (wr : RecWiringSnapshot) : RecWiring :=
  { inIdx := mapVectorToArray Fin.val wr.1
    slotUtil := mapVectorToArray NonnegFinite32.value wr.2.1
    slotAge := mapVectorToArray Fin.val wr.2.2.1
    recResetCnt := wr.2.2.2.toArray }

@[expose, noinline] def recOfState? (r : RecState) : Option RecSnapshot := do
  let p ← recParamsOfState? r.params
  let t ← recTracesOfState? r.traces
  let d ← recDynOfState? r.dyn
  let wr ← recWiringOfState? r.wiring
  some ((p, t), (d, wr))

@[expose, noinline] def recToState (r : RecSnapshot) : RecState :=
  { params := recParamsToState r.1.1
    traces := recTracesToState r.1.2
    dyn := recDynToState r.2.1
    wiring := recWiringToState r.2.2 }

@[expose, noinline] def propTracesOfState? (actCount : Nat) (tr : ProposerTraces) :
    Option (ProposerTracesSnapshot actCount) := do
  let n := actCount * csluObsDim
  let z0 ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluObsDim tr.z0
  let z1 ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluObsDim tr.z1
  let x2 ← admitArrayToVector? NonnegFinite32.admit csluObsDim tr.x2Ema
  let m0 ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n tr.trM0
  let v0 ← admitArrayToVector? NonnegFinite32.admit n tr.trV0
  let m1 ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n tr.trM1
  let v1 ← admitArrayToVector? NonnegFinite32.admit n tr.trV1
  some ((z0, (z1, x2)), ((m0, v0), (m1, v1)))

@[expose, noinline] def propTracesToState {actCount : Nat} (tr : ProposerTracesSnapshot actCount) :
    ProposerTraces :=
  { z0 := mapVectorToArray Acorn.DiagonalRtu.Finite32.value tr.1.1
    z1 := mapVectorToArray Acorn.DiagonalRtu.Finite32.value tr.1.2.1
    x2Ema := mapVectorToArray NonnegFinite32.value tr.1.2.2
    trM0 := mapVectorToArray Acorn.DiagonalRtu.Finite32.value tr.2.1.1
    trV0 := mapVectorToArray NonnegFinite32.value tr.2.1.2
    trM1 := mapVectorToArray Acorn.DiagonalRtu.Finite32.value tr.2.2.1
    trV1 := mapVectorToArray NonnegFinite32.value tr.2.2.2 }

@[expose, noinline] def propVarOfState? (vs : ProposerVar) : Option ProposerVarSnapshot := do
  let vm ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluObsDim vs.varM
  let vs2 ← admitArrayToVector? NonnegFinite32.admit csluObsDim vs.varS2
  let ve2 ← admitArrayToVector? NonnegFinite32.admit csluObsDim vs.varE2
  let vs1 ← admitArrayToVector? NonnegFinite32.admit csluObsDim vs.varS1
  let vw2 ← admitArrayToVector? NonnegFinite32.admit csluObsDim vs.varW2
  some (vm, (vs2, (ve2, (vs1, vw2))))

@[expose, noinline] def propVarToState (vs : ProposerVarSnapshot) : ProposerVar :=
  { varM := mapVectorToArray Acorn.DiagonalRtu.Finite32.value vs.1
    varS2 := mapVectorToArray NonnegFinite32.value vs.2.1
    varE2 := mapVectorToArray NonnegFinite32.value vs.2.2.1
    varS1 := mapVectorToArray NonnegFinite32.value vs.2.2.2.1
    varW2 := mapVectorToArray NonnegFinite32.value vs.2.2.2.2 }

@[expose, noinline] def propTdOfState? (actCount : Nat) (td : ProposerTd) :
    Option (ProposerTdSnapshot actCount) := do
  let tdEma ← NonnegFinite32.admit td.tdEma
  let tdExcS2 ← NonnegFinite32.admit td.tdExcS2
  let s1Td ← NonnegFinite32.admit td.s1Td
  let tdMean ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit actCount td.tdMean
  let actDec ← admitArrayToVector? NonnegFinite32.admit actCount td.actDecay
  let actSeen ← admitSatFinVec? satActSeen actCount td.actSeen
  some ((tdEma, (tdExcS2, (s1Td, satVarSeen td.varSeen))), (tdMean, (actDec, actSeen)))

@[expose, noinline] def propTdToState {actCount : Nat} (td : ProposerTdSnapshot actCount) :
    ProposerTd :=
  { tdEma := td.1.1.value
    tdExcS2 := td.1.2.1.value
    s1Td := td.1.2.2.1.value
    varSeen := td.1.2.2.2.val
    tdMean := mapVectorToArray Acorn.DiagonalRtu.Finite32.value td.2.1
    actDecay := mapVectorToArray NonnegFinite32.value td.2.2.1
    actSeen := mapVectorToArray Fin.val td.2.2.2 }

@[expose, noinline] def propScoresOfState? (sc : ProposerScores) :
    Option ProposerScoresSnapshot := do
  let cs ← admitArrayToVector? NonnegFinite32.admit csluObsDim sc.chanScore
  let cp ← admitArrayToVector? NonnegFinite32.admit csluObsDim sc.chanPeak
  let vs ← admitArrayToVector? NonnegFinite32.admit csluObsDim sc.varScore
  let tc ← admitFinStrictVec? csluObsIdxCap csluTopChans sc.topChans
  let tvc ← admitFinStrictVec? csluVarChanCap csluTopVar sc.topVarChans
  some ((cs, (cp, vs)), (tc, (tvc, satTopVarCount sc.topVarCount)))

@[expose, noinline] def propScoresToState (sc : ProposerScoresSnapshot) : ProposerScores :=
  { chanScore := mapVectorToArray NonnegFinite32.value sc.1.1
    chanPeak := mapVectorToArray NonnegFinite32.value sc.1.2.1
    varScore := mapVectorToArray NonnegFinite32.value sc.1.2.2
    topChans := mapVectorToArray Fin.val sc.2.1
    topVarChans := mapVectorToArray Fin.val sc.2.2.1
    topVarCount := sc.2.2.2.val }

@[expose, noinline] def propOfState? (actCount : Nat) (p : ProposerState) :
    Option (ProposerSnapshot actCount) := do
  let tr ← propTracesOfState? actCount p.traces
  let vs ← propVarOfState? p.varStats
  let td ← propTdOfState? actCount p.tdStats
  let sc ← propScoresOfState? p.scores
  some ((tr, vs), (td, sc))

@[expose, noinline] def propToState {actCount : Nat} (p : ProposerSnapshot actCount) :
    ProposerState :=
  { traces := propTracesToState p.1.1
    varStats := propVarToState p.1.2
    tdStats := propTdToState p.2.1
    scores := propScoresToState p.2.2 }

@[expose, noinline] def csluPrevOfRecord? {actCount : Nat} (pr : CsluPrevRecord actCount) :
    Option (CsluPrevSnapshot actCount) := do
  let base ← prevOfRecord? pr.base
  let prevH ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit csluMemUnits pr.prevH
  some (base, prevH)

@[expose, noinline] def csluPrevToRecord {actCount : Nat} (pr : CsluPrevSnapshot actCount) :
    CsluPrevRecord actCount :=
  { base := prevToRecord pr.1
    prevH := mapVectorToArray Acorn.DiagonalRtu.Finite32.value pr.2 }

@[expose, noinline] def CsluSnapshot.ofState (w : Acorn.Wire.WireInterface)
    (s : WireState w) : Option (CsluSnapshot w) := do
  let actCount := w.iface.maxActions.word.toNat
  let actRng ← Acorn.CompactTrunk.admitNonZeroXoshiro s.actRng
  let gt0 ← Acorn.DiagonalRtu.Finite32.admit s.gtAccrualP0
  let gt1 ← Acorn.DiagonalRtu.Finite32.admit s.gtAccrualP1
  let sigmaR ← NonnegFinite32.admit s.sigmaR
  let sp ← sparseOfParams? s.sparse
  let cr ← crossOfState? s.cross
  let hd ← readoutOfParams? actCount s.head
  let mh ← memHeadOfState? actCount s.memHead
  let st ← statsOfUnitStats? s.stats
  let mem ← recOfState? s.mem
  let prop ← propOfState? actCount s.prop
  let pr ← match s.prev with
    | none => some none
    | some p => (csluPrevOfRecord? p).map some
  some ⟨(s.baseSeed, (actRng, (satStepCount s.stepCount, (gt0, (gt1, sigmaR))))),
    sp, cr, hd, mh, st, mem, prop, pr⟩

@[expose, noinline] def CsluSnapshot.toState (w : Acorn.Wire.WireInterface)
    (snap : CsluSnapshot w) : WireState w :=
  { cfg := Config.forWire w
    baseSeed := snap.coreMeta.1
    actRng := snap.coreMeta.2.1.val
    stepCount := snap.coreMeta.2.2.1.val
    gtAccrualP0 := snap.coreMeta.2.2.2.1.value
    gtAccrualP1 := snap.coreMeta.2.2.2.2.1.value
    sigmaR := snap.coreMeta.2.2.2.2.2.value
    sparse := sparseToParams snap.sparse
    cross := crossToState snap.cross
    head := readoutToParams snap.head
    memHead := memHeadToState snap.memHead
    stats := statsToUnitStats snap.stats
    mem := recToState snap.mem
    prop := propToState snap.prop
    prev := snap.prev.map csluPrevToRecord }

@[expose, noinline] def csluMetaFormat : Checkpoint.Format CsluMetaSnapshot :=
  Checkpoint.u64Codec.format.pair
    (Acorn.CompactTrunk.xoshiroFormat.pair
      ((Checkpoint.Format.fin 3 csluStepCountCap).pair
        (Acorn.DiagonalRtu.finite32Format.pair
          (Acorn.DiagonalRtu.finite32Format.pair nonnegFinite32Format))))

@[expose, noinline] def crossExtraFormat : Checkpoint.Format CrossExtraSnapshot :=
  ((Checkpoint.Format.fin 1 csluVarChanCap).vector csluHalfBank).pair
    ((Acorn.DiagonalRtu.finite32Format.vector r2a2CapSparseCount).pair
      ((Checkpoint.Format.bool.vector csluHalfBank).pair
        (Checkpoint.u32Codec.format.vector csluBankSize)))

@[expose, noinline] def recParamsFormat : Checkpoint.Format RecParamsSnapshot :=
  let v128 := Acorn.DiagonalRtu.finite32Format.vector csluMemSlots
  ((Acorn.CompactTrunk.bounded32Format csluBgRange).vector csluMemUnits).pair
    (((Acorn.CompactTrunk.bounded32Format csluBvRange).vector csluMemUnits).pair
      (v128.pair v128))

@[expose, noinline] def recTracesFormat : Checkpoint.Format RecTracesSnapshot :=
  let vf16 := Acorn.DiagonalRtu.finite32Format.vector csluMemUnits
  let vf128 := Acorn.DiagonalRtu.finite32Format.vector csluMemSlots
  let vn16 := nonnegFinite32Format.vector csluMemUnits
  let vn128 := nonnegFinite32Format.vector csluMemSlots
  (vf16.pair (vf16.pair (vf128.pair vf128))).pair
    (vn16.pair (vn16.pair (vn128.pair vn128)))

@[expose, noinline] def recDynFormat : Checkpoint.Format RecDynSnapshot :=
  let vf16 := Acorn.DiagonalRtu.finite32Format.vector csluMemUnits
  let vn16 := nonnegFinite32Format.vector csluMemUnits
  let vAge := (Checkpoint.Format.fin 2 csluRecAgeCap).vector csluMemUnits
  (vf16.pair (vf16.pair vf16)).pair (vn16.pair (vn16.pair vAge))

@[expose, noinline] def recWiringFormat : Checkpoint.Format RecWiringSnapshot :=
  ((Checkpoint.Format.fin 1 csluObsIdxCap).vector csluMemSlots).pair
    ((nonnegFinite32Format.vector csluMemSlots).pair
      (((Checkpoint.Format.fin 2 csluSlotAgeCap).vector csluMemSlots).pair
        (Checkpoint.u32Codec.format.vector csluMemUnits)))

@[expose, noinline] def recSnapshotFormat : Checkpoint.Format RecSnapshot :=
  (recParamsFormat.pair recTracesFormat).pair (recDynFormat.pair recWiringFormat)

@[expose, noinline] def propTracesFormat (actCount : Nat) :
    Checkpoint.Format (ProposerTracesSnapshot actCount) :=
  let vf64 := Acorn.DiagonalRtu.finite32Format.vector csluObsDim
  let vn64 := nonnegFinite32Format.vector csluObsDim
  let n := actCount * csluObsDim
  let mv := (Acorn.DiagonalRtu.finite32Format.vector n).pair (nonnegFinite32Format.vector n)
  (vf64.pair (vf64.pair vn64)).pair (mv.pair mv)

@[expose, noinline] def propVarFormat : Checkpoint.Format ProposerVarSnapshot :=
  let vn64 := nonnegFinite32Format.vector csluObsDim
  (Acorn.DiagonalRtu.finite32Format.vector csluObsDim).pair
    (vn64.pair (vn64.pair (vn64.pair vn64)))

@[expose, noinline] def propTdFormat (actCount : Nat) :
    Checkpoint.Format (ProposerTdSnapshot actCount) :=
  let nn := nonnegFinite32Format
  (nn.pair (nn.pair (nn.pair (Checkpoint.Format.fin 1 csluVarSeenCap)))).pair
    ((Acorn.DiagonalRtu.finite32Format.vector actCount).pair
      ((nn.vector actCount).pair ((Checkpoint.Format.fin 1 csluActSeenCap).vector actCount)))

@[expose, noinline] def propScoresFormat : Checkpoint.Format ProposerScoresSnapshot :=
  let vn64 := nonnegFinite32Format.vector csluObsDim
  (vn64.pair (vn64.pair vn64)).pair
    (((Checkpoint.Format.fin 1 csluObsIdxCap).vector csluTopChans).pair
      (((Checkpoint.Format.fin 1 csluVarChanCap).vector csluTopVar).pair
        (Checkpoint.Format.fin 1 csluTopVarCountCap)))

@[expose, noinline] def propSnapshotFormat (actCount : Nat) :
    Checkpoint.Format (ProposerSnapshot actCount) :=
  ((propTracesFormat actCount).pair propVarFormat).pair
    ((propTdFormat actCount).pair propScoresFormat)

@[expose, noinline] def csluPrevFormat (actCount : Nat) :
    Checkpoint.Format (CsluPrevSnapshot actCount) :=
  (prevSnapshotFormat actCount).pair (Acorn.DiagonalRtu.finite32Format.vector csluMemUnits)

@[expose, noinline] def csluStateFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (CsluSnapshot w) :=
  let actCount := w.iface.maxActions.word.toNat
  let bankFmt :=
    (sparseSnapshotFormat.pair crossExtraFormat).pair
      ((readoutSnapshotFormat actCount).pair
        (readoutQuadFormat r2a2CapBetaLinRange (actCount * csluMemUnits)))
  let tailFmt :=
    (unitStatsSnapshotFormat.pair (recSnapshotFormat.pair (propSnapshotFormat actCount))).pair
      (csluPrevFormat actCount).option
  (csluMetaFormat.pair (bankFmt.pair tailFmt)).map
    (fun raw =>
      ⟨raw.1, raw.2.1.1.1, raw.2.1.1.2, raw.2.1.2.1, raw.2.1.2.2,
       raw.2.2.1.1, raw.2.2.1.2.1, raw.2.2.1.2.2, raw.2.2.2⟩)
    (fun s =>
      (s.coreMeta,
       (((s.sparse, s.cross), (s.head, s.memHead)),
        ((s.stats, (s.mem, s.prop)), s.prev))))

private theorem wire_actions_lt_pow32 (w : Acorn.Wire.WireInterface) :
    w.iface.maxActions.word.toNat ≤ 256 ^ 4 := by
  have h := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at h
  omega

private def csluMetaFormat_be : csluMetaFormat.BoundedExact :=
  let u64Be := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let stepBe := Checkpoint.Format.fin_boundedExact 3 csluStepCountCap (by decide)
  Checkpoint.Format.pair_boundedExact (u64Be.named 1)
    (Checkpoint.Format.pair_boundedExact (Acorn.CompactTrunk.xoshiroFormat_boundedExact.named 2)
      (Checkpoint.Format.pair_boundedExact (stepBe.named 3)
        (Checkpoint.Format.pair_boundedExact
          (Acorn.DiagonalRtu.finite32Format_boundedExact.named 4)
          (Checkpoint.Format.pair_boundedExact
            (Acorn.DiagonalRtu.finite32Format_boundedExact.named 5)
            (nonnegFinite32Format_boundedExact.named 6)))))

private def crossExtraFormat_be : crossExtraFormat.BoundedExact :=
  let vP1 := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 1 csluVarChanCap (by decide)) csluHalfBank
  let vGwm := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact r2a2CapSparseCount
  let vCb := Checkpoint.Format.vector_boundedExact Checkpoint.Format.bool_boundedExact csluHalfBank
  let vU32 := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical) csluBankSize
  Checkpoint.Format.pair_boundedExact (vP1.named 1)
    (Checkpoint.Format.pair_boundedExact (vGwm.named 2)
      (Checkpoint.Format.pair_boundedExact (vCb.named 3) (vU32.named 4)))

private def recSnapshotFormat_be : recSnapshotFormat.BoundedExact :=
  let vf16 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact csluMemUnits
  let vf128 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact csluMemSlots
  let vn16 := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact csluMemUnits
  let vn128 := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact csluMemSlots
  let vBg := Checkpoint.Format.vector_boundedExact
    (Acorn.CompactTrunk.bounded32Format_boundedExact csluBgRange) csluMemUnits
  let vBv := Checkpoint.Format.vector_boundedExact
    (Acorn.CompactTrunk.bounded32Format_boundedExact csluBvRange) csluMemUnits
  let paramsBe : recParamsFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact (vBg.named 1)
      (Checkpoint.Format.pair_boundedExact (vBv.named 2)
        (Checkpoint.Format.pair_boundedExact (vf128.named 3) (vf128.named 4)))
  let eBe :=
    Checkpoint.Format.pair_boundedExact (vf16.named 1)
      (Checkpoint.Format.pair_boundedExact (vf16.named 2)
        (Checkpoint.Format.pair_boundedExact (vf128.named 3) (vf128.named 4)))
  let vBe :=
    Checkpoint.Format.pair_boundedExact (vn16.named 1)
      (Checkpoint.Format.pair_boundedExact (vn16.named 2)
        (Checkpoint.Format.pair_boundedExact (vn128.named 3) (vn128.named 4)))
  let tracesBe : recTracesFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact (eBe.named 1) (vBe.named 2)
  let vRAge := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 2 csluRecAgeCap (by decide)) csluMemUnits
  let dynBe : recDynFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (vf16.named 1)
        (Checkpoint.Format.pair_boundedExact (vf16.named 2) (vf16.named 3))).named 1)
      ((Checkpoint.Format.pair_boundedExact (vn16.named 1)
        (Checkpoint.Format.pair_boundedExact (vn16.named 2) (vRAge.named 3))).named 2)
  let vIn := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 1 csluObsIdxCap (by decide)) csluMemSlots
  let vSAge := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 2 csluSlotAgeCap (by decide)) csluMemSlots
  let vRCnt := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical) csluMemUnits
  let wiringBe : recWiringFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact (vIn.named 1)
      (Checkpoint.Format.pair_boundedExact (vn128.named 2)
        (Checkpoint.Format.pair_boundedExact (vSAge.named 3) (vRCnt.named 4)))
  Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact (paramsBe.named 1) (tracesBe.named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact (dynBe.named 1) (wiringBe.named 2)).named 2)

private def propSnapshotFormat_be (actCount : Nat) :
    (propSnapshotFormat actCount).BoundedExact :=
  let vf64 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact csluObsDim
  let vn64 := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact csluObsDim
  let n := actCount * csluObsDim
  let mvBe := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact n).named 1)
    ((Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact n).named 2)
  let trBe : (propTracesFormat actCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (vf64.named 1)
        (Checkpoint.Format.pair_boundedExact (vf64.named 2) (vn64.named 3))).named 1)
      ((Checkpoint.Format.pair_boundedExact (mvBe.named 1) (mvBe.named 2)).named 2)
  let varBe : propVarFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact (vf64.named 1)
      (Checkpoint.Format.pair_boundedExact (vn64.named 2)
        (Checkpoint.Format.pair_boundedExact (vn64.named 3)
          (Checkpoint.Format.pair_boundedExact (vn64.named 4) (vn64.named 5))))
  let nn := nonnegFinite32Format_boundedExact
  let vsBe := Checkpoint.Format.fin_boundedExact 1 csluVarSeenCap (by decide)
  let vfA := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact actCount
  let vnA := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact actCount
  let vASeen := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 1 csluActSeenCap (by decide)) actCount
  let tdBe : (propTdFormat actCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (nn.named 1)
        (Checkpoint.Format.pair_boundedExact (nn.named 2)
          (Checkpoint.Format.pair_boundedExact (nn.named 3) (vsBe.named 4)))).named 1)
      ((Checkpoint.Format.pair_boundedExact (vfA.named 1)
        (Checkpoint.Format.pair_boundedExact (vnA.named 2) (vASeen.named 3))).named 2)
  let vTc := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 1 csluObsIdxCap (by decide)) csluTopChans
  let vTvc := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 1 csluVarChanCap (by decide)) csluTopVar
  let fTvc := Checkpoint.Format.fin_boundedExact 1 csluTopVarCountCap (by decide)
  let scBe : propScoresFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (vn64.named 1)
        (Checkpoint.Format.pair_boundedExact (vn64.named 2) (vn64.named 3))).named 1)
      ((Checkpoint.Format.pair_boundedExact (vTc.named 1)
        (Checkpoint.Format.pair_boundedExact (vTvc.named 2) (fTvc.named 3))).named 2)
  Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact (trBe.named 1) (varBe.named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact (tdBe.named 1) (scBe.named 2)).named 2)

private def sparseSnapshotFormat_be : sparseSnapshotFormat.BoundedExact :=
  let v512 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact r2a2CapSparseCount
  let v64 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact r2a2CapBankSize
  let v64Nn := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact r2a2CapBankSize
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (v512.named 1)
      (Checkpoint.Format.pair_boundedExact (v64.named 2)
        (Checkpoint.Format.pair_boundedExact (v512.named 3)
          (Checkpoint.Format.pair_boundedExact (v64.named 4) (v64Nn.named 5)))))
    (fun sp => by cases sp; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _, _⟩; rfl)
    0x5232535041525345

private def readoutQuadFormat_be (range : Interval32) (n : Nat) :
    (readoutQuadFormat range n).BoundedExact :=
  let vf := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact n
  let vb := Checkpoint.Format.vector_boundedExact
    (Acorn.CompactTrunk.bounded32Format_boundedExact range) n
  let vnn := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact n
  Checkpoint.Format.pair_boundedExact (vf.named 1)
    (Checkpoint.Format.pair_boundedExact (vb.named 2)
      (Checkpoint.Format.pair_boundedExact (vf.named 3) (vnn.named 4)))

private def readoutSnapshotFormat_be (actCount : Nat) :
    (readoutSnapshotFormat actCount).BoundedExact :=
  let qBlock := readoutQuadFormat_be r2a2CapBetaLinRange (actCount * r2a2CapObsDim)
  let qBias := readoutQuadFormat_be r2a2CapBetaBiasRange actCount
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (qBlock.named 1)
      (Checkpoint.Format.pair_boundedExact (qBlock.named 2) (qBias.named 3)))
    (fun hd => by cases hd; rfl)
    (fun raw => by rcases raw with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl)
    0x5232524541444f55

private def unitStatsSnapshotFormat_be : unitStatsSnapshotFormat.BoundedExact :=
  let v64 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact r2a2CapBankSize
  let vAge := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.fin_boundedExact 2 r2a2CapMaturityCap (by decide)) r2a2CapBankSize
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (v64.named 1)
      (Checkpoint.Format.pair_boundedExact (v64.named 2)
        (Checkpoint.Format.pair_boundedExact (v64.named 3) (vAge.named 4))))
    (fun st => by cases st; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _⟩; rfl)
    0x5232535441545331

private def csluPrevFormat_be (w : Acorn.Wire.WireInterface) :
    (csluPrevFormat w.iface.maxActions.word.toNat).BoundedExact :=
  let actCount := w.iface.maxActions.word.toNat
  let v64 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact r2a2CapBankSize
  let fAct := Checkpoint.Format.fin_boundedExact 4 actCount (wire_actions_lt_pow32 w)
  let prevBaseBe : (prevSnapshotFormat actCount).BoundedExact :=
    Checkpoint.Format.map_boundedExact
      (Checkpoint.Format.pair_boundedExact (v64.named 1)
        (Checkpoint.Format.pair_boundedExact (v64.named 2)
          (Checkpoint.Format.pair_boundedExact (v64.named 3)
            (Checkpoint.Format.pair_boundedExact (v64.named 4)
              (Checkpoint.Format.pair_boundedExact (fAct.named 5)
                (Acorn.DiagonalRtu.finite32Format_boundedExact.named 6))))))
      (fun pr => by cases pr; rfl)
      (fun raw => by rcases raw with ⟨_, _, _, _, _, _⟩; rfl)
      0x5232505245565243
  let vf16 := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact csluMemUnits
  Checkpoint.Format.pair_boundedExact (prevBaseBe.named 1) (vf16.named 2)

def csluStateFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (csluStateFormat w).BoundedExact :=
  let actCount := w.iface.maxActions.word.toNat
  let bankBe :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (sparseSnapshotFormat_be.named 1)
        (crossExtraFormat_be.named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact ((readoutSnapshotFormat_be actCount).named 1)
        ((readoutQuadFormat_be r2a2CapBetaLinRange (actCount * csluMemUnits)).named 2)).named 2)
  let tailBe :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (unitStatsSnapshotFormat_be.named 1)
        ((Checkpoint.Format.pair_boundedExact (recSnapshotFormat_be.named 1)
          ((propSnapshotFormat_be actCount).named 2)).named 2)).named 1)
      ((Checkpoint.Format.option_boundedExact (csluPrevFormat_be w)).named 2)
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (csluMetaFormat_be.named 1)
      (Checkpoint.Format.pair_boundedExact (bankBe.named 2) (tailBe.named 3)))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, ⟨_, _⟩⟩, _⟩⟩; rfl)
    0x43534c5553544131

@[expose] def csluMaxPayloadBytes (actCount : Nat) : Nat :=
  20894 + 3353 * actCount

theorem csluStateFormat_maxBytes_eq (w : Acorn.Wire.WireInterface) :
    (csluStateFormat_boundedExact w).bounds.maxBytes =
      csluMaxPayloadBytes w.iface.maxActions.word.toNat := by
  let a := w.iface.maxActions.word.toNat
  let xf := Acorn.CompactTrunk.xoshiroFormat_boundedExact.bounds.maxBytes
  let f32 := Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes
  let nn32 := nonnegFinite32Format_boundedExact.bounds.maxBytes
  have hDef :
      (csluStateFormat_boundedExact w).bounds.maxBytes =
        (8 + (xf + (3 + (f32 + (f32 + nn32))))) +
        ((((512 * f32 + (64 * f32 + (512 * f32 + (64 * f32 + 64 * nn32)))) +
          (32 * 1 + (512 * f32 + (32 * 1 + 64 * 4)))) +
          (((a * 64 * f32 + (a * 64 * 4 + (a * 64 * f32 + a * 64 * nn32))) +
            ((a * 64 * f32 + (a * 64 * 4 + (a * 64 * f32 + a * 64 * nn32))) +
              (a * f32 + (a * 4 + (a * f32 + a * nn32))))) +
            (a * 16 * f32 + (a * 16 * 4 + (a * 16 * f32 + a * 16 * nn32))))) +
          (((64 * f32 + (64 * f32 + (64 * f32 + 64 * 2))) +
            (((16 * 4 + (16 * 4 + (256 * f32 + 256 * f32))) +
              ((16 * f32 + (16 * f32 + (256 * f32 + 256 * f32))) +
                (16 * nn32 + (16 * nn32 + (256 * nn32 + 256 * nn32))))) +
              (((16 * f32 + (16 * f32 + 16 * f32)) +
                (16 * nn32 + (16 * nn32 + 16 * 2))) +
                (256 * 1 + (256 * nn32 + (256 * 2 + 16 * 4)))) +
              ((((64 * f32 + (64 * f32 + 64 * nn32)) +
                ((a * 64 * f32 + a * 64 * nn32) + (a * 64 * f32 + a * 64 * nn32))) +
                (64 * f32 + (64 * nn32 + (64 * nn32 + (64 * nn32 + 64 * nn32))))) +
                (((nn32 + (nn32 + (nn32 + 1))) + (a * f32 + (a * nn32 + a * 1))) +
                  ((64 * nn32 + (64 * nn32 + 64 * nn32)) + (32 * 1 + (16 * 1 + 1))))))) +
            (1 + ((64 * f32 + (64 * f32 + (64 * f32 + (64 * f32 + (4 + f32))))) + 16 * f32)))) := rfl
  rw [hDef]
  dsimp only [xf, f32, nn32]
  rw [Acorn.CompactTrunk.xoshiroFormat_maxBytes, Acorn.DiagonalRtu.finite32Format_maxBytes,
    nonnegFinite32Format_maxBytes]
  unfold csluMaxPayloadBytes
  omega

theorem csluMaxPayloadBytes_lt_pow32 (w : Acorn.Wire.WireInterface) :
    csluMaxPayloadBytes w.iface.maxActions.word.toNat < 2 ^ 32 := by
  have h := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at h
  unfold csluMaxPayloadBytes
  omega

@[expose] def csluMetaLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.exact .u64))
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) Acorn.CompactTrunk.xoshiroLayout)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.exact (.fin 3)))
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 4) Acorn.DiagonalRtu.finite32Layout)
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 5) Acorn.DiagonalRtu.finite32Layout)
            (Checkpoint.WireLayout.map1 (.field 6) nonnegFinite32Layout)))))

@[expose] def crossExtraLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.exact (.vector (.fin 1))))
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) vf)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.exact (.vector .bool)))
        (Checkpoint.WireLayout.map1 (.field 4) (Checkpoint.WireLayout.exact (.vector .u32)))))

@[expose] def recParamsLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vBg := Checkpoint.WireLayout.exact
    (.vector (.range32 csluBgRange.lower.bits csluBgRange.upper.bits .binary32))
  let vBv := Checkpoint.WireLayout.exact
    (.vector (.range32 csluBvRange.lower.bits csluBvRange.upper.bits .binary32))
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) vBg)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) vBv)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) vf)
        (Checkpoint.WireLayout.map1 (.field 4) vf)))

@[expose] def recTracesLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  let qf := Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vf)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) vf)
        (Checkpoint.WireLayout.map1 (.field 4) vf)))
  let qn := Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vnn)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vnn)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) vnn)
        (Checkpoint.WireLayout.map1 (.field 4) vnn)))
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) qf)
    (Checkpoint.WireLayout.map1 (.field 2) qn)

@[expose] def recDynLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  let va := Checkpoint.WireLayout.exact (.vector (.fin 2))
  let hL := Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vf)
      (Checkpoint.WireLayout.map1 (.field 3) vf))
  let uL := Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vnn)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vnn)
      (Checkpoint.WireLayout.map1 (.field 3) va))
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) hL)
    (Checkpoint.WireLayout.map1 (.field 2) uL)

@[expose] def recWiringLayout : Checkpoint.WireLayout → Prop :=
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.exact (.vector (.fin 1))))
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) vnn)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.exact (.vector (.fin 2))))
        (Checkpoint.WireLayout.map1 (.field 4) (Checkpoint.WireLayout.exact (.vector .u32)))))

@[expose] def recSnapshotLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) recParamsLayout)
        (Checkpoint.WireLayout.map1 (.field 2) recTracesLayout)))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) recDynLayout)
        (Checkpoint.WireLayout.map1 (.field 2) recWiringLayout)))

@[expose] def propTracesLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  let mv := Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) vf) (Checkpoint.WireLayout.map1 (.field 2) vnn)
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vf)
          (Checkpoint.WireLayout.map1 (.field 3) vnn))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) mv)
        (Checkpoint.WireLayout.map1 (.field 2) mv)))

@[expose] def propVarLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) vf)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vnn)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) vnn)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 4) vnn)
          (Checkpoint.WireLayout.map1 (.field 5) vnn))))

@[expose] def propTdLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  let f1 := Checkpoint.WireLayout.exact (.fin 1)
  let vf1 := Checkpoint.WireLayout.exact (.vector (.fin 1))
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) nonnegFinite32Layout)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) nonnegFinite32Layout)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) nonnegFinite32Layout)
            (Checkpoint.WireLayout.map1 (.field 4) f1)))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vnn)
          (Checkpoint.WireLayout.map1 (.field 3) vf1))))

@[expose] def propScoresLayout : Checkpoint.WireLayout → Prop :=
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  let f1 := Checkpoint.WireLayout.exact (.fin 1)
  let vf1 := Checkpoint.WireLayout.exact (.vector (.fin 1))
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vnn)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vnn)
          (Checkpoint.WireLayout.map1 (.field 3) vnn))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf1)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vf1)
          (Checkpoint.WireLayout.map1 (.field 3) f1))))

@[expose] def propSnapshotLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) propTracesLayout)
        (Checkpoint.WireLayout.map1 (.field 2) propVarLayout)))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) propTdLayout)
        (Checkpoint.WireLayout.map1 (.field 2) propScoresLayout)))

@[expose] def csluPrevLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) prevSnapshotLayout)
    (Checkpoint.WireLayout.map1 (.field 2) vf)

@[expose] def csluBankLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) sparseSnapshotLayout)
        (Checkpoint.WireLayout.map1 (.field 2) crossExtraLayout)))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) readoutSnapshotLayout)
        (Checkpoint.WireLayout.map1 (.field 2) (readoutQuadLayout r2a2CapBetaLinRange))))

@[expose] def csluTailLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) unitStatsSnapshotLayout)
        (Checkpoint.WireLayout.map1 (.field 2)
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 1) recSnapshotLayout)
            (Checkpoint.WireLayout.map1 (.field 2) propSnapshotLayout)))))
    (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.map1 .option csluPrevLayout))

@[expose] def csluStateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x43534c5553544131)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) csluMetaLayout)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) csluBankLayout)
        (Checkpoint.WireLayout.map1 (.field 3) csluTailLayout)))

theorem csluStateFormat_layout_eq (w : Acorn.Wire.WireInterface) :
    (csluStateFormat_boundedExact w).layout = csluStateLayout := by
  simp only [csluStateLayout, csluMetaLayout, csluBankLayout, csluTailLayout,
    crossExtraLayout, recSnapshotLayout, recParamsLayout, recTracesLayout, recDynLayout,
    recWiringLayout, propSnapshotLayout, propTracesLayout, propVarLayout, propTdLayout,
    propScoresLayout, csluPrevLayout, sparseSnapshotLayout, readoutSnapshotLayout,
    readoutQuadLayout, unitStatsSnapshotLayout, prevSnapshotLayout,
    csluStateFormat_boundedExact, csluMetaFormat_be, crossExtraFormat_be,
    recSnapshotFormat_be, propSnapshotFormat_be, sparseSnapshotFormat_be,
    readoutSnapshotFormat_be, readoutQuadFormat_be, unitStatsSnapshotFormat_be,
    csluPrevFormat_be,
    Acorn.CompactTrunk.bounded32Format_boundedExact,
    Acorn.CompactTrunk.xoshiroFormat_layout_eq, Acorn.DiagonalRtu.finite32Format_layout_eq,
    nonnegFinite32Format_layout_eq,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.option_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.Format.bool_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.u32Codec_boundedCanonical,
    Checkpoint.u64Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

theorem csluMetaLayout_specHash :
    Checkpoint.WireLayout.SpecHash csluMetaLayout 0x3a5a8ebb3f0fc7a1 := by
  have hU64 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact .u64)
      0xbd64a5d9adefe000 := .of_exact (by decide)
  have hF3 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.fin 3))
      0x4eab90823f532588 := .of_exact (by decide)
  unfold csluMetaLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((hU64.map1_field 1).map2_pair
      ((Acorn.CompactTrunk.xoshiroLayout_specHash.map1_field 2).map2_pair
        ((hF3.map1_field 3).map2_pair
          ((Acorn.DiagonalRtu.finite32Layout_specHash.map1_field 4).map2_pair
            ((Acorn.DiagonalRtu.finite32Layout_specHash.map1_field 5).map2_pair
              (nonnegFinite32Layout_specHash.map1_field 6)))))) (by decide)

theorem crossExtraLayout_specHash :
    Checkpoint.WireLayout.SpecHash crossExtraLayout 0xc9b7a4ee34e993e6 := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVF1 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.fin 1)))
      0xb3ac1ceff183810c := .of_exact (by decide)
  have hVB : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector .bool))
      0xf88fcaeadcfca8d5 := .of_exact (by decide)
  have hVU : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector .u32))
      0xc0b984d5da648c60 := .of_exact (by decide)
  unfold crossExtraLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((hVF1.map1_field 1).map2_pair
      ((hVf.map1_field 2).map2_pair ((hVB.map1_field 3).map2_pair (hVU.map1_field 4)))) (by decide)

theorem recSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash recSnapshotLayout 0x0971f25d4f307b2b := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVnn : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout)
      0x1e3eb6a89cb36a64 :=
    Checkpoint.WireLayout.SpecHash.of_eq nonnegFinite32Layout_specHash.map1_vector
      (by decide)
  have hVBg : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.exact
        (.vector (.range32 csluBgRange.lower.bits csluBgRange.upper.bits .binary32)))
      0x7764684b6210aeea := .of_exact (by decide)
  have hVBv : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.exact
        (.vector (.range32 csluBvRange.lower.bits csluBvRange.upper.bits .binary32)))
      0x022396e4d366f5c2 := .of_exact (by decide)
  have hVF1 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.fin 1)))
      0xb3ac1ceff183810c := .of_exact (by decide)
  have hVF2 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.fin 2)))
      0xc6d08767667f8f6c := .of_exact (by decide)
  have hVU : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector .u32))
      0xc0b984d5da648c60 := .of_exact (by decide)
  have hP : Checkpoint.WireLayout.SpecHash recParamsLayout 0x45ba1fc68d656a4b := by
    unfold recParamsLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((hVBg.map1_field 1).map2_pair
        ((hVBv.map1_field 2).map2_pair ((hVf.map1_field 3).map2_pair (hVf.map1_field 4)))) (by decide)
  have hT : Checkpoint.WireLayout.SpecHash recTracesLayout 0xe759bb50eb2b1dad := by
    unfold recTracesLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((((hVf.map1_field 1).map2_pair
          ((hVf.map1_field 2).map2_pair ((hVf.map1_field 3).map2_pair (hVf.map1_field 4)))).map1_field 1).map2_pair
        (((hVnn.map1_field 1).map2_pair
          ((hVnn.map1_field 2).map2_pair ((hVnn.map1_field 3).map2_pair (hVnn.map1_field 4)))).map1_field 2))
      (by decide)
  have hD : Checkpoint.WireLayout.SpecHash recDynLayout 0xfe33f569b4b7b9f7 := by
    unfold recDynLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((((hVf.map1_field 1).map2_pair ((hVf.map1_field 2).map2_pair (hVf.map1_field 3))).map1_field 1).map2_pair
        (((hVnn.map1_field 1).map2_pair ((hVnn.map1_field 2).map2_pair (hVF2.map1_field 3))).map1_field 2))
      (by decide)
  have hW : Checkpoint.WireLayout.SpecHash recWiringLayout 0x1f774f3fbc56bb1c := by
    unfold recWiringLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((hVF1.map1_field 1).map2_pair
        ((hVnn.map1_field 2).map2_pair ((hVF2.map1_field 3).map2_pair (hVU.map1_field 4)))) (by decide)
  unfold recSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hP.map1_field 1).map2_pair (hT.map1_field 2)).map1_field 1).map2_pair
      (((hD.map1_field 1).map2_pair (hW.map1_field 2)).map1_field 2)) (by decide)

theorem propSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash propSnapshotLayout 0xef9ebaa630dc8574 := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVnn : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout)
      0x1e3eb6a89cb36a64 :=
    Checkpoint.WireLayout.SpecHash.of_eq nonnegFinite32Layout_specHash.map1_vector
      (by decide)
  have hF1 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.fin 1))
      0x2f398488cd9e8462 := .of_exact (by decide)
  have hVF1 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.fin 1)))
      0xb3ac1ceff183810c := .of_exact (by decide)
  have hTr : Checkpoint.WireLayout.SpecHash propTracesLayout 0xcac28bff5603a6b9 := by
    have hMv := (hVf.map1_field 1).map2_pair (hVnn.map1_field 2)
    unfold propTracesLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((((hVf.map1_field 1).map2_pair ((hVf.map1_field 2).map2_pair (hVnn.map1_field 3))).map1_field 1).map2_pair
        (((hMv.map1_field 1).map2_pair (hMv.map1_field 2)).map1_field 2)) (by decide)
  have hVar : Checkpoint.WireLayout.SpecHash propVarLayout 0xa931b4940920b14d := by
    unfold propVarLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((hVf.map1_field 1).map2_pair
        ((hVnn.map1_field 2).map2_pair
          ((hVnn.map1_field 3).map2_pair ((hVnn.map1_field 4).map2_pair (hVnn.map1_field 5)))))
      (by decide)
  have hTd : Checkpoint.WireLayout.SpecHash propTdLayout 0x7a0fc03707c3b87c := by
    have hNn := nonnegFinite32Layout_specHash
    unfold propTdLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((((hNn.map1_field 1).map2_pair
          ((hNn.map1_field 2).map2_pair ((hNn.map1_field 3).map2_pair (hF1.map1_field 4)))).map1_field 1).map2_pair
        (((hVf.map1_field 1).map2_pair ((hVnn.map1_field 2).map2_pair (hVF1.map1_field 3))).map1_field 2))
      (by decide)
  have hSc : Checkpoint.WireLayout.SpecHash propScoresLayout 0xd6e3a8e3ecb4f1c1 := by
    unfold propScoresLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((((hVnn.map1_field 1).map2_pair ((hVnn.map1_field 2).map2_pair (hVnn.map1_field 3))).map1_field 1).map2_pair
        (((hVF1.map1_field 1).map2_pair ((hVF1.map1_field 2).map2_pair (hF1.map1_field 3))).map1_field 2))
      (by decide)
  unfold propSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hTr.map1_field 1).map2_pair (hVar.map1_field 2)).map1_field 1).map2_pair
      (((hTd.map1_field 1).map2_pair (hSc.map1_field 2)).map1_field 2)) (by decide)

theorem csluPrevLayout_specHash :
    Checkpoint.WireLayout.SpecHash csluPrevLayout 0x2fb1c452a70618cb := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  unfold csluPrevLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((prevSnapshotLayout_specHash.map1_field 1).map2_pair (hVf.map1_field 2)) (by decide)

theorem csluBankLayout_specHash :
    Checkpoint.WireLayout.SpecHash csluBankLayout 0xf6ce86686a24db7b := by
  unfold csluBankLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((sparseSnapshotLayout_specHash.map1_field 1).map2_pair
        (crossExtraLayout_specHash.map1_field 2)).map1_field 1).map2_pair
      (((readoutSnapshotLayout_specHash.map1_field 1).map2_pair
        (readoutQuadLinLayout_specHash.map1_field 2)).map1_field 2)) (by decide)

theorem csluTailLayout_specHash :
    Checkpoint.WireLayout.SpecHash csluTailLayout 0xe1e37dd107ab2dfe := by
  unfold csluTailLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((unitStatsSnapshotLayout_specHash.map1_field 1).map2_pair
        (((recSnapshotLayout_specHash.map1_field 1).map2_pair
          (propSnapshotLayout_specHash.map1_field 2)).map1_field 2)).map1_field 1).map2_pair
      (csluPrevLayout_specHash.map1_option.map1_field 2)) (by decide)

theorem csluStateLayout_specHash :
    Checkpoint.WireLayout.SpecHash csluStateLayout 0xb70b58be2245b652 := by
  unfold csluStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((csluMetaLayout_specHash.map1_field 1).map2_pair
      ((csluBankLayout_specHash.map1_field 2).map2_pair
        (csluTailLayout_specHash.map1_field 3))).map1_iso 0x43534c5553544131)) (by decide)

@[expose] def csluFamilyId : UInt64 := 0x43534c5541474531

@[expose] def csluEnvelopeVersion : UInt32 := 1

@[expose] def csluSchemaTag : UInt64 := 0x7c47f194c46488ff

@[expose] def csluEnvelopeSpec (w : Acorn.Wire.WireInterface) : Checkpoint.EnvelopeSpec where
  familyId := csluFamilyId
  version := csluEnvelopeVersion
  schemaTag := csluSchemaTag
  layout := csluStateLayout
  layoutExact := csluStateLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := csluMaxPayloadBytes w.iface.maxActions.word.toNat
  maxPayloadFits := csluMaxPayloadBytes_lt_pow32 w

@[expose] def csluEnvelopeFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (CsluSnapshot w) :=
  Checkpoint.taggedFormat (csluEnvelopeSpec w) (csluStateFormat w)

def csluEnvelopeFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (csluEnvelopeFormat w).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (csluEnvelopeSpec w)
    (csluStateFormat_boundedExact w)
    (Nat.le_of_eq (csluStateFormat_maxBytes_eq w))
    (csluStateFormat_layout_eq w).symm

@[expose] def csluEncodeSnapshot (w : Acorn.Wire.WireInterface)
    (snap : CsluSnapshot w) : List UInt8 :=
  Checkpoint.encodeEnvelope (csluEnvelopeSpec w) (csluStateFormat w) snap

@[expose] def csluDecodeSnapshot (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) : Except Checkpoint.EnvelopeError (CsluSnapshot w) :=
  Checkpoint.decodeEnvelopeExact (csluEnvelopeSpec w) (csluStateFormat w) bytes

@[expose] def csluEncodeState (w : Acorn.Wire.WireInterface)
    (s : WireState w) : Option (List UInt8) :=
  (CsluSnapshot.ofState w s).map (csluEncodeSnapshot w)

@[expose] def csluDecodeState (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) : Except Checkpoint.EnvelopeError (WireState w) :=
  (csluDecodeSnapshot w bytes).map (CsluSnapshot.toState w)

@[expose] def csluMaxEnvelopeBytes (w : Acorn.Wire.WireInterface) : Nat :=
  Checkpoint.envelopeHeaderBytes + (csluEnvelopeSpec w).maxPayloadBytes

theorem csluMaxEnvelopeBytes_eq (w : Acorn.Wire.WireInterface) :
    csluMaxEnvelopeBytes w = 20918 + 3353 * w.iface.maxActions.word.toNat := by
  unfold csluMaxEnvelopeBytes Checkpoint.envelopeHeaderBytes csluEnvelopeSpec csluMaxPayloadBytes
  dsimp only
  omega

theorem csluMaxEnvelopeBytes_le_wireEnvelope (w : Acorn.Wire.WireInterface) :
    csluMaxEnvelopeBytes w ≤ (csluWireFactory.envelope w).maxStateBytes.toNat := by
  rw [csluMaxEnvelopeBytes_eq, csluWireFactory_envelope_eq]
  unfold csluEnvelope Config.forWire csluMaxStateBytes Acorn.R2A2Cap.Config.forWire
  have hAct : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at hAct
  have hFits : 24576 + 3584 * w.iface.maxActions.word.toNat < 2 ^ 64 := by omega
  change 20918 + 3353 * w.iface.maxActions.word.toNat ≤
    (UInt64.ofNat (24576 + 3584 * w.iface.maxActions.word.toNat)).toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFits]
  omega

theorem csluEncodeSnapshot_length_le_maxEnvelopeBytes (w : Acorn.Wire.WireInterface)
    (snap : CsluSnapshot w) :
    (csluEncodeSnapshot w snap).length ≤ csluMaxEnvelopeBytes w := by
  have h := (csluEnvelopeFormat_boundedExact w).encodedBounded snap
  simpa only [csluEncodeSnapshot, Checkpoint.encodeEnvelope, csluEnvelopeFormat,
    csluEnvelopeFormat_boundedExact, csluMaxEnvelopeBytes, csluEnvelopeSpec,
    csluStateFormat_maxBytes_eq,
    Checkpoint.taggedFormat_boundedExact, Checkpoint.CodecResourceBounds.framed,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.fixedBytes,
    Checkpoint.CodecResourceBounds.wrap] using h

theorem csluEncodeSnapshot_length_le_wireEnvelope (w : Acorn.Wire.WireInterface)
    (snap : CsluSnapshot w) :
    (csluEncodeSnapshot w snap).length ≤ (csluWireFactory.envelope w).maxStateBytes.toNat :=
  Nat.le_trans (csluEncodeSnapshot_length_le_maxEnvelopeBytes w snap)
    (csluMaxEnvelopeBytes_le_wireEnvelope w)

theorem csluEncodeSnapshot_length_pos (w : Acorn.Wire.WireInterface)
    (snap : CsluSnapshot w) :
    0 < (csluEncodeSnapshot w snap).length := by
  have hHdr := Checkpoint.envelopeHeaderFormat_encode_length
    ⟨(csluEnvelopeSpec w).version, (csluEnvelopeSpec w).schemaTag,
      ((csluStateFormat w).encode snap).length.toUInt32⟩
  unfold csluEncodeSnapshot Checkpoint.encodeEnvelope Checkpoint.taggedFormat
  simp only [List.length_append]
  rw [hHdr]
  unfold Checkpoint.envelopeHeaderBytes
  omega

theorem csluEnvelope_roundtrip (w : Acorn.Wire.WireInterface) (snap : CsluSnapshot w) :
    csluDecodeSnapshot w (csluEncodeSnapshot w snap) = .ok snap :=
  Checkpoint.decodeEnvelopeExact_roundtrip (csluEnvelopeSpec w)
    (csluStateFormat_boundedExact w)
    (Nat.le_of_eq (csluStateFormat_maxBytes_eq w)) snap

theorem csluEnvelope_canonical (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) (snap : CsluSnapshot w)
    (hDec : csluDecodeSnapshot w bytes = .ok snap) :
    bytes = csluEncodeSnapshot w snap :=
  Checkpoint.decodeEnvelopeExact_canonical (csluEnvelopeSpec w)
    (csluStateFormat_boundedExact w)
    (Nat.le_of_eq (csluStateFormat_maxBytes_eq w)) bytes snap hDec

theorem csluStateLayout_has_prev_ctx :
    ∃ (ctx : Checkpoint.WireLayout.Ctx) (curPrev : Checkpoint.WireLayout),
      csluPrevLayout = Checkpoint.WireLayout.exact curPrev ∧
      curPrev.hash = 0x2fb1c452a70618cb ∧
      csluStateLayout = Checkpoint.WireLayout.exact (ctx.fill curPrev) := by
  rcases csluMetaLayout_specHash with ⟨lMeta, hMeta, _⟩
  rcases csluBankLayout_specHash with ⟨lBank, hBank, _⟩
  rcases unitStatsSnapshotLayout_specHash with ⟨lSt, hSt, _⟩
  rcases recSnapshotLayout_specHash with ⟨lRec, hRec, _⟩
  rcases propSnapshotLayout_specHash with ⟨lProp, hProp, _⟩
  rcases csluPrevLayout_specHash with ⟨lPrev, hPrev, hPrevHash⟩
  let lTail1 : Checkpoint.WireLayout :=
    .pair (.field 1 lSt) (.field 2 (.pair (.field 1 lRec) (.field 2 lProp)))
  let ctx : Checkpoint.WireLayout.Ctx :=
    .iso 0x43534c5553544131
      (.pairRight (.field 1 lMeta)
        (.pairRight (.field 2 lBank)
          (.field 3 (.pairRight (.field 1 lTail1) (.field 2 (.option .hole))))))
  refine ⟨ctx, lPrev, hPrev, hPrevHash, ?_⟩
  unfold csluStateLayout csluTailLayout
  rw [hMeta, hBank, hSt, hRec, hProp, hPrev]
  simp only [Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact, ctx, lTail1,
    Checkpoint.WireLayout.Ctx.fill]

theorem csluEnvelopeSpec_bounds (w : Acorn.Wire.WireInterface) :
    (csluEnvelopeSpec w).maxPayloadBytes =
      csluMaxPayloadBytes w.iface.maxActions.word.toNat ∧
    (csluEnvelopeSpec w).schemaTag = csluSchemaTag ∧
    (csluEnvelopeSpec w).version = csluEnvelopeVersion :=
  ⟨rfl, rfl, rfl⟩

end Acorn.Cslu
