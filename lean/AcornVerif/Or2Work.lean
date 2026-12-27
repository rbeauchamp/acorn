module

public import AcornVerif.Or2WellFormed

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

private theorem or2Bind_within {α β : Type} {first : CostedWith Or2Site α}
    {next : α → CostedWith Or2Site β} {κ : CostsOf Or2Site} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

private theorem or2Bind_within_le {α β : Type} {first : CostedWith Or2Site α}
    {next : α → CostedWith Or2Site β} {κ : CostsOf Or2Site} {a b c : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) (hle : a + b ≤ c) :
    (CostedWith.bind first next).Within κ c :=
  (or2Bind_within h1 h2).mono hle

private theorem or2Charge_within_le {α : Type} {site : Or2Site} {inner : CostedWith Or2Site α}
    {κ : CostsOf Or2Site} {a c : Nat}
    (h : inner.Within κ a) (hle : κ site + a ≤ c) :
    (CostedWith.charge site inner).Within κ c :=
  (CostedWith.charge_within h).mono hle

@[expose] def or2FoldWork (κ : CostsOf Or2Site) (n body : Nat) : Nat :=
  n * (κ .visit + body) + κ .visit

private theorem or2FoldWork_mono {κ : CostsOf Or2Site} {n1 n2 b1 b2 : Nat}
    (hn : n1 ≤ n2) (hb : b1 ≤ b2) : or2FoldWork κ n1 b1 ≤ or2FoldWork κ n2 b2 := by
  unfold or2FoldWork
  have h1 : n1 * (κ .visit + b1) ≤ n2 * (κ .visit + b2) :=
    Nat.mul_le_mul hn (Nat.add_le_add_left hb _)
  omega

private theorem or2FoldNatRec_within {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Or2Site α) (κ : CostsOf Or2Site) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (or2FoldNatRecCosted rem i acc f).Within κ (or2FoldWork κ rem bound) := by
  induction rem generalizing i acc with
  | zero =>
    unfold or2FoldNatRecCosted or2FoldWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold or2FoldNatRecCosted or2FoldWork
    have hNext := ih (i + 1) (f acc i).val
    unfold or2FoldWork at hNext
    exact or2Charge_within_le (or2Bind_within (hf acc i) hNext)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem or2FoldNat_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or2Site α) (κ : CostsOf Or2Site) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (or2FoldNatCosted n init f).Within κ (or2FoldWork κ n bound) :=
  or2FoldNatRec_within n 0 init f κ bound hf

private theorem or2Replicate_within {α : Type} (n : Nat) (v : α) (κ : CostsOf Or2Site) :
    (or2ReplicateArrayCosted n v).Within κ (Library.replicate.control (κ .visit) n) := by
  unfold or2ReplicateArrayCosted
  apply or2Bind_within_le
  · exact CostedWith.replicate_within n v κ
  · exact CostedWith.pure_within _ κ
  · dsimp only [CostSite.visit]; omega

private theorem probeChMapRec_within (chans : Array Or2ChanInfo) (chMap : Array UInt16)
    (chId : UInt64) (fuel idx : Nat) (κ : CostsOf Or2Site) :
    (probeChMapRecCosted chans chMap chId fuel idx).Within κ ((fuel + 1) * κ .chanLookup) := by
  induction fuel generalizing idx with
  | zero =>
    unfold probeChMapRecCosted
    simpa only [Nat.zero_add, Nat.one_mul] using
      CostedWith.op_within .chanLookup (⟨false, idx⟩ : ChProbeRes) κ
  | succ fuel ih =>
    unfold probeChMapRecCosted
    have hBody :
        (let slotU := getU16 chMap idx
         if slotU == chMapEmpty then CostedWith.op .chanLookup (⟨false, idx⟩ : ChProbeRes)
         else
           let slot := slotU.toNat
           let c := getChan chans slot
           if decide (slot < cMax) && c.valid && c.chId == chId then
             CostedWith.op .chanLookup (⟨true, slot⟩ : ChProbeRes)
           else probeChMapRecCosted chans chMap chId fuel ((idx + 1) % chMapSize)).Within κ
          ((fuel + 1) * κ .chanLookup) := by
      dsimp only
      split
      · exact (CostedWith.op_within .chanLookup _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · split
        · exact (CostedWith.op_within .chanLookup _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        · exact ih ((idx + 1) % chMapSize)
    exact or2Charge_within_le hBody (by rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]; omega)

private theorem insertChMapRec_within (chMap : Array UInt16) (slot : UInt16)
    (fuel idx : Nat) (κ : CostsOf Or2Site) :
    (insertChMapRecCosted chMap slot fuel idx).Within κ ((fuel + 1) * κ .chanEvict) := by
  induction fuel generalizing idx with
  | zero =>
    unfold insertChMapRecCosted
    simpa only [Nat.zero_add, Nat.one_mul] using CostedWith.op_within .chanEvict _ κ
  | succ fuel ih =>
    unfold insertChMapRecCosted
    have hBody :
        (if getU16 chMap idx == chMapEmpty then
           CostedWith.op .chanEvict (setU16 chMap idx slot)
         else insertChMapRecCosted chMap slot fuel ((idx + 1) % chMapSize)).Within κ
          ((fuel + 1) * κ .chanEvict) := by
      split
      · exact (CostedWith.op_within .chanEvict _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · exact ih ((idx + 1) % chMapSize)
    exact or2Charge_within_le hBody (by rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]; omega)

@[expose] def rebuildChMapWork (κ : CostsOf Or2Site) : Nat :=
  Library.replicate.control (κ .visit) chMapSize +
    or2FoldWork κ cMax ((chMapSize + 1) * κ .chanEvict)

private theorem rebuildChMap_within (chans : Array Or2ChanInfo) (κ : CostsOf Or2Site) :
    (rebuildChMapCosted chans).Within κ (rebuildChMapWork κ) := by
  unfold rebuildChMapCosted rebuildChMapWork
  apply or2Bind_within (or2Replicate_within chMapSize chMapEmpty κ)
  apply or2FoldNat_within
  intro m s
  exact CostedWith.ite_within
    (fun _ => insertChMapRec_within m s.toUInt16 chMapSize _ κ)
    (fun _ => (CostedWith.op_within .chanEvict m κ).mono (by
      unfold chMapSize; rw [Nat.add_mul, Nat.one_mul]; omega))

@[expose] def evictChanWork (κ : CostsOf Or2Site) : Nat :=
  or2FoldWork κ cMax (κ .chanEvict) + κ .chanEvict +
    or2FoldWork κ pPair (κ .chanEvict) + rebuildChMapWork κ + κ .chanEvict

private theorem findEvictChanVictim_within (chans : Array Or2ChanInfo) (κ : CostsOf Or2Site) :
    (findEvictChanVictimCosted chans).Within κ (or2FoldWork κ cMax (κ .chanEvict) + κ .chanEvict) := by
  unfold findEvictChanVictimCosted
  apply or2Bind_within
  · exact or2FoldNat_within cMax _ _ κ (κ .chanEvict) (fun _ _ => CostedWith.op_within .chanEvict _ κ)
  · exact CostedWith.op_within .chanEvict _ κ

private theorem invalidatePairsForSlot_within (pairs : Array Or2PairSlot) (slot : UInt16)
    (κ : CostsOf Or2Site) :
    (invalidatePairsForSlotCosted pairs slot).Within κ (or2FoldWork κ pPair (κ .chanEvict)) := by
  unfold invalidatePairsForSlotCosted
  exact or2FoldNat_within pPair pairs _ κ (κ .chanEvict) (fun _ _ => CostedWith.op_within .chanEvict _ κ)

private theorem evictAndInsertChan_within (chan : Or2ChanBank) (pair : Or2PairBank)
    (stepIdx chId : UInt64) (κ : CostsOf Or2Site) :
    (evictAndInsertChanCosted chan pair stepIdx chId).Within κ (evictChanWork κ) := by
  unfold evictAndInsertChanCosted evictChanWork
  apply or2Bind_within_le (findEvictChanVictim_within chan.chans κ)
  · apply or2Bind_within (invalidatePairsForSlot_within pair.pairs _ κ)
    apply or2Bind_within (rebuildChMap_within _ κ)
    exact CostedWith.op_within .chanEvict _ κ
  · omega

@[expose] def findOrAllocChanWork (κ : CostsOf Or2Site) : Nat :=
  (chMapSize + 1) * κ .chanLookup + (κ .chanLookup + evictChanWork κ)

private theorem findOrAllocChan_within (chan : Or2ChanBank) (pair : Or2PairBank)
    (stepIdx chId : UInt64) (κ : CostsOf Or2Site) :
    (findOrAllocChanCosted chan pair stepIdx chId).Within κ (findOrAllocChanWork κ) := by
  unfold findOrAllocChanCosted findOrAllocChanWork
  apply or2Bind_within (probeChMapRec_within chan.chans chan.chMap chId chMapSize _ κ)
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .chanLookup _ κ).mono (Nat.le_add_right _ _)
  · intro _
    apply CostedWith.ite_within
    · intro _; exact (CostedWith.op_within .chanLookup _ κ).mono (Nat.le_add_right _ _)
    · intro _; exact (evictAndInsertChan_within chan pair stepIdx chId κ).mono (Nat.le_add_left _ _)

private theorem gcd64Rec_within (fuel : Nat) (a b : UInt64) (κ : CostsOf Or2Site) :
    (gcd64RecCosted fuel a b).Within κ ((fuel + 1) * κ .pairAssign) := by
  induction fuel generalizing a b with
  | zero =>
    unfold gcd64RecCosted
    simpa only [Nat.zero_add, Nat.one_mul] using CostedWith.op_within .pairAssign a κ
  | succ fuel ih =>
    unfold gcd64RecCosted
    have hBody :
        (if b == 0 then CostedWith.op .pairAssign a
         else gcd64RecCosted fuel b (a % b)).Within κ ((fuel + 1) * κ .pairAssign) := by
      split
      · exact (CostedWith.op_within .pairAssign a κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · exact ih b (a % b)
    exact or2Charge_within_le hBody (by rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]; omega)

@[expose] def findCoprimeStrideWork (κ : CostsOf Or2Site) (fuel : Nat) : Nat :=
  fuel * ((or2GcdFuel + 2) * κ .pairAssign) + κ .pairAssign

private theorem findCoprimeStrideRec_within (totalPairs : UInt64) (fuel : Nat) (stride : UInt64)
    (κ : CostsOf Or2Site) :
    (findCoprimeStrideRecCosted totalPairs fuel stride).Within κ (findCoprimeStrideWork κ fuel) := by
  induction fuel generalizing stride with
  | zero =>
    unfold findCoprimeStrideRecCosted findCoprimeStrideWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .pairAssign (1 : UInt64) κ
  | succ fuel ih =>
    unfold findCoprimeStrideRecCosted findCoprimeStrideWork
    have hNext := ih (if totalPairs ≤ stride + 1 then 1 else stride + 1)
    unfold findCoprimeStrideWork at hNext
    apply or2Charge_within_le
    · apply or2Bind_within (gcd64Rec_within or2GcdFuel stride totalPairs κ)
      apply CostedWith.ite_within
      · intro _; exact (CostedWith.op_within .pairAssign stride κ).mono
          (Nat.le_add_left _ (fuel * ((or2GcdFuel + 2) * κ .pairAssign)))
      · intro _; exact hNext
    · have h1 : (fuel + 1) * ((or2GcdFuel + 2) * κ .pairAssign) =
          fuel * ((or2GcdFuel + 2) * κ .pairAssign) + (or2GcdFuel + 2) * κ .pairAssign := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : (or2GcdFuel + 1) * κ .pairAssign = or2GcdFuel * κ .pairAssign + κ .pairAssign := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (or2GcdFuel + 2) * κ .pairAssign = or2GcdFuel * κ .pairAssign + 2 * κ .pairAssign := by
        rw [Nat.add_mul]
      omega

private theorem decodePairRec_within (k : UInt64) (fuel : Nat) (lo hi : UInt32)
    (κ : CostsOf Or2Site) :
    (decodePairRecCosted k fuel lo hi).Within κ ((fuel + 1) * κ .pairAssign) := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold decodePairRecCosted
    simpa only [Nat.zero_add, Nat.one_mul] using CostedWith.op_within .pairAssign _ κ
  | succ fuel ih =>
    unfold decodePairRecCosted
    have hBody :
        (if hi ≤ lo then
           let tri := (lo.toUInt64 * (lo - 1).toUInt64) / 2
           let a := if tri ≤ k then (k - tri).toUInt16 else 0
           let aSafe := if a.toNat < cMax then a else 0
           let bSafe := if lo.toNat < cMax then lo.toUInt16 else 0
           CostedWith.op .pairAssign (⟨aSafe, bSafe⟩ : PairDecodeRes)
         else
           let mid := (lo + hi + 1) >>> 1
           let tri := (mid.toUInt64 * (mid - 1).toUInt64) / 2
           if tri ≤ k then decodePairRecCosted k fuel mid hi
           else decodePairRecCosted k fuel lo (mid - 1)).Within κ ((fuel + 1) * κ .pairAssign) := by
      split
      · exact (CostedWith.op_within .pairAssign _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · dsimp only
        split
        · exact ih _ hi
        · exact ih lo _
    exact or2Charge_within_le hBody (by rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]; omega)

@[expose] def isPairActiveWork (κ : CostsOf Or2Site) : Nat :=
  or2FoldWork κ pPair (κ .pairAssign)

private theorem isPairActive_within (pairs : Array Or2PairSlot) (a b : UInt16)
    (κ : CostsOf Or2Site) :
    (isPairActiveCosted pairs a b).Within κ (isPairActiveWork κ) := by
  unfold isPairActiveCosted isPairActiveWork
  exact or2FoldNat_within pPair false _ κ (κ .pairAssign)
    (fun _ _ => CostedWith.op_within .pairAssign _ κ)

@[expose] def tryAssignPairWork (κ : CostsOf Or2Site) (fuel : Nat) : Nat :=
  fuel * ((or2DecodePairFuel + 2) * κ .pairAssign + isPairActiveWork κ) + κ .pairAssign

private theorem tryAssignPairRec_within (pIdx nChans : Nat) (totalPairs stride : UInt64)
    (fuel : Nat) (pairs : Array Or2PairSlot) (cursor : UInt64) (κ : CostsOf Or2Site) :
    (tryAssignPairRecCosted pIdx nChans totalPairs stride fuel pairs cursor).Within κ
      (tryAssignPairWork κ fuel) := by
  induction fuel generalizing cursor with
  | zero =>
    unfold tryAssignPairRecCosted tryAssignPairWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .pairAssign _ κ
  | succ fuel ih =>
    unfold tryAssignPairRecCosted tryAssignPairWork
    have hNext := ih (if totalPairs == 0 then 0 else (cursor + stride) % totalPairs)
    unfold tryAssignPairWork at hNext
    apply or2Charge_within_le
    · apply or2Bind_within (decodePairRec_within _ or2DecodePairFuel 1 (nChans - 1).toUInt32 κ)
      apply or2Bind_within (isPairActive_within pairs _ _ κ)
      apply CostedWith.ite_within
      · intro _; exact hNext
      · intro _; exact (CostedWith.op_within .pairAssign _ κ).mono (Nat.le_add_left _ _)
    · have h1 : (fuel + 1) * ((or2DecodePairFuel + 2) * κ .pairAssign + isPairActiveWork κ) =
          fuel * ((or2DecodePairFuel + 2) * κ .pairAssign + isPairActiveWork κ) +
            ((or2DecodePairFuel + 2) * κ .pairAssign + isPairActiveWork κ) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : (or2DecodePairFuel + 1) * κ .pairAssign =
          or2DecodePairFuel * κ .pairAssign + κ .pairAssign := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (or2DecodePairFuel + 2) * κ .pairAssign =
          or2DecodePairFuel * κ .pairAssign + 2 * κ .pairAssign := by
        rw [Nat.add_mul]
      omega

@[expose] def assignNextPairWork (κ : CostsOf Or2Site) : Nat :=
  findCoprimeStrideWork κ or2CoprimeFuel + tryAssignPairWork κ (pPair + 16) + κ .pairAssign

private theorem assignNextPair_within (pair : Or2PairBank) (pIdx nChans : Nat)
    (κ : CostsOf Or2Site) :
    (assignNextPairCosted pair pIdx nChans).Within κ (assignNextPairWork κ) := by
  unfold assignNextPairCosted assignNextPairWork
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .pairAssign pair κ).mono (Nat.le_add_left _ _)
  · intro _
    apply CostedWith.ite_within
    · intro _; exact (CostedWith.op_within .pairAssign pair κ).mono (Nat.le_add_left _ _)
    · intro _
      apply or2Bind_within_le (findCoprimeStrideRec_within _ or2CoprimeFuel _ κ)
        (b := tryAssignPairWork κ (pPair + 16) + κ .pairAssign)
      · apply or2Bind_within
        · refine (tryAssignPairRec_within pIdx _ _ _ _ pair.pairs pair.pairCursor κ).mono ?_
          unfold tryAssignPairWork
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) _
        · exact CostedWith.op_within .pairAssign _ κ
      · omega

@[expose] def updateBaselineWork (κ : CostsOf Or2Site) (scalCount : Nat) : Nat :=
  or2FoldWork κ scalCount (κ .scalarOp) + or2FoldWork κ scalCount (κ .scalarOp) + κ .scalarOp

private theorem updateBaseline_within (cfg : Or2Config) (base : Or2BaseState)
    (prevScal : Array Binary32) (pa : Nat) (rewNorm : Binary32) (κ : CostsOf Or2Site) :
    (updateBaselineCosted cfg base prevScal pa rewNorm).Within κ
      (updateBaselineWork κ cfg.scalCount) := by
  unfold updateBaselineCosted updateBaselineWork computeSNormAndHatY0Costed updateBaseBsCosted
  apply or2Bind_within_le
    (or2FoldNat_within cfg.scalCount _ _ κ (κ .scalarOp) (fun _ _ => CostedWith.op_within .scalarOp _ κ))
  · apply or2Bind_within
      (or2FoldNat_within cfg.scalCount _ _ κ (κ .scalarOp) (fun _ _ => CostedWith.op_within .scalarOp _ κ))
    exact CostedWith.op_within .scalarOp _ κ
  · omega

@[expose] def updateChanCellWork (κ : CostsOf Or2Site) (scalCount : Nat) : Nat :=
  or2FoldWork κ scalCount (κ .chanPredict) + or2FoldWork κ scalCount (κ .chanPredict) +
    κ .chanPredict

private theorem updateOneChanPred_within (cfg : Or2Config) (acc : ChanPredLoopAcc)
    (pt : Or2PrevTok) (prevScal : Array Binary32) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) (κ : CostsOf Or2Site) :
    (updateOneChanPredCosted cfg acc pt prevScal stepIdx pa ctx).Within κ
      (updateChanCellWork κ cfg.scalCount + κ .chanPredict) := by
  unfold updateOneChanPredCosted updateChanCellWork
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .chanPredict acc κ).mono (Nat.le_add_left _ _)
  · intro _
    apply or2Bind_within
    · apply CostedWith.ite_within
      · intro _
        unfold updateChanCellHitCosted evalChanCellHatYCosted updateChanCellMusHitCosted
        apply or2Bind_within_le
          (or2FoldNat_within cfg.scalCount _ _ κ (κ .chanPredict)
            (fun _ _ => CostedWith.op_within .chanPredict _ κ))
        · apply or2Bind_within
            (or2FoldNat_within cfg.scalCount _ _ κ (κ .chanPredict)
              (fun _ _ => CostedWith.op_within .chanPredict _ κ))
          exact CostedWith.op_within .chanPredict _ κ
        · omega
      · intro _
        unfold updateChanCellMissCosted
        apply or2Bind_within_le
        · exact or2FoldNat_within cfg.scalCount _ _ κ (κ .chanPredict)
            (fun _ _ => CostedWith.op_within .chanPredict _ κ)
        · exact CostedWith.op_within .chanPredict _ κ
        · omega
    · exact CostedWith.op_within .chanPredict _ κ

@[expose] def updateChanPredictorsWork (κ : CostsOf Or2Site) (tokLen scalCount : Nat) : Nat :=
  3 * Library.replicate.control (κ .visit) cMax +
    or2FoldWork κ tokLen (updateChanCellWork κ scalCount + κ .chanPredict) + κ .chanPredict

private theorem updateChanPredictors_within (cfg : Or2Config) (chan : Or2ChanBank)
    (prevToks : Array Or2PrevTok) (prevScal : Array Binary32) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) (κ : CostsOf Or2Site) :
    (updateChanPredictorsCosted cfg chan prevToks prevScal stepIdx pa ctx).Within κ
      (updateChanPredictorsWork κ prevToks.size cfg.scalCount) := by
  unfold updateChanPredictorsCosted updateChanPredictorsWork
  apply or2Bind_within_le (or2Replicate_within cMax false κ)
  · apply or2Bind_within (or2Replicate_within cMax (0 : UInt64) κ)
    apply or2Bind_within (or2Replicate_within cMax PortableTrig.zero64 κ)
    apply or2Bind_within
      (or2FoldNat_within prevToks.size _ _ κ (updateChanCellWork κ cfg.scalCount + κ .chanPredict)
        (fun acc k => updateOneChanPred_within cfg acc (getTok prevToks k) prevScal stepIdx pa ctx κ))
    exact CostedWith.op_within .chanPredict _ κ
  · omega

private theorem insertTopKChanRec_within (chans : Array Or2ChanInfo) (arr : Array UInt16)
    (cand : UInt16) (zCand : Binary64) (rem i : Nat) (out : Array UInt16) (ins : Bool)
    (κ : CostsOf Or2Site) :
    (insertTopKChanRecCosted chans arr cand zCand rem i out ins).Within κ
      ((rem + 1) * κ .admitRefresh) := by
  induction rem generalizing i out ins with
  | zero =>
    unfold insertTopKChanRecCosted
    simpa only [Nat.zero_add, Nat.one_mul] using CostedWith.op_within .admitRefresh out κ
  | succ rem ih =>
    unfold insertTopKChanRecCosted
    have hBody :
        (if out.size ≥ kSingMax then
           CostedWith.op .admitRefresh out
         else if i < arr.size then
           let cur := getU16 arr i
           let zCur := (getChan chans cur.toNat).z
           if !ins && zBeats zCand zCur cand cur then
             let out1 := out.push cand
             if out1.size ≥ kSingMax then CostedWith.op .admitRefresh out1
             else insertTopKChanRecCosted chans arr cand zCand rem (i + 1) (out1.push cur) true
           else
             insertTopKChanRecCosted chans arr cand zCand rem (i + 1) (out.push cur) ins
         else
           let out1 := if !ins then out.push cand else out
           CostedWith.op .admitRefresh out1).Within κ ((rem + 1) * κ .admitRefresh) := by
      split
      · exact (CostedWith.op_within .admitRefresh out κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · split
        · dsimp only
          split
          · split
            · exact (CostedWith.op_within .admitRefresh _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            · exact ih (i + 1) _ true
          · exact ih (i + 1) _ ins
        · exact (CostedWith.op_within .admitRefresh _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact or2Charge_within_le hBody (by rw [Nat.add_mul (rem + 1) 1, Nat.one_mul]; omega)

private theorem selectTopKChans_size_le (chans : Array Or2ChanInfo) (raw : Array UInt16) :
    (selectTopKChansCosted chans raw).val.size ≤ kSingMax := by
  unfold selectTopKChansCosted
  refine or2FoldNatCosted_const_inv (fun (top : Array UInt16) => top.size ≤ kSingMax) raw.size _ _
    (Nat.zero_le _) ?_
  intro k top _ _
  have hIns : ∀ (rem i : Nat) (out : Array UInt16) (ins : Bool), out.size ≤ kSingMax →
      (insertTopKChanRecCosted chans top (getU16 raw k) (getChan chans (getU16 raw k).toNat).z
        rem i out ins).val.size ≤ kSingMax := by
    intro rem
    induction rem with
    | zero => intro i out ins h; unfold insertTopKChanRecCosted; rw [CostedWith.op_val]; exact h
    | succ rem ih =>
      intro i out ins h; unfold insertTopKChanRecCosted; rw [CostedWith.charge_val]
      split
      · rw [CostedWith.op_val]; exact h
      · split
        · dsimp only
          split
          · split
            · rw [CostedWith.op_val, Array.size_push]; omega
            · exact ih _ _ _ (by rw [Array.size_push]; omega)
          · exact ih _ _ _ (by rw [Array.size_push]; omega)
        · rw [CostedWith.op_val]
          split
          · rw [Array.size_push]; omega
          · exact h
  exact hIns (kSingMax + 1) 0 (Array.mkEmpty kSingMax) false (Nat.zero_le _)

@[expose] def refreshAdmittedChansWork (κ : CostsOf Or2Site) : Nat :=
  or2FoldWork κ cMax (κ .admitRefresh) +
    or2FoldWork κ cMax ((kSingMax + 2) * κ .admitRefresh) +
    or2FoldWork κ cMax (κ .admitRefresh) +
    or2FoldWork κ kSingMax (κ .admitRefresh) + κ .admitRefresh

private theorem refreshAdmittedChans_within (chan : Or2ChanBank) (κ : CostsOf Or2Site) :
    (refreshAdmittedChansCosted chan).Within κ (refreshAdmittedChansWork κ) := by
  let nBound := min cMax chan.nChans.toNat
  have hnLe : nBound ≤ cMax := Nat.min_le_left _ _
  have hBody : ∀ (tauCh64 : Binary64),
      (CostedWith.bind
        (or2FoldNatCosted nBound (chan.chans, Array.mkEmpty nBound) fun (curChans, rawAdm) s =>
          let c := getChan curChans s
          let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
          let chans' := setChan curChans s { c with admitted := adm }
          let raw' := if adm then rawAdm.push s.toUInt16 else rawAdm
          CostedWith.op .admitRefresh (chans', raw'))
        fun (chans1, rawAdm) =>
          CostedWith.ite (decide (rawAdm.size ≤ kSingMax))
            (fun _ =>
              CostedWith.op .admitRefresh
                (Or2ChanBank.mk chans1 chan.chMap chan.nChans chan.chCellTag chan.chCellGen
                  chan.chCellLru chan.chCellMu0 chan.chCellMus rawAdm))
            (fun _ =>
              CostedWith.bind (selectTopKChansCosted chans1 rawAdm) fun topK =>
                CostedWith.bind
                  (or2FoldNatCosted rawAdm.size chans1 fun curChans k =>
                    let sl := (getU16 rawAdm k).toNat
                    let c := getChan curChans sl
                    CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := false }))
                  fun chans2 =>
                    CostedWith.bind
                      (or2FoldNatCosted topK.size chans2 fun curChans k =>
                        let sl := (getU16 topK k).toNat
                        let c := getChan curChans sl
                        CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := true }))
                      fun chans3 =>
                        CostedWith.op .admitRefresh
                          (Or2ChanBank.mk chans3 chan.chMap chan.nChans chan.chCellTag chan.chCellGen
                            chan.chCellLru chan.chCellMu0 chan.chCellMus topK))).Within κ
        (refreshAdmittedChansWork κ) := by
    intro tauCh64
    unfold refreshAdmittedChansWork
    have hRawSz :
        (or2FoldNatCosted nBound (chan.chans, Array.mkEmpty nBound) fun (curChans, rawAdm) s =>
          let c := getChan curChans s
          let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
          let chans' := setChan curChans s { c with admitted := adm }
          let raw' := if adm then rawAdm.push s.toUInt16 else rawAdm
          CostedWith.op .admitRefresh (chans', raw')).val.2.size ≤ cMax := by
      have hInv :
          (or2FoldNatCosted nBound (chan.chans, Array.mkEmpty nBound) fun (curChans, rawAdm) s =>
            let c := getChan curChans s
            let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
            let chans' := setChan curChans s { c with admitted := adm }
            let raw' := if adm then rawAdm.push s.toUInt16 else rawAdm
            CostedWith.op .admitRefresh (chans', raw')).val.2.size ≤ nBound := by
        refine or2FoldNatCosted_inv (fun i (p : Array Or2ChanInfo × Array UInt16) => p.2.size ≤ i)
          nBound (chan.chans, Array.mkEmpty nBound) _ (Nat.le_refl 0) ?_
        intro i ⟨chs, raw⟩ _ hi
        rw [CostedWith.op_val]
        dsimp only at hi ⊢
        split
        · rw [Array.size_push]; omega
        · omega
      exact Nat.le_trans hInv hnLe
    apply or2Bind_within_le
      ((or2FoldNat_within nBound _ _ κ (κ .admitRefresh)
        (fun _ _ => CostedWith.op_within .admitRefresh _ κ)).mono (or2FoldWork_mono hnLe (Nat.le_refl _)))
      (b := or2FoldWork κ cMax ((kSingMax + 2) * κ .admitRefresh) +
        or2FoldWork κ cMax (κ .admitRefresh) +
        or2FoldWork κ kSingMax (κ .admitRefresh) + κ .admitRefresh)
    · apply CostedWith.ite_within
      · intro _
        refine (CostedWith.op_within .admitRefresh _ κ).mono ?_
        omega
      · intro _
        apply or2Bind_within_le
          (by
            unfold selectTopKChansCosted
            exact (or2FoldNat_within _ _ _ κ ((kSingMax + 2) * κ .admitRefresh)
              (fun top k => insertTopKChanRec_within _ top _ _ (kSingMax + 1) 0 _ false κ)).mono
              (or2FoldWork_mono hRawSz (Nat.le_refl _)))
        · apply or2Bind_within
            ((or2FoldNat_within _ _ _ κ (κ .admitRefresh)
              (fun _ _ => CostedWith.op_within .admitRefresh _ κ)).mono
              (or2FoldWork_mono hRawSz (Nat.le_refl _)))
          apply or2Bind_within
            ((or2FoldNat_within _ _ _ κ (κ .admitRefresh)
              (fun _ _ => CostedWith.op_within .admitRefresh _ κ)).mono
              (or2FoldWork_mono (selectTopKChans_size_le _ _) (Nat.le_refl _)))
          exact CostedWith.op_within .admitRefresh _ κ
        · omega
    · omega
  unfold refreshAdmittedChansCosted
  exact hBody _

private theorem insertTopKPairRec_within (pairs : Array Or2PairSlot) (arr : Array UInt16)
    (cand : UInt16) (zCand : Binary64) (rem i : Nat) (out : Array UInt16) (ins : Bool)
    (κ : CostsOf Or2Site) :
    (insertTopKPairRecCosted pairs arr cand zCand rem i out ins).Within κ
      ((rem + 1) * κ .admitRefresh) := by
  induction rem generalizing i out ins with
  | zero =>
    unfold insertTopKPairRecCosted
    simpa only [Nat.zero_add, Nat.one_mul] using CostedWith.op_within .admitRefresh out κ
  | succ rem ih =>
    unfold insertTopKPairRecCosted
    have hBody :
        (if out.size ≥ kPairMax then
           CostedWith.op .admitRefresh out
         else if i < arr.size then
           let cur := getU16 arr i
           let zCur := (getPair pairs cur.toNat).z
           if !ins && zBeats zCand zCur cand cur then
             let out1 := out.push cand
             if out1.size ≥ kPairMax then CostedWith.op .admitRefresh out1
             else insertTopKPairRecCosted pairs arr cand zCand rem (i + 1) (out1.push cur) true
           else
             insertTopKPairRecCosted pairs arr cand zCand rem (i + 1) (out.push cur) ins
         else
           let out1 := if !ins then out.push cand else out
           CostedWith.op .admitRefresh out1).Within κ ((rem + 1) * κ .admitRefresh) := by
      split
      · exact (CostedWith.op_within .admitRefresh out κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · split
        · dsimp only
          split
          · split
            · exact (CostedWith.op_within .admitRefresh _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            · exact ih (i + 1) _ true
          · exact ih (i + 1) _ ins
        · exact (CostedWith.op_within .admitRefresh _ κ).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact or2Charge_within_le hBody (by rw [Nat.add_mul (rem + 1) 1, Nat.one_mul]; omega)

private theorem selectTopKPairs_size_le (pairs : Array Or2PairSlot) (rawAdm : Array UInt16) :
    (selectTopKPairsCosted pairs rawAdm).val.size ≤ kPairMax := by
  unfold selectTopKPairsCosted
  refine or2FoldNatCosted_const_inv (fun (top : Array UInt16) => top.size ≤ kPairMax) rawAdm.size _ _
    (Nat.zero_le _) ?_
  intro k top _ _
  have hIns : ∀ (rem i : Nat) (out : Array UInt16) (ins : Bool), out.size ≤ kPairMax →
      (insertTopKPairRecCosted pairs top (getU16 rawAdm k)
        (getPair pairs (getU16 rawAdm k).toNat).z rem i out ins).val.size ≤ kPairMax := by
    intro rem
    induction rem with
    | zero => intro i out ins h; unfold insertTopKPairRecCosted; rw [CostedWith.op_val]; exact h
    | succ rem ih =>
      intro i out ins h; unfold insertTopKPairRecCosted; rw [CostedWith.charge_val]
      split
      · rw [CostedWith.op_val]; exact h
      · split
        · dsimp only
          split
          · split
            · rw [CostedWith.op_val, Array.size_push]; omega
            · exact ih _ _ _ (by rw [Array.size_push]; omega)
          · exact ih _ _ _ (by rw [Array.size_push]; omega)
        · rw [CostedWith.op_val]
          split
          · rw [Array.size_push]; omega
          · exact h
  exact hIns (kPairMax + 1) 0 (Array.mkEmpty kPairMax) false (Nat.zero_le _)

@[expose] def capAdmittedPairsWork (κ : CostsOf Or2Site) : Nat :=
  or2FoldWork κ pPair ((kPairMax + 2) * κ .admitRefresh) +
    or2FoldWork κ pPair (κ .admitRefresh) +
    or2FoldWork κ kPairMax (κ .admitRefresh) + κ .admitRefresh

private theorem capAdmittedPairs_within (pair : Or2PairBank) (rawAdm : Array UInt16)
    (hRawSz : rawAdm.size ≤ pPair) (κ : CostsOf Or2Site) :
    (capAdmittedPairsCosted pair rawAdm).Within κ (capAdmittedPairsWork κ) := by
  unfold capAdmittedPairsCosted capAdmittedPairsWork
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .admitRefresh _ κ).mono (Nat.le_add_left _ _)
  · intro _
    apply or2Bind_within_le
      (by
        unfold selectTopKPairsCosted
        exact (or2FoldNat_within rawAdm.size _ _ κ ((kPairMax + 2) * κ .admitRefresh)
          (fun top k => insertTopKPairRec_within pair.pairs top _ _ (kPairMax + 1) 0 _ false κ)).mono
          (or2FoldWork_mono hRawSz (Nat.le_refl _)))
    · apply or2Bind_within
        ((or2FoldNat_within rawAdm.size pair.pairs _ κ (κ .admitRefresh)
          (fun _ _ => CostedWith.op_within .admitRefresh _ κ)).mono
          (or2FoldWork_mono hRawSz (Nat.le_refl _)))
      apply or2Bind_within
        ((or2FoldNat_within (selectTopKPairsCosted pair.pairs rawAdm).val.size _ _ κ (κ .admitRefresh)
          (fun _ _ => CostedWith.op_within .admitRefresh _ κ)).mono
          (or2FoldWork_mono (selectTopKPairs_size_le pair.pairs rawAdm) (Nat.le_refl _)))
      exact CostedWith.op_within .admitRefresh _ κ
    · omega

@[expose] def updatePairStepWork (κ : CostsOf Or2Site) : Nat :=
  (assignNextPairWork κ + κ .pairPredict) + (assignNextPairWork κ + κ .pairPredict)

private theorem updateOnePairStep_within (chans : Array Or2ChanInfo) (scratch : ChanPredScratch)
    (nBound totalPairs : Nat) (tauPr64 : Binary64) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) (acc : PairLoopAcc) (p : Nat) (κ : CostsOf Or2Site) :
    (updateOnePairStepCosted chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p).Within κ
      (updatePairStepWork κ) := by
  unfold updateOnePairStepCosted updatePairStepWork
  apply or2Bind_within
  · apply CostedWith.ite_within
    · intro _; exact (assignNextPair_within acc.pair p nBound κ).mono (Nat.le_add_right _ _)
    · intro _; exact (CostedWith.op_within .pairPredict acc.pair κ).mono (Nat.le_add_left _ _)
  · apply CostedWith.ite_within
    · intro _; exact (CostedWith.op_within .pairPredict _ κ).mono (Nat.le_add_left _ _)
    · intro _
      apply CostedWith.ite_within
      · intro _; exact (CostedWith.op_within .pairPredict _ κ).mono (Nat.le_add_left _ _)
      · intro _
        apply CostedWith.ite_within
        · intro _
          apply or2Bind_within (assignNextPair_within _ p nBound κ)
          exact CostedWith.op_within .pairPredict _ κ
        · intro _; exact (CostedWith.op_within .pairPredict _ κ).mono (Nat.le_add_left _ _)

private theorem updateOnePairStep_rawAdm_le (chans : Array Or2ChanInfo) (scratch : ChanPredScratch)
    (nBound totalPairs : Nat) (tauPr64 : Binary64) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) (acc : PairLoopAcc) (p : Nat) :
    (updateOnePairStepCosted chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p).val.rawAdm.size ≤
      acc.rawAdm.size + 1 := by
  have hAfter : ∀ (b1 b2 b3 : Bool) (pair1 pair2 pair3 : Or2PairBank),
      (CostedWith.ite b1
        (fun _ => CostedWith.op Or2Site.pairPredict ({ pair := pair1, rawAdm := acc.rawAdm } : PairLoopAcc))
        (fun _ => CostedWith.ite b2
          (fun _ => CostedWith.op Or2Site.pairPredict ({ pair := pair2, rawAdm := acc.rawAdm.push p.toUInt16 } : PairLoopAcc))
          (fun _ => CostedWith.ite b3
            (fun _ => CostedWith.bind (assignNextPairCosted pair2 p nBound) fun pair4 =>
              CostedWith.op Or2Site.pairPredict ({ pair := pair4, rawAdm := acc.rawAdm } : PairLoopAcc))
            (fun _ => CostedWith.op Or2Site.pairPredict ({ pair := pair3, rawAdm := acc.rawAdm } : PairLoopAcc))))).val.rawAdm.size ≤
        acc.rawAdm.size + 1 := by
    intro b1 b2 b3 pair1 pair2 pair3
    rw [CostedWith.ite_val]
    cases b1 with
    | true => simp only [↓reduceIte, CostedWith.op_val]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.ite_val]
      cases b2 with
      | true => simp only [↓reduceIte, CostedWith.op_val, Array.size_push]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases b3 with
        | true => simp only [↓reduceIte, or2CostedBind_val, CostedWith.op_val]; omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]; omega
  unfold updateOnePairStepCosted
  rw [or2CostedBind_val]
  exact hAfter _ _ _ _ _ _

@[expose] def updatePairPredictorsWork (κ : CostsOf Or2Site) : Nat :=
  or2FoldWork κ pPair (updatePairStepWork κ) + capAdmittedPairsWork κ + κ .pairPredict

private theorem updatePairPredictors_within (cfg : Or2Config) (chan : Or2ChanBank)
    (pair : Or2PairBank) (scratch : ChanPredScratch) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) (κ : CostsOf Or2Site) :
    (updatePairPredictorsCosted cfg chan pair scratch stepIdx pa ctx).Within κ
      (updatePairPredictorsWork κ) := by
  unfold updatePairPredictorsCosted updatePairPredictorsWork
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .pairPredict _ κ).mono (Nat.le_add_left _ _)
  · intro _
    let nBound := min cMax chan.nChans.toNat
    let totalPairs := nBound * (nBound - 1) / 2
    have hBody : ∀ (tauPr64 : Binary64),
        (CostedWith.bind
          (or2FoldNatCosted pPair { pair := pair, rawAdm := Array.mkEmpty pPair } fun acc p =>
            updateOnePairStepCosted chan.chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p)
          fun res => capAdmittedPairsCosted res.pair res.rawAdm).Within κ
          (or2FoldWork κ pPair (updatePairStepWork κ) + capAdmittedPairsWork κ + κ .pairPredict) := by
      intro tauPr64
      have hRawSz :
          (or2FoldNatCosted pPair { pair := pair, rawAdm := Array.mkEmpty pPair } fun acc p =>
            updateOnePairStepCosted chan.chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p).val.rawAdm.size ≤
            pPair := by
        refine or2FoldNatCosted_inv (fun i (acc : PairLoopAcc) => acc.rawAdm.size ≤ i)
          pPair _ _ (Nat.le_refl 0) ?_
        intro p acc _ hLe
        have hStep := updateOnePairStep_rawAdm_le chan.chans scratch nBound totalPairs tauPr64
          stepIdx pa ctx acc p
        omega
      apply or2Bind_within_le
        (or2FoldNat_within pPair _ _ κ (updatePairStepWork κ)
          (fun acc p => updateOnePairStep_within chan.chans scratch nBound totalPairs tauPr64
            stepIdx pa ctx acc p κ))
        (capAdmittedPairs_within _ _ hRawSz κ)
      omega
    exact hBody _

@[expose] def allocLookupWork (κ : CostsOf Or2Site) (actCount basisDim : Nat) : Nat :=
  or2FoldWork κ (actCount * basisDim) (κ .allocLookup) + κ .allocLookup

private theorem allocLookupOrEvict_within (cfg : Or2Config) (alloc : Or2AllocTable)
    (stepIdx keyHash : UInt64) (κ : CostsOf Or2Site) :
    (allocLookupOrEvictCosted cfg alloc stepIdx keyHash).Within κ
      (allocLookupWork κ cfg.actCount cfg.basisDim) := by
  unfold allocLookupOrEvictCosted allocLookupWork resetAllocEntryCosted
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .allocLookup _ κ).mono (Nat.le_add_left _ _)
  · intro _
    apply or2Bind_within
      (or2FoldNat_within (cfg.actCount * cfg.basisDim) _ _ κ (κ .allocLookup)
        (fun _ _ => CostedWith.op_within .allocLookup _ κ))
    exact CostedWith.op_within .allocLookup _ κ

@[expose] def pushKeyFeatsWork (κ : CostsOf Or2Site) (actCount basisDim scalCount : Nat) : Nat :=
  allocLookupWork κ actCount basisDim +
    (or2FoldWork κ scalCount (κ .featExtract) + κ .featExtract)

private theorem pushKeyFeats_within (cfg : Or2Config) (alloc : Or2AllocTable)
    (feats : Array Or2ActiveFeat) (curScal : Array Binary32) (stepIdx keyHash : UInt64)
    (κ : CostsOf Or2Site) :
    (pushKeyFeatsCosted cfg alloc feats curScal stepIdx keyHash).Within κ
      (pushKeyFeatsWork κ cfg.actCount cfg.basisDim cfg.scalCount) := by
  unfold pushKeyFeatsCosted pushKeyFeatsWork
  apply or2Bind_within (allocLookupOrEvict_within cfg alloc stepIdx keyHash κ)
  apply CostedWith.ite_within
  · intro _
    apply or2Bind_within
      (or2FoldNat_within cfg.scalCount _ _ κ (κ .featExtract)
        (fun _ _ => CostedWith.op_within .featExtract _ κ))
    exact CostedWith.op_within .featExtract _ κ
  · intro _; exact (CostedWith.op_within .featExtract _ κ).mono (Nat.le_add_left _ _)

@[expose] def extractActiveFeatsWork (κ : CostsOf Or2Site) (actCount basisDim scalCount : Nat) : Nat :=
  or2FoldWork κ kSingMax (pushKeyFeatsWork κ actCount basisDim scalCount + κ .featExtract) +
    or2FoldWork κ kPairMax (pushKeyFeatsWork κ actCount basisDim scalCount + κ .featExtract) +
    κ .featExtract

private theorem extractActiveFeats_within (cfg : Or2Config) (st : Or2State)
    (curPresent : Array Bool) (curSlotVal : Array UInt64) (curScal : Array Binary32)
    (κ : CostsOf Or2Site) :
    (extractActiveFeatsCosted cfg st curPresent curSlotVal curScal).Within κ
      (extractActiveFeatsWork κ cfg.actCount cfg.basisDim cfg.scalCount) := by
  unfold extractActiveFeatsCosted extractActiveFeatsWork extractSingleFeatsCosted extractPairFeatsCosted
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .featExtract _ κ).mono (Nat.le_add_left _ _)
  · intro _
    apply or2Bind_within_le
    · refine (or2FoldNat_within (min kSingMax st.chan.admittedChans.size) _ _ κ
        (pushKeyFeatsWork κ cfg.actCount cfg.basisDim cfg.scalCount + κ .featExtract)
        (fun ⟨curA, curF⟩ i => CostedWith.ite_within
          (fun _ => (pushKeyFeats_within cfg curA curF curScal st.base.stepIdx _ κ).mono
            (Nat.le_add_right _ _))
          (fun _ => (CostedWith.op_within .featExtract (curA, curF) κ).mono (Nat.le_add_left _ _)))).mono
        (or2FoldWork_mono (Nat.min_le_left _ _) (Nat.le_refl _))
    · refine (or2FoldNat_within (min kPairMax st.pair.admittedPairs.size) _ _ κ
        (pushKeyFeatsWork κ cfg.actCount cfg.basisDim cfg.scalCount + κ .featExtract)
        (fun ⟨curA, curF⟩ i => CostedWith.ite_within
          (fun _ => (pushKeyFeats_within cfg curA curF curScal st.base.stepIdx _ κ).mono
            (Nat.le_add_right _ _))
          (fun _ => (CostedWith.op_within .featExtract (curA, curF) κ).mono (Nat.le_add_left _ _)))).mono
        (or2FoldWork_mono (Nat.min_le_left _ _) (Nat.le_refl _))
    · omega

@[expose] def registerTokensWork (κ : CostsOf Or2Site) (tokLen : Nat) : Nat :=
  2 * Library.replicate.control (κ .visit) cMax +
    Library.foldl.work (κ .visit) tokLen (findOrAllocChanWork κ + κ .featExtract)

private theorem registerTokens_within (chan : Or2ChanBank) (pair : Or2PairBank)
    (stepIdx : UInt64) (tokens : List Features.SensorWord) (κ : CostsOf Or2Site) :
    (registerTokensCosted chan pair stepIdx tokens).Within κ
      (registerTokensWork κ tokens.length) := by
  unfold registerTokensCosted registerTokensWork
  apply or2Bind_within_le (or2Replicate_within cMax false κ)
  · apply or2Bind_within (or2Replicate_within cMax (0 : UInt64) κ)
    have hBody : ∀ acc tok, tok ∈ tokens →
        (registerOneTokenCosted stepIdx acc tok).Within κ
          (findOrAllocChanWork κ + κ .featExtract) := by
      intro acc tok _
      unfold registerOneTokenCosted
      apply or2Bind_within (findOrAllocChan_within acc.chan acc.pair stepIdx tok.channel κ)
      exact CostedWith.op_within .featExtract _ κ
    simpa only [CostSite.visit] using CostedWith.foldl_within hBody
  · omega

@[expose] def or2PreLearnWork (κ : CostsOf Or2Site) (actCount basisDim scalCount tokLen : Nat) : Nat :=
  or2FoldWork κ scalCount (κ .featExtract) +
    registerTokensWork κ tokLen +
    extractActiveFeatsWork κ actCount basisDim scalCount + κ .featExtract

theorem or2PreLearn_within {maxTokens maxScalars : Nat} (cfg : Or2Config) (st : Or2State)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (κ : CostsOf Or2Site) :
    (or2PreLearnCosted cfg st obs).Within κ
      (or2PreLearnWork κ cfg.actCount cfg.basisDim cfg.scalCount obs.tokens.length) := by
  unfold or2PreLearnCosted or2PreLearnWork extractScalarsCosted
  apply or2Bind_within_le
    (or2FoldNat_within cfg.scalCount _ _ κ (κ .featExtract)
      (fun _ _ => CostedWith.op_within .featExtract _ κ))
    (b := registerTokensWork κ obs.tokens.length +
      extractActiveFeatsWork κ cfg.actCount cfg.basisDim cfg.scalCount + κ .featExtract)
  · apply CostedWith.ite_within
    · intro _
      apply or2Bind_within_le (or2Replicate_within cMax false κ)
      · apply or2Bind_within (or2Replicate_within cMax (0 : UInt64) κ)
        exact CostedWith.op_within .featExtract _ κ
      · unfold registerTokensWork; omega
    · intro _
      apply or2Bind_within_le (registerTokens_within st.chan st.pair st.base.stepIdx obs.tokens κ)
      · apply or2Bind_within (extractActiveFeats_within cfg _ _ _ _ κ)
        exact CostedWith.op_within .featExtract _ κ
      · omega
  · omega

@[expose] def or2EvalAllocQWork (κ : CostsOf Or2Site) (actCount featCount : Nat) : Nat :=
  Library.replicate.control (κ .visit) actCount +
    or2FoldWork κ actCount (or2FoldWork κ featCount (κ .readoutEval) + 2 * κ .readoutEval)

theorem evalAllocQ_within (cfg : Or2Config) (st : Or2State)
    (curFeats : Array Or2ActiveFeat) (κ : CostsOf Or2Site) :
    (evalAllocQCosted cfg st curFeats).Within κ
      (or2EvalAllocQWork κ cfg.actCount curFeats.size) := by
  unfold evalAllocQCosted or2EvalAllocQWork
  apply CostedWith.ite_within
  · intro _; exact (or2Replicate_within cfg.actCount Binary32.zero κ).mono (Nat.le_add_right _ _)
  · intro _
    refine (or2FoldNat_within cfg.actCount _ _ κ
      (or2FoldWork κ curFeats.size (κ .readoutEval) + 2 * κ .readoutEval)
      (fun out a => by
        apply or2Bind_within_le
        · unfold evalAllocQActionCosted
          apply or2Bind_within
            (or2FoldNat_within curFeats.size _ _ κ (κ .readoutEval)
              (fun _ _ => CostedWith.op_within .readoutEval _ κ))
          exact CostedWith.op_within .readoutEval _ κ
        · exact CostedWith.op_within .readoutEval _ κ
        · omega)).mono (Nat.le_add_left _ _)

@[expose] def or2AddAllocQWork (κ : CostsOf Or2Site) (actCount featCount : Nat) : Nat :=
  κ .readoutEval +
    or2FoldWork κ actCount (or2FoldWork κ featCount (κ .readoutEval) + 2 * κ .readoutEval)

theorem addAllocQ_within (cfg : Or2Config) (st : Or2State)
    (curFeats : Array Or2ActiveFeat) (baseQ : Array Binary32) (κ : CostsOf Or2Site) :
    (addAllocQCosted cfg st curFeats baseQ).Within κ
      (or2AddAllocQWork κ cfg.actCount curFeats.size) := by
  unfold addAllocQCosted or2AddAllocQWork
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .readoutEval baseQ κ).mono (Nat.le_add_right _ _)
  · intro _
    refine (or2FoldNat_within cfg.actCount _ _ κ
      (or2FoldWork κ curFeats.size (κ .readoutEval) + 2 * κ .readoutEval)
      (fun out a => by
        apply or2Bind_within_le
        · unfold evalAllocQActionCosted
          apply or2Bind_within
            (or2FoldNat_within curFeats.size _ _ κ (κ .readoutEval)
              (fun _ _ => CostedWith.op_within .readoutEval _ κ))
          exact CostedWith.op_within .readoutEval _ κ
        · exact CostedWith.op_within .readoutEval _ κ
        · omega)).mono (Nat.le_add_left _ _)

@[expose] def updateAllocReadoutWork (κ : CostsOf Or2Site) (featCount : Nat) : Nat :=
  or2FoldWork κ featCount (κ .readoutUpdate) +
    or2FoldWork κ featCount (κ .readoutUpdate) +
    or2FoldWork κ featCount (κ .readoutUpdate) + 2 * κ .readoutUpdate

theorem updateAllocReadout_within (cfg : Or2Config) (alloc : Or2AllocTable)
    (prevFeats : Array Or2ActiveFeat) (pa : Nat) (td : Binary32) (κ : CostsOf Or2Site) :
    (updateAllocReadoutCosted cfg alloc prevFeats pa td).Within κ
      (updateAllocReadoutWork κ prevFeats.size) := by
  unfold updateAllocReadoutCosted updateAllocReadoutWork
  have hLiveLe : (allocReadoutPass1Costed cfg alloc prevFeats pa td).val.live.size ≤ prevFeats.size := by
    unfold allocReadoutPass1Costed
    refine or2FoldNatCosted_inv (fun i (acc : ReadoutPass1Acc) => acc.live.size ≤ i)
      prevFeats.size _ _ (Nat.le_refl 0) ?_
    intro k acc _ hLe
    rw [CostedWith.op_val]
    split
    · omega
    · rw [Array.size_push]; omega
  apply CostedWith.ite_within
  · intro _; refine (CostedWith.op_within .readoutUpdate alloc κ).mono ?_; omega
  · intro _
    apply or2Bind_within_le
      (b := or2FoldWork κ prevFeats.size (κ .readoutUpdate) +
        or2FoldWork κ prevFeats.size (κ .readoutUpdate) + 2 * κ .readoutUpdate)
    · unfold allocReadoutPass1Costed
      exact or2FoldNat_within prevFeats.size _ _ κ (κ .readoutUpdate)
        (fun _ _ => CostedWith.op_within .readoutUpdate _ κ)
    · apply CostedWith.ite_within
      · intro _; refine (CostedWith.op_within .readoutUpdate _ κ).mono ?_; omega
      · intro _
        apply or2Bind_within_le
          (a := or2FoldWork κ prevFeats.size (κ .readoutUpdate) + κ .readoutUpdate)
          (b := or2FoldWork κ prevFeats.size (κ .readoutUpdate) + κ .readoutUpdate)
        · unfold allocReadoutPass2Costed
          apply CostedWith.ite_within
          · intro _
            apply or2Bind_within
              ((or2FoldNat_within _ alloc.betaAlloc _ κ (κ .readoutUpdate)
                (fun _ _ => CostedWith.op_within .readoutUpdate _ κ)).mono
                (or2FoldWork_mono hLiveLe (Nat.le_refl _)))
            exact CostedWith.op_within .readoutUpdate _ κ
          · intro _
            apply or2Bind_within
              ((or2FoldNat_within _ alloc.betaAlloc _ κ (κ .readoutUpdate)
                (fun _ _ => CostedWith.op_within .readoutUpdate _ κ)).mono
                (or2FoldWork_mono hLiveLe (Nat.le_refl _)))
            exact CostedWith.op_within .readoutUpdate _ κ
        · apply or2Bind_within
          · unfold allocReadoutPass3Costed
            exact (or2FoldNat_within _ _ _ κ (κ .readoutUpdate)
              (fun _ _ => CostedWith.op_within .readoutUpdate _ κ)).mono
              (or2FoldWork_mono hLiveLe (Nat.le_refl _))
          · exact CostedWith.op_within .readoutUpdate _ κ
        · omega
    · omega

@[expose] def or2PostLearnWork (κ : CostsOf Or2Site) (scalCount prevFeatsLen prevToksLen : Nat) : Nat :=
  updateAllocReadoutWork κ prevFeatsLen +
    updateBaselineWork κ scalCount +
    updateChanPredictorsWork κ prevToksLen scalCount +
    refreshAdmittedChansWork κ +
    updatePairPredictorsWork κ + κ .scalarOp

theorem or2PostLearn_within (cfg : Or2Config) (st : Or2State) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32) (κ : CostsOf Or2Site) :
    (or2PostLearnCosted cfg st cur hasPrev pa rewNorm td).Within κ
      (or2PostLearnWork κ cfg.scalCount st.prev.prevFeats.size st.prev.prevToks.size) := by
  unfold or2PostLearnCosted or2PostLearnWork
  apply CostedWith.ite_within
  · intro _; exact (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _)
  · intro _
    apply or2Bind_within_le (updateAllocReadout_within cfg st.alloc st.prev.prevFeats pa td κ)
      (b := updateBaselineWork κ cfg.scalCount +
        updateChanPredictorsWork κ st.prev.prevToks.size cfg.scalCount +
        refreshAdmittedChansWork κ + updatePairPredictorsWork κ + κ .scalarOp)
    · apply CostedWith.ite_within
      · intro _; exact (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _)
      · intro _
        apply or2Bind_within_le (updateBaseline_within cfg st.base st.prev.prevScal pa rewNorm κ)
        · apply or2Bind_within
            (updateChanPredictors_within cfg st.chan st.prev.prevToks st.prev.prevScal
              st.base.stepIdx pa _ κ)
          apply or2Bind_within (refreshAdmittedChans_within _ κ)
          apply or2Bind_within (updatePairPredictors_within cfg _ st.pair _ st.base.stepIdx pa _ κ)
          exact CostedWith.op_within .scalarOp _ κ
        · omega
    · omega

theorem Or2_polyWork (w : Acorn.Wire.WireInterface) (st : Or2State)
    (obs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (baseQ : Array Binary32) (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32)
    (hWf : Or2WellFormed w st) (κ : CostsOf Or2Site) :
    let cfg := Or2Config.forWire w
    let pre := (or2PreLearnCosted cfg st obs).val
    (or2PreLearnCosted cfg st obs).Within κ
      (or2PreLearnWork κ w.iface.maxActions.word.toNat (basisDimFor w) (scalCountFor w)
        w.iface.maxTokens) ∧
    (evalAllocQCosted cfg pre.1 pre.2.curFeats).Within κ
      (or2EvalAllocQWork κ w.iface.maxActions.word.toNat (maxActiveFeatsFor (scalCountFor w))) ∧
    (addAllocQCosted cfg pre.1 pre.2.curFeats baseQ).Within κ
      (or2AddAllocQWork κ w.iface.maxActions.word.toNat (maxActiveFeatsFor (scalCountFor w))) ∧
    (or2PostLearnCosted cfg pre.1 pre.2 hasPrev pa rewNorm td).Within κ
      (or2PostLearnWork κ (scalCountFor w) (maxActiveFeatsFor (scalCountFor w))
        w.iface.maxTokens) := by
  have hPreWf := or2PreLearn_preserves_wf w st obs hWf
  have hTokLe : obs.tokens.length ≤ w.iface.maxTokens := obs.tokensBounded
  have hCurLe : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.2.curFeats.size ≤
      maxActiveFeatsFor (scalCountFor w) := hPreWf.2.1.curFeatsLe
  have hPrevFLe : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.prev.prevFeats.size ≤
      maxActiveFeatsFor (scalCountFor w) := hPreWf.1.prevWf.prevFeatsLe
  have hPrevTLe : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.prev.prevToks.size ≤
      w.iface.maxTokens := hPreWf.1.prevWf.prevToksLe
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (or2PreLearn_within (Or2Config.forWire w) st obs κ).mono ?_
    change or2PreLearnWork κ w.iface.maxActions.word.toNat (basisDimFor w) (scalCountFor w) obs.tokens.length ≤
      or2PreLearnWork κ w.iface.maxActions.word.toNat (basisDimFor w) (scalCountFor w) w.iface.maxTokens
    unfold or2PreLearnWork registerTokensWork
    dsimp only [Library.work, Library.control, Library.passes]
    have hMul1 : obs.tokens.length * (findOrAllocChanWork κ + κ .featExtract) ≤
        w.iface.maxTokens * (findOrAllocChanWork κ + κ .featExtract) :=
      Nat.mul_le_mul_right _ hTokLe
    have hMul2 : obs.tokens.length * κ .visit ≤ w.iface.maxTokens * κ .visit :=
      Nat.mul_le_mul_right _ hTokLe
    omega
  · refine (evalAllocQ_within (Or2Config.forWire w) _ _ κ).mono ?_
    change or2EvalAllocQWork κ w.iface.maxActions.word.toNat _ ≤
      or2EvalAllocQWork κ w.iface.maxActions.word.toNat (maxActiveFeatsFor (scalCountFor w))
    unfold or2EvalAllocQWork
    exact Nat.add_le_add_left
      (or2FoldWork_mono (Nat.le_refl _)
        (Nat.add_le_add_right (or2FoldWork_mono hCurLe (Nat.le_refl _)) _)) _
  · refine (addAllocQ_within (Or2Config.forWire w) _ _ baseQ κ).mono ?_
    change or2AddAllocQWork κ w.iface.maxActions.word.toNat _ ≤
      or2AddAllocQWork κ w.iface.maxActions.word.toNat (maxActiveFeatsFor (scalCountFor w))
    unfold or2AddAllocQWork
    exact Nat.add_le_add_left
      (or2FoldWork_mono (Nat.le_refl _)
        (Nat.add_le_add_right (or2FoldWork_mono hCurLe (Nat.le_refl _)) _)) _
  · refine (or2PostLearn_within (Or2Config.forWire w) _ _ hasPrev pa rewNorm td κ).mono ?_
    change or2PostLearnWork κ (scalCountFor w)
        (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.prev.prevFeats.size
        (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.prev.prevToks.size ≤
      or2PostLearnWork κ (scalCountFor w) (maxActiveFeatsFor (scalCountFor w)) w.iface.maxTokens
    unfold or2PostLearnWork updateAllocReadoutWork updateChanPredictorsWork
    have hF1 := or2FoldWork_mono (κ := κ) hPrevFLe (Nat.le_refl (κ .readoutUpdate))
    have hT1 := or2FoldWork_mono (κ := κ) hPrevTLe
      (Nat.le_refl (updateChanCellWork κ (scalCountFor w) + κ .chanPredict))
    omega

theorem Or2_polyWork_unit_linear (w : Acorn.Wire.WireInterface) :
    let κ : CostsOf Or2Site := fun _ => 1
    let a := w.iface.maxActions.word.toNat
    let s := scalCountFor w
    let b := basisDimFor w
    let t := w.iface.maxTokens
    or2PreLearnWork κ a b s t ≤ 4000000 + 1060000 * t + 360 * a + 100 * s ∧
    or2EvalAllocQWork κ a (maxActiveFeatsFor s) ≤ 10 + 400 * a ∧
    or2AddAllocQWork κ a (maxActiveFeatsFor s) ≤ 10 + 400 * a ∧
    or2PostLearnWork κ s (maxActiveFeatsFor s) t ≤ 12000000 + 60 * t + 20 * s := by
  have hsLe : scalCountFor w ≤ 8 := Nat.min_le_left _ _
  have hbEq : basisDimFor w = 1 + scalCountFor w := rfl
  have hbLe : basisDimFor w ≤ 9 := by omega
  have hFeatLe : maxActiveFeatsFor (scalCountFor w) ≤ 180 := by
    unfold maxActiveFeatsFor kSingMax kPairMax; omega
  have hAB : w.iface.maxActions.word.toNat * basisDimFor w ≤ 9 * w.iface.maxActions.word.toNat := by
    rw [Nat.mul_comm 9]; exact Nat.mul_le_mul_left _ hbLe
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold or2PreLearnWork registerTokensWork extractActiveFeatsWork pushKeyFeatsWork
      allocLookupWork findOrAllocChanWork evictChanWork rebuildChMapWork or2FoldWork
      cMax chMapSize pPair kSingMax kPairMax
    dsimp only [Library.work, Library.control, Library.passes]
    omega
  · unfold or2EvalAllocQWork or2FoldWork
    dsimp only [Library.control, Library.passes]
    have hM : w.iface.maxActions.word.toNat * (1 + (maxActiveFeatsFor (scalCountFor w) * (1 + 1) + 1 + 2 * 1)) ≤
        365 * w.iface.maxActions.word.toNat := by
      rw [Nat.mul_comm 365]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold or2AddAllocQWork or2FoldWork
    dsimp only
    have hM : w.iface.maxActions.word.toNat * (1 + (maxActiveFeatsFor (scalCountFor w) * (1 + 1) + 1 + 2 * 1)) ≤
        365 * w.iface.maxActions.word.toNat := by
      rw [Nat.mul_comm 365]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold or2PostLearnWork updateAllocReadoutWork updateBaselineWork updateChanPredictorsWork
      updateChanCellWork refreshAdmittedChansWork updatePairPredictorsWork updatePairStepWork
      assignNextPairWork findCoprimeStrideWork tryAssignPairWork isPairActiveWork
      capAdmittedPairsWork or2FoldWork
      cMax pPair kSingMax kPairMax or2GcdFuel or2CoprimeFuel or2DecodePairFuel
    dsimp only [Library.control, Library.passes]
    have hTS : w.iface.maxTokens * (1 + (scalCountFor w * (1 + 1) + 1 + (scalCountFor w * (1 + 1) + 1) + 1 + 1)) ≤
        w.iface.maxTokens * 40 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end Acorn.Or2
