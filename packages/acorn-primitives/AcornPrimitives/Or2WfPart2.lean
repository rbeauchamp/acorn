module

public import AcornPrimitives.Or2WfPart1

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

private theorem insertTopKPairRec_preserves (pairs : Array Or2PairSlot) (arr : Array UInt16)
    (cand : UInt16) (zCand : Binary64) (P : UInt16 → Prop)
    (hArr : Or2ArrayAll P arr) (hCand : P cand) :
    ∀ (rem i : Nat) (out : Array UInt16) (ins : Bool),
      out.size ≤ kPairMax → Or2ArrayAll P out →
      (insertTopKPairRecCosted pairs arr cand zCand rem i out ins).val.size ≤ kPairMax ∧
      Or2ArrayAll P (insertTopKPairRecCosted pairs arr cand zCand rem i out ins).val
  | 0, _, out, _, hLe, hOut => by
    unfold insertTopKPairRecCosted; rw [CostedWith.op_val]; exact ⟨hLe, hOut⟩
  | rem + 1, i, out, ins, hLe, hOut => by
    unfold insertTopKPairRecCosted; rw [CostedWith.charge_val]
    split
    · rw [CostedWith.op_val]; exact ⟨hLe, hOut⟩
    · rename_i hNotGe
      split
      · rename_i hi
        have hCur : P (getU16 arr i) := by rw [getU16_of_lt hi]; exact hArr i hi
        dsimp only
        split
        · split
          · rw [CostedWith.op_val]
            exact ⟨by rw [Array.size_push]; omega, or2ArrayAll_push hOut hCand⟩
          · rename_i hNotGe1
            exact insertTopKPairRec_preserves pairs arr cand zCand P hArr hCand rem (i + 1) _ true
              (by rw [Array.size_push]; omega)
              (or2ArrayAll_push (or2ArrayAll_push hOut hCand) hCur)
        · exact insertTopKPairRec_preserves pairs arr cand zCand P hArr hCand rem (i + 1) _ ins
            (by rw [Array.size_push]; omega) (or2ArrayAll_push hOut hCur)
      · rw [CostedWith.op_val]
        split
        · exact ⟨by rw [Array.size_push]; omega, or2ArrayAll_push hOut hCand⟩
        · exact ⟨hLe, hOut⟩

private theorem selectTopKPairs_preserves (pairs : Array Or2PairSlot) (rawAdm : Array UInt16)
    (P : UInt16 → Prop) (hRaw : Or2ArrayAll P rawAdm) :
    (selectTopKPairsCosted pairs rawAdm).val.size ≤ kPairMax ∧
    Or2ArrayAll P (selectTopKPairsCosted pairs rawAdm).val := by
  unfold selectTopKPairsCosted
  refine or2FoldNatCosted_const_inv (fun top => top.size ≤ kPairMax ∧ Or2ArrayAll P top)
    rawAdm.size (Array.mkEmpty kPairMax) _ ⟨Nat.zero_le _, or2ArrayAll_empty⟩ ?_
  intro k top hk ⟨_, hTop⟩
  have hCand : P (getU16 rawAdm k) := by rw [getU16_of_lt hk]; exact hRaw k hk
  exact insertTopKPairRec_preserves pairs top _ _ P hTop hCand (kPairMax + 1) 0
    (Array.mkEmpty kPairMax) false (Nat.zero_le _) or2ArrayAll_empty

private theorem capAdmittedPairs_preserves (stepIdx : UInt64) (pair : Or2PairBank)
    (rawAdm : Array UInt16)
    (hSz : pair.pairs.size = pPair)
    (hWf : Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) pair.pairs)
    (hTag : pair.prCellTag.size = pairPredCells) (hGen : pair.prCellGen.size = pairPredCells)
    (hLru : pair.prCellLru.size = pairPredCells) (hMuSz : pair.prCellMu.size = pairPredCells)
    (hMuF : Or2ArrayAll Binary32.Finite pair.prCellMu)
    (hRaw : Or2ArrayAll (fun pi : UInt16 =>
      pi.toNat < pPair ∧ (getPair pair.pairs pi.toNat).active = true ∧
      minEvalSeen ≤ (getPair pair.pairs pi.toNat).evalSeen.toNat) rawAdm)
    (hIdle : stepIdx.toNat < minEvalSeen → rawAdm.size = 0) :
    Or2PairWellFormed stepIdx (capAdmittedPairsCosted pair rawAdm).val := by
  unfold capAdmittedPairsCosted
  let Eligible : Array Or2PairSlot → UInt16 → Prop := fun prs pi =>
    pi.toNat < pPair ∧ (getPair prs pi.toNat).active = true ∧
    minEvalSeen ≤ (getPair prs pi.toNat).evalSeen.toNat
  have hPresElig : ∀ (prs : Array Or2PairSlot) (p : Nat) (b : Bool), prs.size = pPair →
      ∀ pi, Eligible prs pi → Eligible (setPair prs p { getPair prs p with admitted := b }) pi := by
    intro prs p b hS pi ⟨hLt, hA, hEv⟩
    dsimp only [Eligible]
    by_cases hEq : pi.toNat = p
    · have hpS : p < prs.size := by rw [hS, ← hEq]; exact hLt
      rw [hEq, getPair_setPair_self prs p _ hpS]
      exact ⟨by rwa [← hEq], by rwa [← hEq], by rwa [← hEq]⟩
    · rw [getPair_setPair_ne prs p pi.toNat _ hEq]
      exact ⟨hLt, hA, hEv⟩
  rw [CostedWith.ite_val]
  split
  · rename_i hLeDec
    rw [CostedWith.op_val]
    exact
      { pairsSize := hSz, pairsWf := hWf, prCellTagSize := hTag, prCellGenSize := hGen,
        prCellLruSize := hLru, prCellMuSize := hMuSz, prCellMuFinite := hMuF,
        admittedPairsLe := of_decide_eq_true hLeDec,
        admittedPairsValid := or2ArrayAll_mono hRaw (fun _ hx => hx.1),
        admittedPairsIdle := hIdle }
  · rename_i hNotLe
    simp only [or2CostedBind_val, CostedWith.op_val]
    have hTop := selectTopKPairs_preserves pair.pairs rawAdm (Eligible pair.pairs) hRaw
    let topK := (selectTopKPairsCosted pair.pairs rawAdm).val
    let ps1 := (or2FoldNatCosted rawAdm.size pair.pairs fun curPairs k =>
      let pi := (getU16 rawAdm k).toNat
      let pr := getPair curPairs pi
      CostedWith.op .admitRefresh (setPair curPairs pi { pr with admitted := false })).val
    have hClear : ps1.size = pPair ∧ Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) ps1 ∧
        Or2ArrayAll (Eligible ps1) topK := by
      refine or2FoldNatCosted_const_inv
        (fun ps => ps.size = pPair ∧ Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) ps ∧
          Or2ArrayAll (Eligible ps) topK)
        rawAdm.size pair.pairs _ ⟨hSz, hWf, hTop.2⟩ ?_
      intro k ps _ ⟨hS, hW, hE⟩
      rw [CostedWith.op_val]
      let pi := (getU16 rawAdm k).toNat
      have hOld := getPair_prop hW (pairSlot_empty_wf stepIdx) pi
      have hNew : Or2PairSlot.WellFormed stepIdx { getPair ps pi with admitted := false } :=
        ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, hOld.2.2.2.2.2.1,
          hOld.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.2.1, fun h => by cases h⟩
      exact ⟨(setPair_size _ _ _).trans hS, or2ArrayAll_setPair hW pi hNew,
        or2ArrayAll_mono hE (hPresElig ps pi false hS)⟩
    let ps2 := (or2FoldNatCosted topK.size ps1 fun curPairs k =>
      let pi := (getU16 topK k).toNat
      let pr := getPair curPairs pi
      CostedWith.op .admitRefresh (setPair curPairs pi { pr with admitted := true })).val
    have hSet : ps2.size = pPair ∧ Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) ps2 ∧
        Or2ArrayAll (Eligible ps2) topK := by
      refine or2FoldNatCosted_const_inv
        (fun ps => ps.size = pPair ∧ Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) ps ∧
          Or2ArrayAll (Eligible ps) topK)
        topK.size ps1 _ hClear ?_
      intro k ps hk ⟨hS, hW, hE⟩
      rw [CostedWith.op_val]
      have hEligK := hE k hk
      let pi := (getU16 topK k).toNat
      have hOld := getPair_prop hW (pairSlot_empty_wf stepIdx) pi
      have hNew : Or2PairSlot.WellFormed stepIdx { getPair ps pi with admitted := true } :=
        ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, hOld.2.2.2.2.2.1,
          hOld.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.2.1,
          fun _ => by
            have hGetK := getU16_of_lt hk
            dsimp only [pi]; rw [hGetK]; exact ⟨hEligK.2.1, hEligK.2.2⟩⟩
      exact ⟨(setPair_size _ _ _).trans hS, or2ArrayAll_setPair hW pi hNew,
        or2ArrayAll_mono hE (hPresElig ps pi true hS)⟩
    have hIdleTop : stepIdx.toNat < minEvalSeen → topK.size = 0 := by
      intro hLt
      have hRawZ := hIdle hLt
      have hNotLe' : ¬ rawAdm.size ≤ kPairMax := fun h => hNotLe (decide_eq_true h)
      omega
    exact
      { pairsSize := hSet.1, pairsWf := hSet.2.1, prCellTagSize := hTag, prCellGenSize := hGen,
        prCellLruSize := hLru, prCellMuSize := hMuSz, prCellMuFinite := hMuF,
        admittedPairsLe := hTop.1,
        admittedPairsValid := or2ArrayAll_mono hTop.2 (fun _ hx => hx.1),
        admittedPairsIdle := hIdleTop }

private theorem updatePairCell_preserves (p : Nat) (pr : Or2PairSlot)
    (valA valB stepIdx : UInt64) (pa : Nat) (ePar : Binary64) (ctx : Or2UtilCtx)
    (tagArr genArr : Array UInt32) (lruArr : Array UInt64) (muArr : Array Binary32)
    (hTag : tagArr.size = pairPredCells) (hGen : genArr.size = pairPredCells)
    (hLru : lruArr.size = pairPredCells) (hMuSz : muArr.size = pairPredCells)
    (hMuF : Or2ArrayAll Binary32.Finite muArr) :
    let out := updatePairCell p pr valA valB stepIdx pa ePar ctx tagArr genArr lruArr muArr
    out.tag.size = pairPredCells ∧ out.gen.size = pairPredCells ∧ out.lru.size = pairPredCells ∧
    out.mu.size = pairPredCells ∧ Or2ArrayAll Binary32.Finite out.mu ∧
    (out.evalSeen = pr.evalSeen ∨ out.evalSeen = satIncU64 pr.evalSeen) := by
  have hBody : ∀ (tag : UInt32) (cell : Nat) (hit : Bool),
      let out : PairPredOut :=
        if !hit then
          let upd := or2Add64 ctx.hatY0 (or2Mul64 ctx.ap64 (or2Sub64 ctx.y64 ctx.hatY0))
          let muNew := (or2Admit32 (or2Narrow upd)).project or2WeightBound
          { tag := setU32 tagArr cell tag
            gen := setU32 genArr cell pr.gen
            lru := setU64 lruArr cell stepIdx
            mu := setB32 muArr cell muNew
            g64 := PortableTrig.zero64
            evalSeen := pr.evalSeen }
        else
          let mu64 := or2Widen (getB32 muArr cell)
          let errP := or2Sub64 ctx.y64 mu64
          let ep := or2Mul64 errP errP
          let g64 := clampUnit64 (or2Div64 (or2Sub64 ePar ep) ctx.e0Scale)
          let upd := or2Add64 mu64 (or2Mul64 ctx.ap64 errP)
          let muNew := (or2Admit32 (or2Narrow upd)).project or2WeightBound
          { tag := tagArr
            gen := genArr
            lru := setU64 lruArr cell stepIdx
            mu := setB32 muArr cell muNew
            g64 := g64
            evalSeen := satIncU64 pr.evalSeen }
      out.tag.size = pairPredCells ∧ out.gen.size = pairPredCells ∧ out.lru.size = pairPredCells ∧
      out.mu.size = pairPredCells ∧ Or2ArrayAll Binary32.Finite out.mu ∧
      (out.evalSeen = pr.evalSeen ∨ out.evalSeen = satIncU64 pr.evalSeen) := by
    intro tag cell hit
    cases hit with
    | false =>
      exact ⟨(setU32_size _ _ _).trans hTag, (setU32_size _ _ _).trans hGen,
        (setU64_size _ _ _).trans hLru, (setB32_size _ _ _).trans hMuSz,
        or2ArrayAll_setB32 hMuF _ (or2ProjectWeight_finite _), Or.inl rfl⟩
    | true =>
      exact ⟨hTag, hGen, (setU64_size _ _ _).trans hLru, (setB32_size _ _ _).trans hMuSz,
        or2ArrayAll_setB32 hMuF _ (or2ProjectWeight_finite _), Or.inr rfl⟩
  unfold updatePairCell
  exact hBody _ _ _

theorem updatePairPredictors_preserves_wf (chan : Or2ChanBank)
    (pair : Or2PairBank) (scratch : ChanPredScratch) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) (hP : Or2PairWellFormed stepIdx pair) :
    Or2PairWellFormed (satIncU64 stepIdx)
      (updatePairPredictorsCosted chan pair scratch stepIdx pa ctx).val := by
  unfold updatePairPredictorsCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    have hMono := pairBank_wf_mono (satIncU64_le stepIdx) hP
    exact { hMono with
      admittedPairsLe := Nat.zero_le _
      admittedPairsValid := or2ArrayAll_emptyLit
      admittedPairsIdle := fun _ => rfl }
  · rw [or2CostedBind_val]
    let nBound := min cMax chan.nChans.toNat
    let totalPairs := nBound * (nBound - 1) / 2
    have hBody : ∀ (tauPr64 : Binary64),
        Or2PairWellFormed (satIncU64 stepIdx)
          (capAdmittedPairsCosted
            (or2FoldNatCosted pPair { pair := pair, rawAdm := Array.mkEmpty pPair } fun acc p =>
              updateOnePairStepCosted chan.chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p).val.pair
            (or2FoldNatCosted pPair { pair := pair, rawAdm := Array.mkEmpty pPair } fun acc p =>
              updateOnePairStepCosted chan.chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p).val.rawAdm).val := by
      intro tauPr64
      let Eligible : Nat → Array Or2PairSlot → UInt16 → Prop := fun lim prs pi =>
        pi.toNat < lim ∧ pi.toNat < pPair ∧ (getPair prs pi.toNat).active = true ∧
        minEvalSeen ≤ (getPair prs pi.toNat).evalSeen.toNat
      let LoopInv : Nat → PairLoopAcc → Prop := fun i acc =>
        acc.pair.pairs.size = pPair ∧
        (∀ q, q < pPair →
          if q < i then Or2PairSlot.WellFormed (satIncU64 stepIdx) (getPair acc.pair.pairs q)
          else Or2PairSlot.WellFormed stepIdx (getPair acc.pair.pairs q)) ∧
        acc.pair.prCellTag.size = pairPredCells ∧
        acc.pair.prCellGen.size = pairPredCells ∧
        acc.pair.prCellLru.size = pairPredCells ∧
        acc.pair.prCellMu.size = pairPredCells ∧
        Or2ArrayAll Binary32.Finite acc.pair.prCellMu ∧
        Or2ArrayAll (Eligible i acc.pair.pairs) acc.rawAdm ∧
        ((satIncU64 stepIdx).toNat < minEvalSeen → acc.rawAdm.size = 0)
      have hInit : LoopInv 0 { pair := pair, rawAdm := Array.mkEmpty pPair } := by
        refine ⟨hP.pairsSize, fun q hq => by
            have hqS : q < pair.pairs.size := by rw [hP.pairsSize]; exact hq
            simp only [Nat.not_lt_zero, ↓reduceIte, getPair_of_lt hqS]
            exact hP.pairsWf q hqS,
          hP.prCellTagSize, hP.prCellGenSize, hP.prCellLruSize, hP.prCellMuSize,
          hP.prCellMuFinite, or2ArrayAll_empty, fun _ => rfl⟩
      let resEnd := (or2FoldNatCosted pPair { pair := pair, rawAdm := Array.mkEmpty pPair } fun acc p =>
        updateOnePairStepCosted chan.chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p).val
      have hEnd : LoopInv pPair resEnd := by
        refine or2FoldNatCosted_inv LoopInv pPair _ _ hInit ?_
        intro p acc hp ⟨hSz, hWf, hTag, hGen, hLru, hMuSz, hMuF, hRaw, hIdle⟩
        unfold updateOnePairStepCosted
        rw [or2CostedBind_val]
        let pair1 := (CostedWith.ite (!(getPair acc.pair.pairs p).active)
          (fun _ => assignNextPairCosted acc.pair p nBound)
          (fun _ => CostedWith.op .pairPredict acc.pair)).val
        have hPair1 :
            pair1.pairs.size = pPair ∧
            pair1.prCellTag.size = pairPredCells ∧ pair1.prCellGen.size = pairPredCells ∧
            pair1.prCellLru.size = pairPredCells ∧ pair1.prCellMu.size = pairPredCells ∧
            Or2ArrayAll Binary32.Finite pair1.prCellMu ∧
            (∀ q, q ≠ p → getPair pair1.pairs q = getPair acc.pair.pairs q) ∧
            Or2PairSlot.WellFormed stepIdx (getPair pair1.pairs p) := by
          dsimp only [pair1]
          rw [CostedWith.ite_val]
          split
          · have hA := assignNextPair_preserves_parts acc.pair p nBound hSz
            refine ⟨hA.1, by rw [hA.2.1]; exact hTag, by rw [hA.2.2.1]; exact hGen,
              by rw [hA.2.2.2.1]; exact hLru, by rw [hA.2.2.2.2.1]; exact hMuSz,
              by rw [hA.2.2.2.2.1]; exact hMuF, hA.2.2.2.2.2.2.1, ?_⟩
            rcases hA.2.2.2.2.2.2.2 with hEq | ⟨_, hW0⟩
            · rw [hEq]
              have hQ := hWf p hp
              simpa only [Nat.lt_irrefl, ↓reduceIte] using hQ
            · exact pairSlot_wf_mono (Nat.zero_le _) hW0
          · rw [CostedWith.op_val]
            refine ⟨hSz, hTag, hGen, hLru, hMuSz, hMuF, fun _ _ => rfl, ?_⟩
            have hQ := hWf p hp
            simpa only [Nat.lt_irrefl, ↓reduceIte] using hQ
        have hAfterPair1 : ∀ (p1 : Or2PairBank),
            p1.pairs.size = pPair ∧
            p1.prCellTag.size = pairPredCells ∧ p1.prCellGen.size = pairPredCells ∧
            p1.prCellLru.size = pairPredCells ∧ p1.prCellMu.size = pairPredCells ∧
            Or2ArrayAll Binary32.Finite p1.prCellMu ∧
            (∀ q, q ≠ p → getPair p1.pairs q = getPair acc.pair.pairs q) ∧
            Or2PairSlot.WellFormed stepIdx (getPair p1.pairs p) →
            LoopInv (p + 1)
              (let pr1 := getPair p1.pairs p
               CostedWith.ite (!pr1.active)
                 (fun _ => CostedWith.op Or2Site.pairPredict { pair := p1, rawAdm := acc.rawAdm })
                 (fun _ =>
                   let sa := pr1.slotA.toNat
                   let sb := pr1.slotB.toNat
                   let bothPresent := getBool scratch.prevPresent sa && getBool scratch.prevPresent sb
                   let { pairs, prCellTag, prCellGen, prCellLru, prCellMu,
                         pairCursor, pairSeed, admittedPairs } := p1
                   let (pairs2, tag2, gen2, lru2, mu2, pr2) :=
                     if bothPresent then
                       let ePar := parentError64 chan.chans scratch.prevSlotErr sa sb ctx.e0
                       let valA := getU64 scratch.prevSlotVal sa
                       let valB := getU64 scratch.prevSlotVal sb
                       let cellOut := updatePairCell p pr1 valA valB stepIdx pa ePar ctx
                         prCellTag prCellGen prCellLru prCellMu
                       let zsOld : ZStats := { m := pr1.m, s2 := pr1.s2, s1 := pr1.s1, w2 := pr1.w2, z := pr1.z }
                       let zs := updateZStats cellOut.g64 ctx.lu64 ctx.om64 zsOld cellOut.evalSeen
                       let prNext : Or2PairSlot :=
                         { pr1 with
                           age := satIncU32 pr1.age
                           evalSeen := cellOut.evalSeen
                           m := zs.m, s2 := zs.s2, s1 := zs.s1, w2 := zs.w2, z := zs.z }
                       (setPair pairs p prNext, cellOut.tag, cellOut.gen, cellOut.lru, cellOut.mu, prNext)
                     else
                       (pairs, prCellTag, prCellGen, prCellLru, prCellMu, pr1)
                   let adm := pr2.active && decide (minEvalSeen ≤ pr2.evalSeen.toNat) && tauPr64.less pr2.z
                   let pairs3 := setPair pairs2 p { pr2 with admitted := adm }
                   let pair2 : Or2PairBank :=
                     { pairs := pairs3, prCellTag := tag2, prCellGen := gen2, prCellLru := lru2,
                       prCellMu := mu2, pairCursor := pairCursor, pairSeed := pairSeed,
                       admittedPairs := admittedPairs }
                   CostedWith.ite adm
                     (fun _ =>
                       CostedWith.op Or2Site.pairPredict { pair := pair2, rawAdm := acc.rawAdm.push p.toUInt16 })
                     (fun _ =>
                       CostedWith.ite (decide (pPair < totalPairs ∧ or2MinSlotAge ≤ pr2.age.toNat))
                         (fun _ =>
                           CostedWith.bind (assignNextPairCosted pair2 p nBound) fun pair3 =>
                             CostedWith.op Or2Site.pairPredict { pair := pair3, rawAdm := acc.rawAdm })
                         (fun _ => CostedWith.op Or2Site.pairPredict { pair := pair2, rawAdm := acc.rawAdm })))).val := by
          intro p1 hP1
          have hRaw1 : Or2ArrayAll (Eligible (p + 1) p1.pairs) acc.rawAdm :=
            or2ArrayAll_mono hRaw fun x ⟨hxLtP, hxLtMax, hxA, hxEv⟩ =>
              ⟨Nat.lt_succ_of_lt hxLtP, hxLtMax,
                by rw [hP1.2.2.2.2.2.2.1 x.toNat (Nat.ne_of_lt hxLtP)]; exact hxA,
                by rw [hP1.2.2.2.2.2.2.1 x.toNat (Nat.ne_of_lt hxLtP)]; exact hxEv⟩
          dsimp only
          rw [CostedWith.ite_val]
          split
          · rw [CostedWith.op_val]
            refine ⟨hP1.1, ?_, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1, hP1.2.2.2.2.1,
              hP1.2.2.2.2.2.1, hRaw1, hIdle⟩
            intro q hq
            by_cases hEq : q = p
            · subst hEq; simp only [Nat.lt_succ_self, ↓reduceIte]
              exact pairSlot_wf_mono (satIncU64_le stepIdx) hP1.2.2.2.2.2.2.2
            · rw [hP1.2.2.2.2.2.2.1 q hEq]
              have hQ := hWf q hq
              by_cases hLt : q < p
              · have hLt1 : q < p + 1 := Nat.lt_succ_of_lt hLt
                simpa only [hLt, hLt1, ↓reduceIte] using hQ
              · have hNotLt1 : ¬ q < p + 1 := by omega
                simpa only [hLt, hNotLt1, ↓reduceIte] using hQ
          · let pr1 := getPair p1.pairs p
            have hPr1Wf : Or2PairSlot.WellFormed stepIdx pr1 := hP1.2.2.2.2.2.2.2
            have hAfterStep2 : ∀ (stepTuple : Array Or2PairSlot × Array UInt32 × Array UInt32 ×
                Array UInt64 × Array Binary32 × Or2PairSlot),
                stepTuple.1.size = pPair ∧
                stepTuple.2.1.size = pairPredCells ∧ stepTuple.2.2.1.size = pairPredCells ∧
                stepTuple.2.2.2.1.size = pairPredCells ∧ stepTuple.2.2.2.2.1.size = pairPredCells ∧
                Or2ArrayAll Binary32.Finite stepTuple.2.2.2.2.1 ∧
                Or2PairSlot.WellFormed (satIncU64 stepIdx) stepTuple.2.2.2.2.2 ∧
                (∀ q, q ≠ p → getPair stepTuple.1 q = getPair p1.pairs q) →
                LoopInv (p + 1)
                  (let (pairs2, tag2, gen2, lru2, mu2, pr2) := stepTuple
                   let adm := pr2.active && decide (minEvalSeen ≤ pr2.evalSeen.toNat) && tauPr64.less pr2.z
                   let pairs3 := setPair pairs2 p { pr2 with admitted := adm }
                   let pair2 : Or2PairBank :=
                     { pairs := pairs3, prCellTag := tag2, prCellGen := gen2, prCellLru := lru2,
                       prCellMu := mu2, pairCursor := p1.pairCursor, pairSeed := p1.pairSeed,
                       admittedPairs := p1.admittedPairs }
                   CostedWith.ite adm
                     (fun _ =>
                       CostedWith.op Or2Site.pairPredict ({ pair := pair2, rawAdm := acc.rawAdm.push p.toUInt16 } : PairLoopAcc))
                     (fun _ =>
                       CostedWith.ite (decide (pPair < totalPairs ∧ or2MinSlotAge ≤ pr2.age.toNat))
                         (fun _ =>
                           CostedWith.bind (assignNextPairCosted pair2 p nBound) fun pair3 =>
                             CostedWith.op Or2Site.pairPredict ({ pair := pair3, rawAdm := acc.rawAdm } : PairLoopAcc))
                         (fun _ => CostedWith.op Or2Site.pairPredict ({ pair := pair2, rawAdm := acc.rawAdm } : PairLoopAcc)))).val := by
              intro ⟨pairs2, tag2, gen2, lru2, mu2, pr2⟩ hStep2
              dsimp only at hStep2 ⊢
              let adm := pr2.active && decide (minEvalSeen ≤ pr2.evalSeen.toNat) && tauPr64.less pr2.z
              let pairs3 := setPair pairs2 p { pr2 with admitted := adm }
              have hpStep : p < pairs2.size := by rw [hStep2.1]; exact hp
              have hPr3Wf : Or2PairSlot.WellFormed (satIncU64 stepIdx) { pr2 with admitted := adm } := by
                have hW2 := hStep2.2.2.2.2.2.2.1
                refine ⟨hW2.1, hW2.2.1, hW2.2.2.1, hW2.2.2.2.1, hW2.2.2.2.2.1, hW2.2.2.2.2.2.1,
                  hW2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.2.1, fun hAd => ?_⟩
                dsimp only [adm] at hAd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hAd
                exact hAd.1
              have hPairs3Sz : pairs3.size = pPair := (setPair_size _ _ _).trans hStep2.1
              have hPairs3Other : ∀ q, q ≠ p → getPair pairs3 q = getPair acc.pair.pairs q := by
                intro q hNe
                dsimp only [pairs3]
                rw [getPair_setPair_ne pairs2 p q _ hNe, hStep2.2.2.2.2.2.2.2 q hNe,
                  hP1.2.2.2.2.2.2.1 q hNe]
              have hPairs3Wf : ∀ q, q < pPair →
                  if q < p + 1 then Or2PairSlot.WellFormed (satIncU64 stepIdx) (getPair pairs3 q)
                  else Or2PairSlot.WellFormed stepIdx (getPair pairs3 q) := by
                intro q hq
                by_cases hEq : q = p
                · subst hEq; simp only [Nat.lt_succ_self, ↓reduceIte]
                  dsimp only [pairs3]; rw [getPair_setPair_self pairs2 q _ hpStep]; exact hPr3Wf
                · rw [hPairs3Other q hEq]
                  have hQ := hWf q hq
                  by_cases hLt : q < p
                  · have hLt1 : q < p + 1 := Nat.lt_succ_of_lt hLt
                    simpa only [hLt, hLt1, ↓reduceIte] using hQ
                  · have hNotLt1 : ¬ q < p + 1 := by omega
                    simpa only [hLt, hNotLt1, ↓reduceIte] using hQ
              have hRaw3 : Or2ArrayAll (Eligible (p + 1) pairs3) acc.rawAdm :=
                or2ArrayAll_mono hRaw fun x ⟨hxLtP, hxLtMax, hxA, hxEv⟩ =>
                  ⟨Nat.lt_succ_of_lt hxLtP, hxLtMax,
                    by rw [hPairs3Other x.toNat (Nat.ne_of_lt hxLtP)]; exact hxA,
                    by rw [hPairs3Other x.toNat (Nat.ne_of_lt hxLtP)]; exact hxEv⟩
              rw [CostedWith.ite_val]
              split
              · rename_i hAdm
                rw [CostedWith.op_val]
                have hP16 : p.toUInt16.toNat = p := by
                  rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold pPair at hp; omega
                have hAdm' : pr2.active = true ∧ minEvalSeen ≤ pr2.evalSeen.toNat := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdm
                  exact hAdm.1
                have hP3Get : getPair pairs3 p = { pr2 with admitted := adm } :=
                  getPair_setPair_self pairs2 p _ hpStep
                refine ⟨hPairs3Sz, hPairs3Wf, hStep2.2.1, hStep2.2.2.1, hStep2.2.2.2.1,
                  hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, ?_, ?_⟩
                · apply or2ArrayAll_push hRaw3
                  refine ⟨by rw [hP16]; exact Nat.lt_succ_self p, by rw [hP16]; exact hp, ?_, ?_⟩
                  · rw [hP16, hP3Get]; exact hAdm'.1
                  · rw [hP16, hP3Get]; exact hAdm'.2
                · intro hLtS
                  have hEvLt : pr2.evalSeen.toNat < minEvalSeen :=
                    Nat.lt_of_le_of_lt hStep2.2.2.2.2.2.2.1.2.2.2.1 hLtS
                  omega
              · rw [CostedWith.ite_val]
                split
                · rw [or2CostedBind_val, CostedWith.op_val]
                  let pair2 : Or2PairBank :=
                    { pairs := pairs3, prCellTag := tag2, prCellGen := gen2,
                      prCellLru := lru2, prCellMu := mu2,
                      pairCursor := p1.pairCursor, pairSeed := p1.pairSeed,
                      admittedPairs := p1.admittedPairs }
                  have hA := assignNextPair_preserves_parts pair2 p nBound hPairs3Sz
                  refine ⟨hA.1, ?_, by rw [hA.2.1]; exact hStep2.2.1,
                    by rw [hA.2.2.1]; exact hStep2.2.2.1,
                    by rw [hA.2.2.2.1]; exact hStep2.2.2.2.1,
                    by rw [hA.2.2.2.2.1]; exact hStep2.2.2.2.2.1,
                    by rw [hA.2.2.2.2.1]; exact hStep2.2.2.2.2.2.1, ?_, hIdle⟩
                  · intro q hq
                    by_cases hEq : q = p
                    · subst hEq; simp only [Nat.lt_succ_self, ↓reduceIte]
                      rcases hA.2.2.2.2.2.2.2 with hSame | ⟨_, hW0⟩
                      · rw [hSame]
                        have hQ := hPairs3Wf q hq
                        simpa only [Nat.lt_succ_self, ↓reduceIte] using hQ
                      · exact pairSlot_wf_mono (Nat.zero_le _) hW0
                    · rw [hA.2.2.2.2.2.2.1 q hEq]
                      exact hPairs3Wf q hq
                  · refine or2ArrayAll_mono hRaw fun x ⟨hxLtP, hxMax, hxA, hxEv⟩ => by
                      exact ⟨Nat.lt_succ_of_lt hxLtP, hxMax,
                        by rw [hA.2.2.2.2.2.2.1 x.toNat (Nat.ne_of_lt hxLtP),
                            hPairs3Other x.toNat (Nat.ne_of_lt hxLtP)]; exact hxA,
                        by rw [hA.2.2.2.2.2.2.1 x.toNat (Nat.ne_of_lt hxLtP),
                            hPairs3Other x.toNat (Nat.ne_of_lt hxLtP)]; exact hxEv⟩
                · rw [CostedWith.op_val]
                  exact ⟨hPairs3Sz, hPairs3Wf, hStep2.2.1, hStep2.2.2.1, hStep2.2.2.2.1,
                    hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hRaw3, hIdle⟩
            have hMkStep2 : ∀ (bothPres : Bool),
                let stepTuple :=
                  if bothPres = true then
                    let ePar := parentError64 chan.chans scratch.prevSlotErr pr1.slotA.toNat pr1.slotB.toNat ctx.e0
                    let valA := getU64 scratch.prevSlotVal pr1.slotA.toNat
                    let valB := getU64 scratch.prevSlotVal pr1.slotB.toNat
                    let cellOut := updatePairCell p pr1 valA valB stepIdx pa ePar ctx
                      p1.prCellTag p1.prCellGen p1.prCellLru p1.prCellMu
                    let zsOld : ZStats := { m := pr1.m, s2 := pr1.s2, s1 := pr1.s1, w2 := pr1.w2, z := pr1.z }
                    let zs := updateZStats cellOut.g64 ctx.lu64 ctx.om64 zsOld cellOut.evalSeen
                    let prNext : Or2PairSlot :=
                      { pr1 with
                        age := satIncU32 pr1.age, evalSeen := cellOut.evalSeen,
                        m := zs.m, s2 := zs.s2, s1 := zs.s1, w2 := zs.w2, z := zs.z }
                    (setPair p1.pairs p prNext, cellOut.tag, cellOut.gen, cellOut.lru, cellOut.mu, prNext)
                  else
                    (p1.pairs, p1.prCellTag, p1.prCellGen, p1.prCellLru, p1.prCellMu, pr1)
                stepTuple.1.size = pPair ∧
                stepTuple.2.1.size = pairPredCells ∧ stepTuple.2.2.1.size = pairPredCells ∧
                stepTuple.2.2.2.1.size = pairPredCells ∧ stepTuple.2.2.2.2.1.size = pairPredCells ∧
                Or2ArrayAll Binary32.Finite stepTuple.2.2.2.2.1 ∧
                Or2PairSlot.WellFormed (satIncU64 stepIdx) stepTuple.2.2.2.2.2 ∧
                (∀ q, q ≠ p → getPair stepTuple.1 q = getPair p1.pairs q) := by
              intro bothPres
              cases bothPres with
              | true =>
                rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
                have hCellStep : ∀ (cellOut : PairPredOut) (zs : ZStats),
                    cellOut.tag.size = pairPredCells ∧ cellOut.gen.size = pairPredCells ∧
                    cellOut.lru.size = pairPredCells ∧ cellOut.mu.size = pairPredCells ∧
                    Or2ArrayAll Binary32.Finite cellOut.mu ∧
                    (cellOut.evalSeen = pr1.evalSeen ∨ cellOut.evalSeen = satIncU64 pr1.evalSeen) →
                    zs.m.Finite ∧ Nonneg64 zs.s2 ∧ Nonneg64 zs.s1 ∧ Nonneg64 zs.w2 ∧ zs.z.Finite →
                    let prNext : Or2PairSlot :=
                      { pr1 with
                        age := satIncU32 pr1.age, evalSeen := cellOut.evalSeen,
                        m := zs.m, s2 := zs.s2, s1 := zs.s1, w2 := zs.w2, z := zs.z }
                    let st := (setPair p1.pairs p prNext, cellOut.tag, cellOut.gen, cellOut.lru, cellOut.mu, prNext)
                    st.1.size = pPair ∧ st.2.1.size = pairPredCells ∧ st.2.2.1.size = pairPredCells ∧
                    st.2.2.2.1.size = pairPredCells ∧ st.2.2.2.2.1.size = pairPredCells ∧
                    Or2ArrayAll Binary32.Finite st.2.2.2.2.1 ∧
                    Or2PairSlot.WellFormed (satIncU64 stepIdx) st.2.2.2.2.2 ∧
                    (∀ q, q ≠ p → getPair st.1 q = getPair p1.pairs q) := by
                  intro cellOut zs hCell hZs
                  have hEvalLe : cellOut.evalSeen.toNat ≤ (satIncU64 stepIdx).toNat := by
                    rcases hCell.2.2.2.2.2 with hEq | hInc
                    · rw [hEq]; exact Nat.le_trans hPr1Wf.2.2.2.1 (satIncU64_le _)
                    · rw [hInc]; exact satIncU64_mono hPr1Wf.2.2.2.1
                  have hEvalGe : pr1.evalSeen.toNat ≤ cellOut.evalSeen.toNat := by
                    rcases hCell.2.2.2.2.2 with hEq | hInc
                    · rw [hEq]; exact Nat.le_refl _
                    · rw [hInc]; exact satIncU64_le _
                  exact ⟨(setPair_size _ _ _).trans hP1.1, hCell.1, hCell.2.1, hCell.2.2.1,
                    hCell.2.2.2.1, hCell.2.2.2.2.1,
                    ⟨hPr1Wf.1, hPr1Wf.2.1, hPr1Wf.2.2.1, hEvalLe, hZs.1, hZs.2.1, hZs.2.2.1,
                      hZs.2.2.2.1, hZs.2.2.2.2, fun hAd =>
                        let hOk := hPr1Wf.2.2.2.2.2.2.2.2.2 hAd
                        ⟨hOk.1, Nat.le_trans hOk.2 hEvalGe⟩⟩,
                    fun q hNe => getPair_setPair_ne p1.pairs p q _ hNe⟩
                exact hCellStep _ _
                  (updatePairCell_preserves p pr1
                    (getU64 scratch.prevSlotVal pr1.slotA.toNat)
                    (getU64 scratch.prevSlotVal pr1.slotB.toNat) stepIdx pa
                    (parentError64 chan.chans scratch.prevSlotErr pr1.slotA.toNat pr1.slotB.toNat ctx.e0) ctx
                    p1.prCellTag p1.prCellGen p1.prCellLru p1.prCellMu
                    hP1.2.1 hP1.2.2.1 hP1.2.2.2.1 hP1.2.2.2.2.1 hP1.2.2.2.2.2.1)
                  (updateZStats_wf _ ctx.lu64 ctx.om64
                    { m := pr1.m, s2 := pr1.s2, s1 := pr1.s1, w2 := pr1.w2, z := pr1.z } _)
              | false =>
                rw [ite_eq_right_iff.mpr fun h => absurd h Bool.false_ne_true]
                exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1, hP1.2.2.2.2.1,
                  hP1.2.2.2.2.2.1, pairSlot_wf_mono (satIncU64_le stepIdx) hPr1Wf, fun _ _ => rfl⟩
            exact hAfterStep2 _ (hMkStep2 _)
        exact hAfterPair1 pair1 hPair1
      refine capAdmittedPairs_preserves (satIncU64 stepIdx) resEnd.pair resEnd.rawAdm hEnd.1 ?_
        hEnd.2.2.1 hEnd.2.2.2.1 hEnd.2.2.2.2.1 hEnd.2.2.2.2.2.1 hEnd.2.2.2.2.2.2.1
        (or2ArrayAll_mono hEnd.2.2.2.2.2.2.2.1 fun _ hx => ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩)
        hEnd.2.2.2.2.2.2.2.2
      refine or2ArrayAll_of_getPair fun q hq => ?_
      have hqP : q < pPair := by rw [← hEnd.1]; exact hq
      have hQ := hEnd.2.1 q hqP
      simpa only [hqP, ↓reduceIte] using hQ
    exact hBody _

private theorem scanAllocWays_bounds (alloc : Or2AllocTable) (baseIdx : Nat) (keyHash : UInt64) :
    let sc := scanAllocWays alloc baseIdx keyHash
    sc.hitWay < allocWays ∧ sc.emptyWay < allocWays ∧ sc.lruWay < allocWays := by
  unfold scanAllocWays allocWays
  have hStep : ∀ (acc : AllocWayScan) (w : Nat),
      w < 4 → acc.hitWay < 4 ∧ acc.emptyWay < 4 ∧ acc.lruWay < 4 →
      let s :=
        if acc.hit = true then acc
        else if getBool alloc.allocOcc (baseIdx + w) = true then
          if (getU64 alloc.allocKey (baseIdx + w) == keyHash) = true then
            { acc with hit := true, hitWay := w }
          else if getU64 alloc.allocLru (baseIdx + w) < acc.bestLru then
            { acc with lruWay := w, bestLru := getU64 alloc.allocLru (baseIdx + w) }
          else acc
        else if (!acc.hasEmpty) = true then { acc with hasEmpty := true, emptyWay := w }
        else acc
      s.hitWay < 4 ∧ s.emptyWay < 4 ∧ s.lruWay < 4 := by
    intro acc w hw hAcc
    dsimp only
    split
    · exact hAcc
    · split
      · split
        · exact ⟨hw, hAcc.2.1, hAcc.2.2⟩
        · split
          · exact ⟨hAcc.1, hAcc.2.1, hw⟩
          · exact hAcc
      · split
        · exact ⟨hAcc.1, hw, hAcc.2.2⟩
        · exact hAcc
  exact hStep _ 3 (by decide) (hStep _ 2 (by decide) (hStep _ 1 (by decide)
    (hStep _ 0 (by decide) ⟨by decide, by decide, by decide⟩)))

theorem allocLookupOrEvict_preserves_wf (w : Acorn.Wire.WireInterface) (alloc : Or2AllocTable)
    (stepIdx keyHash : UInt64) (hA : Or2AllocWellFormed w alloc) :
    let res := (allocLookupOrEvictCosted (Or2Config.forWire w) alloc stepIdx keyHash).val
    Or2AllocWellFormed w res.alloc ∧
    res.entry.toNat < allocCapFor w.iface.maxActions.word.toNat := by
  unfold allocLookupOrEvictCosted
  let sets := max 1 (Or2Config.forWire w).allocSets
  let setIdx := (keyHash &&& (sets - 1).toUInt64).toNat % sets
  let baseIdx := setIdx * allocWays
  let scan := scanAllocWays alloc baseIdx keyHash
  have hSetsPos : 0 < allocSetsFor w.iface.maxActions.word.toNat :=
    allocSetsFor_pos w.iface.maxActions.word.toNat
  have hMaxSets : sets = allocSetsFor w.iface.maxActions.word.toNat := by
    dsimp only [sets]; unfold Or2Config.forWire; dsimp only; omega
  have hSetLt : setIdx < allocSetsFor w.iface.maxActions.word.toNat := by
    dsimp only [setIdx]; rw [hMaxSets]; exact Nat.mod_lt _ hSetsPos
  have hScan := scanAllocWays_bounds alloc baseIdx keyHash
  have hCapLe : allocCapFor w.iface.maxActions.word.toNat ≤ 4096 := allocCapFor_le_4096 _
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    have hIdxLt : baseIdx + scan.hitWay < allocCapFor w.iface.maxActions.word.toNat := by
      have hW : scan.hitWay < 4 := hScan.1
      change setIdx * 4 + scan.hitWay < allocSetsFor w.iface.maxActions.word.toNat * 4
      omega
    have hU32Lt : (baseIdx + scan.hitWay).toUInt32.toNat <
        allocCapFor w.iface.maxActions.word.toNat := by
      rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']; omega
    exact ⟨{ hA with allocLruSize := (setU64_size _ _ _).trans hA.allocLruSize }, hU32Lt⟩
  · rw [or2CostedBind_val, CostedWith.op_val]
    let chosen := baseIdx + (if scan.hasEmpty then scan.emptyWay else scan.lruWay)
    have hChosenLt : chosen < allocCapFor w.iface.maxActions.word.toNat := by
      have hWay : (if scan.hasEmpty then scan.emptyWay else scan.lruWay) < 4 := by
        have h1 : scan.emptyWay < 4 := hScan.2.1
        have h2 : scan.lruWay < 4 := hScan.2.2
        split <;> assumption
      change setIdx * 4 + (if scan.hasEmpty then scan.emptyWay else scan.lruWay) <
        allocSetsFor w.iface.maxActions.word.toNat * 4
      omega
    have hU32Lt : chosen.toUInt32.toNat < allocCapFor w.iface.maxActions.word.toNat := by
      rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']; omega
    let stride := (Or2Config.forWire w).actCount * (Or2Config.forWire w).basisDim
    let betaInit := or2UpdateBeta32 (Or2Config.forWire w).allocBetaInit .zero
    have hReset :
        let rAcc := (resetAllocEntryCosted alloc.wAlloc alloc.betaAlloc alloc.hAlloc alloc.vAlloc
          (chosen * stride) stride betaInit).val
        rAcc.wAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Binary32.Finite rAcc.wAlloc ∧
        rAcc.betaAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll or2BetaLinRange.Contains rAcc.betaAlloc ∧
        rAcc.hAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Binary32.Finite rAcc.hAlloc ∧
        rAcc.vAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Nonneg32 rAcc.vAlloc := by
      unfold resetAllocEntryCosted
      refine or2FoldNatCosted_const_inv (fun (ra : AllocResetAcc) =>
        ra.wAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Binary32.Finite ra.wAlloc ∧
        ra.betaAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll or2BetaLinRange.Contains ra.betaAlloc ∧
        ra.hAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Binary32.Finite ra.hAlloc ∧
        ra.vAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Nonneg32 ra.vAlloc)
        stride ⟨alloc.wAlloc, alloc.betaAlloc, alloc.hAlloc, alloc.vAlloc⟩ _
        ⟨hA.wAllocSize, hA.wAllocFinite, hA.betaAllocSize, hA.betaAllocBounded,
          hA.hAllocSize, hA.hAllocFinite, hA.vAllocSize, hA.vAllocNonneg⟩ ?_
      intro k ra _ ⟨hWS, hWF, hBS, hBB, hHS, hHF, hVS, hVN⟩
      rw [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans hWS, or2ArrayAll_setB32 hWF _ or2Zero32_finite,
        (setB32_size _ _ _).trans hBS, or2ArrayAll_setB32 hBB _ (or2UpdateBeta32_contains _ _),
        (setB32_size _ _ _).trans hHS, or2ArrayAll_setB32 hHF _ or2Zero32_finite,
        (setB32_size _ _ _).trans hVS, or2ArrayAll_setB32 hVN _ or2Zero32_nonneg⟩
    exact ⟨{ allocKeySize := (setU64_size _ _ _).trans hA.allocKeySize
             allocOccSize := (setBool_size _ _ _).trans hA.allocOccSize
             allocLruSize := (setU64_size _ _ _).trans hA.allocLruSize
             wAllocSize := hReset.1
             wAllocFinite := hReset.2.1
             betaAllocSize := hReset.2.2.1
             betaAllocBounded := hReset.2.2.2.1
             hAllocSize := hReset.2.2.2.2.1
             hAllocFinite := hReset.2.2.2.2.2.1
             vAllocSize := hReset.2.2.2.2.2.2.1
             vAllocNonneg := hReset.2.2.2.2.2.2.2 }, hU32Lt⟩

private theorem pushKeyFeats_preserves (w : Acorn.Wire.WireInterface) (alloc : Or2AllocTable)
    (feats : Array Or2ActiveFeat) (curScal : Array Binary32) (stepIdx keyHash : UInt64)
    (hA : Or2AllocWellFormed w alloc)
    (hF : Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
      (basisDimFor w)) feats)
    (hScalF : Or2ArrayAll Binary32.Finite curScal) :
    let res := (pushKeyFeatsCosted (Or2Config.forWire w) alloc feats curScal stepIdx keyHash).val
    Or2AllocWellFormed w res.1 ∧
    res.2.size ≤ feats.size + (1 + scalCountFor w) ∧
    Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
      (basisDimFor w)) res.2 := by
  unfold pushKeyFeatsCosted
  rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val]
  have hLk := allocLookupOrEvict_preserves_wf w alloc stepIdx keyHash hA
  let lk := (allocLookupOrEvictCosted (Or2Config.forWire w) alloc stepIdx keyHash).val
  have hF0 : Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat) (basisDimFor w)
      { keyHash := keyHash, entry := lk.entry, basis := 0, val := Binary32.one } :=
    ⟨hLk.2, by change (0 : UInt16).toNat < basisDimFor w; unfold basisDimFor; simp only [UInt16.toNat_zero]; omega, or2One32_finite⟩
  have hFeats1Wf := or2ArrayAll_push hF hF0
  have hFold :
      let f2 := (or2FoldNatCosted (Or2Config.forWire w).scalCount
        (feats.push { keyHash := keyHash, entry := lk.entry, basis := 0, val := Binary32.one })
        fun curF j =>
          let sj := getB32 curScal j
          let nextF := if sj == .zero then curF else curF.push
            { keyHash := keyHash, entry := lk.entry, basis := (1 + j).toUInt16, val := sj }
          CostedWith.op .featExtract nextF).val
      f2.size ≤ feats.size + 1 + scalCountFor w ∧
      Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
        (basisDimFor w)) f2 := by
    refine or2FoldNatCosted_inv
      (fun i fs => fs.size ≤ feats.size + 1 + i ∧
        Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
          (basisDimFor w)) fs)
      (scalCountFor w) _ _ ⟨by rw [Array.size_push]; omega, hFeats1Wf⟩ ?_
    intro j fs hj ⟨hSz, hWf⟩
    rw [CostedWith.op_val]
    split
    · exact ⟨by omega, hWf⟩
    · have hScalLe : scalCountFor w ≤ 8 := Nat.min_le_left _ _
      have hBasLt : (1 + j).toUInt16.toNat < basisDimFor w := by
        rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold basisDimFor; omega
      exact ⟨by rw [Array.size_push]; omega,
        or2ArrayAll_push hWf ⟨hLk.2, hBasLt, getB32_prop hScalF or2Zero32_finite j⟩⟩
  exact ⟨hLk.1, Nat.le_trans hFold.1 (by omega), hFold.2⟩

theorem extractActiveFeats_preserves_wf (w : Acorn.Wire.WireInterface) (st : Or2State)
    (curPresent : Array Bool) (curSlotVal : Array UInt64) (curScal : Array Binary32)
    (hWf : Or2WellFormed w st) (hScalF : Or2ArrayAll Binary32.Finite curScal) :
    let res := (extractActiveFeatsCosted (Or2Config.forWire w) st curPresent curSlotVal curScal).val
    Or2AllocWellFormed w res.1 ∧
    res.2.size ≤ maxActiveFeatsFor (scalCountFor w) ∧
    Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
      (basisDimFor w)) res.2 ∧
    (st.chan.admittedChans.size = 0 → st.pair.admittedPairs.size = 0 →
      res.1 = st.alloc ∧ res.2.size = 0) := by
  unfold extractActiveFeatsCosted
  rw [or2CostedBind_val]
  let r1 := (extractSingleFeatsCosted (Or2Config.forWire w) st.chan st.alloc
    curPresent curSlotVal curScal st.base.stepIdx).val
  have hSing :
      Or2AllocWellFormed w r1.1 ∧
      r1.2.size ≤ kSingMax * (1 + scalCountFor w) ∧
      Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
        (basisDimFor w)) r1.2 ∧
      (st.chan.admittedChans.size = 0 → r1.1 = st.alloc ∧ r1.2.size = 0) := by
    dsimp only [r1]
    unfold extractSingleFeatsCosted
    let nAdm := min kSingMax st.chan.admittedChans.size
    have hFold := or2FoldNatCosted_inv
      (fun i (p : Or2AllocTable × Array Or2ActiveFeat) =>
        Or2AllocWellFormed w p.1 ∧
        p.2.size ≤ i * (1 + scalCountFor w) ∧
        Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
          (basisDimFor w)) p.2)
      nAdm (st.alloc, Array.mkEmpty (maxActiveFeatsFor (scalCountFor w)))
      (fun (curA, curF) i =>
        let sl := (getU16 st.chan.admittedChans i).toNat
        let c := getChan st.chan.chans sl
        let active := decide (sl < cMax) && getBool curPresent sl && c.valid && c.admitted
        CostedWith.ite active
          (fun _ => pushKeyFeatsCosted (Or2Config.forWire w) curA curF curScal st.base.stepIdx
            (key1Hash c.chId (getU64 curSlotVal sl)))
          (fun _ => CostedWith.op .featExtract (curA, curF)))
      ⟨hWf.allocWf, Nat.zero_le _, or2ArrayAll_empty⟩
      (fun i ⟨curA, curF⟩ _ ⟨hA, hSz, hF⟩ => by
        rw [CostedWith.ite_val]
        split
        · let sl := (getU16 st.chan.admittedChans i).toNat
          have hPush := pushKeyFeats_preserves w curA curF curScal st.base.stepIdx
            (key1Hash (getChan st.chan.chans sl).chId (getU64 curSlotVal sl)) hA hF hScalF
          refine ⟨hPush.1, ?_, hPush.2.2⟩
          exact Nat.le_trans hPush.2.1 (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right hSz _)
        · rw [CostedWith.op_val]
          refine ⟨hA, ?_, hF⟩
          rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ⟨hFold.1, Nat.le_trans hFold.2.1 (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)),
      hFold.2.2, fun hZero => ?_⟩
    have hn0 : nAdm = 0 := by dsimp only [nAdm]; omega
    change (or2FoldNatCosted nAdm (st.alloc, Array.mkEmpty (maxActiveFeatsFor (scalCountFor w))) _).val.1 = _ ∧
      (or2FoldNatCosted nAdm (st.alloc, Array.mkEmpty (maxActiveFeatsFor (scalCountFor w))) _).val.2.size = 0
    rw [hn0]
    unfold or2FoldNatCosted or2FoldNatRecCosted
    rw [CostedWith.op_val]
    exact ⟨rfl, rfl⟩
  let r2 := (extractPairFeatsCosted (Or2Config.forWire w) st.chan st.pair r1.1 r1.2
    curPresent curSlotVal curScal st.base.stepIdx).val
  have hPair :
      Or2AllocWellFormed w r2.1 ∧
      r2.2.size ≤ r1.2.size + kPairMax * (1 + scalCountFor w) ∧
      Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
        (basisDimFor w)) r2.2 ∧
      (st.pair.admittedPairs.size = 0 → r2 = r1) := by
    dsimp only [r2]
    unfold extractPairFeatsCosted
    let nAdm := min kPairMax st.pair.admittedPairs.size
    have hFold := or2FoldNatCosted_inv
      (fun i (p : Or2AllocTable × Array Or2ActiveFeat) =>
        Or2AllocWellFormed w p.1 ∧
        p.2.size ≤ r1.2.size + i * (1 + scalCountFor w) ∧
        Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat)
          (basisDimFor w)) p.2)
      nAdm (r1.1, r1.2)
      (fun (curA, curF) i =>
        let pi := (getU16 st.pair.admittedPairs i).toNat
        let pr := getPair st.pair.pairs pi
        let sa := pr.slotA.toNat
        let sb := pr.slotB.toNat
        let ca := getChan st.chan.chans sa
        let cb := getChan st.chan.chans sb
        let active := decide (pi < pPair ∧ sa < cMax ∧ sb < cMax) &&
          getBool curPresent sa && getBool curPresent sb && ca.valid && cb.valid &&
          pr.active && pr.admitted
        CostedWith.ite active
          (fun _ => pushKeyFeatsCosted (Or2Config.forWire w) curA curF curScal st.base.stepIdx
            (key2Hash ca.chId (getU64 curSlotVal sa) cb.chId (getU64 curSlotVal sb)))
          (fun _ => CostedWith.op .featExtract (curA, curF)))
      ⟨hSing.1, Nat.le_add_right _ _, hSing.2.2.1⟩
      (fun i ⟨curA, curF⟩ _ ⟨hA, hSz, hF⟩ => by
        rw [CostedWith.ite_val]
        split
        · let pi := (getU16 st.pair.admittedPairs i).toNat
          let pr := getPair st.pair.pairs pi
          let sa := pr.slotA.toNat
          let sb := pr.slotB.toNat
          have hPush := pushKeyFeats_preserves w curA curF curScal st.base.stepIdx
            (key2Hash (getChan st.chan.chans sa).chId (getU64 curSlotVal sa)
              (getChan st.chan.chans sb).chId (getU64 curSlotVal sb)) hA hF hScalF
          refine ⟨hPush.1, ?_, hPush.2.2⟩
          exact Nat.le_trans hPush.2.1 (by dsimp only at hSz; rw [Nat.add_mul, Nat.one_mul]; omega)
        · rw [CostedWith.op_val]
          refine ⟨hA, ?_, hF⟩
          rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ⟨hFold.1, Nat.le_trans hFold.2.1
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) _),
      hFold.2.2, fun hZero => ?_⟩
    have hn0 : nAdm = 0 := by dsimp only [nAdm]; omega
    change (or2FoldNatCosted nAdm (r1.1, r1.2) _).val = r1
    rw [hn0]
    unfold or2FoldNatCosted or2FoldNatRecCosted
    rw [CostedWith.op_val]
  refine ⟨hPair.1, ?_, hPair.2.2.1, fun hChZ hPrZ => ?_⟩
  · unfold maxActiveFeatsFor
    rw [Nat.add_mul]
    exact Nat.le_trans hPair.2.1 (Nat.add_le_add_right hSing.2.1 _)
  · change r2.1 = st.alloc ∧ r2.2.size = 0
    rw [hPair.2.2.2 hPrZ]
    exact hSing.2.2.2 hChZ

private theorem registerOneToken_preserves_wf (w : Acorn.Wire.WireInterface)
    (stepIdx : UInt64) (acc : RegTokAcc) (tok : Features.SensorWord)
    (hCa : Or2ChanWellFormed w stepIdx acc.chan) (hPa : Or2PairWellFormed stepIdx acc.pair)
    (hTok : Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) acc.curToks)
    (hPr : acc.curPresent.size = cMax) (hSv : acc.curSlotVal.size = cMax) :
    let out := (registerOneTokenCosted stepIdx acc tok).val
    Or2ChanWellFormed w stepIdx out.chan ∧
    Or2PairWellFormed stepIdx out.pair ∧
    out.curToks.size = acc.curToks.size + 1 ∧
    Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) out.curToks ∧
    out.curPresent.size = cMax ∧
    out.curSlotVal.size = cMax ∧
    out.chan.admittedChans = acc.chan.admittedChans ∧
    out.pair.admittedPairs = acc.pair.admittedPairs := by
  unfold registerOneTokenCosted
  dsimp only
  refine costedBind_val_apply
    (P := fun out : RegTokAcc =>
      Or2ChanWellFormed w stepIdx out.chan ∧
      Or2PairWellFormed stepIdx out.pair ∧
      out.curToks.size = acc.curToks.size + 1 ∧
      Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) out.curToks ∧
      out.curPresent.size = cMax ∧
      out.curSlotVal.size = cMax ∧
      out.chan.admittedChans = acc.chan.admittedChans ∧
      out.pair.admittedPairs = acc.pair.admittedPairs) _ _ fun res hRes => ?_
  rw [CostedWith.op_val]
  have hOne := findOrAllocChan_preserves_wf w stepIdx tok.channel acc.chan acc.pair hCa hPa
  dsimp only at hOne
  rw [hRes] at hOne
  exact ⟨hOne.1, hOne.2.1, Array.size_push _, or2ArrayAll_push hTok hOne.2.2.1,
    (setBool_size _ _ _).trans hPr, (setU64_size _ _ _).trans hSv,
    hOne.2.2.2.1, hOne.2.2.2.2⟩

private theorem registerTokens_fold_preserves_wf (w : Acorn.Wire.WireInterface)
    (stepIdx : UInt64) :
    ∀ (ts : List Features.SensorWord) (acc : RegTokAcc),
      Or2ChanWellFormed w stepIdx acc.chan → Or2PairWellFormed stepIdx acc.pair →
      Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) acc.curToks →
      acc.curPresent.size = cMax → acc.curSlotVal.size = cMax →
      let out := List.foldl (fun a tok => (registerOneTokenCosted stepIdx a tok).val) acc ts
      Or2ChanWellFormed w stepIdx out.chan ∧
      Or2PairWellFormed stepIdx out.pair ∧
      out.curToks.size = acc.curToks.size + ts.length ∧
      Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) out.curToks ∧
      out.curPresent.size = cMax ∧
      out.curSlotVal.size = cMax ∧
      out.chan.admittedChans = acc.chan.admittedChans ∧
      out.pair.admittedPairs = acc.pair.admittedPairs
  | [], acc, hCa, hPa, hTok, hPr, hSv =>
    ⟨hCa, hPa, by simp, hTok, hPr, hSv, rfl, rfl⟩
  | tok :: rest, acc, hCa, hPa, hTok, hPr, hSv => by
    dsimp only
    rw [List.foldl_cons]
    have h1 := registerOneToken_preserves_wf w stepIdx acc tok hCa hPa hTok hPr hSv
    dsimp only at h1
    have hRec := registerTokens_fold_preserves_wf w stepIdx rest
      (registerOneTokenCosted stepIdx acc tok).val
      h1.1 h1.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
    dsimp only at hRec
    refine ⟨hRec.1, hRec.2.1, ?_, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1,
      hRec.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
    rw [hRec.2.2.1, h1.2.2.1, List.length_cons]
    omega

private theorem registerTokens_preserves_wf (w : Acorn.Wire.WireInterface) (chan : Or2ChanBank)
    (pair : Or2PairBank) (stepIdx : UInt64) (tokens : List Features.SensorWord)
    (hC : Or2ChanWellFormed w stepIdx chan) (hP : Or2PairWellFormed stepIdx pair) :
    let reg := (registerTokensCosted chan pair stepIdx tokens).val
    Or2ChanWellFormed w stepIdx reg.chan ∧
    Or2PairWellFormed stepIdx reg.pair ∧
    reg.curToks.size = tokens.length ∧
    Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) reg.curToks ∧
    reg.curPresent.size = cMax ∧
    reg.curSlotVal.size = cMax ∧
    reg.chan.admittedChans = chan.admittedChans ∧
    reg.pair.admittedPairs = pair.admittedPairs := by
  unfold registerTokensCosted
  dsimp only
  refine costedBind_val_apply
    (P := fun reg : RegTokAcc =>
      Or2ChanWellFormed w stepIdx reg.chan ∧
      Or2PairWellFormed stepIdx reg.pair ∧
      reg.curToks.size = tokens.length ∧
      Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) reg.curToks ∧
      reg.curPresent.size = cMax ∧
      reg.curSlotVal.size = cMax ∧
      reg.chan.admittedChans = chan.admittedChans ∧
      reg.pair.admittedPairs = pair.admittedPairs) _ _ fun p0 hp0 => ?_
  refine costedBind_val_apply
    (P := fun reg : RegTokAcc =>
      Or2ChanWellFormed w stepIdx reg.chan ∧
      Or2PairWellFormed stepIdx reg.pair ∧
      reg.curToks.size = tokens.length ∧
      Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) reg.curToks ∧
      reg.curPresent.size = cMax ∧
      reg.curSlotVal.size = cMax ∧
      reg.chan.admittedChans = chan.admittedChans ∧
      reg.pair.admittedPairs = pair.admittedPairs) _ _ fun v0 hv0 => ?_
  rw [CostedWith.foldl_val]
  have hp0Sz : p0.size = cMax := by rw [← hp0, or2ReplicateArrayCosted_val, Array.size_replicate]
  have hv0Sz : v0.size = cMax := by rw [← hv0, or2ReplicateArrayCosted_val, Array.size_replicate]
  have h := registerTokens_fold_preserves_wf w stepIdx tokens
    { chan := chan, pair := pair, curToks := #[], curPresent := p0, curSlotVal := v0 }
    hC hP or2ArrayAll_emptyLit hp0Sz hv0Sz
  dsimp only at h
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  rw [h.2.2.1]
  simp

theorem or2PreLearn_preserves_wf (w : Acorn.Wire.WireInterface) (st : Or2State)
    (obs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (hWf : Or2WellFormed w st) :
    let res := (or2PreLearnCosted (Or2Config.forWire w) st obs).val
    Or2WellFormed w res.1 ∧
    Or2StepCacheWellFormed w st.base.stepIdx res.2 ∧
    res.1.base = st.base ∧
    res.1.chan.admittedChans = st.chan.admittedChans ∧
    res.1.pair.admittedPairs = st.pair.admittedPairs ∧
    (st.base.stepIdx.toNat < minEvalSeen → res.2.curFeats.size = 0 ∧ res.1.alloc = st.alloc) := by
  unfold or2PreLearnCosted
  simp only [or2CostedBind_val, CostedWith.op_val]
  have hScal :
      (extractScalarsCosted (Or2Config.forWire w) obs).val.size = scalCountFor w ∧
      Or2ArrayAll Binary32.Finite (extractScalarsCosted (Or2Config.forWire w) obs).val := by
    unfold extractScalarsCosted
    refine or2FoldNatCosted_inv (fun i arr => arr.size = i ∧ Or2ArrayAll Binary32.Finite arr)
      (scalCountFor w) (Array.mkEmpty (scalCountFor w)) _ ⟨rfl, or2ArrayAll_empty⟩ ?_
    intro j arr _ ⟨hSz, hF⟩
    rw [CostedWith.op_val]
    refine ⟨by rw [Array.size_push, hSz], or2ArrayAll_push hF ?_⟩
    split
    · split
      · exact or2Admit32_finite _
      · exact or2Zero32_finite
    · exact or2Zero32_finite
  have hReg := registerTokens_preserves_wf w st.chan st.pair st.base.stepIdx obs.tokens
    hWf.chanWf hWf.pairWf
  let reg := (registerTokensCosted st.chan st.pair st.base.stepIdx obs.tokens).val
  have hSt1Wf : Or2WellFormed w
      { base := st.base, chan := reg.chan, pair := reg.pair, alloc := st.alloc, prev := st.prev } :=
    ⟨hWf.baseWf, hReg.1, hReg.2.1, hWf.allocWf, hWf.prevWf⟩
  have hExt := extractActiveFeats_preserves_wf w
    { base := st.base, chan := reg.chan, pair := reg.pair, alloc := st.alloc, prev := st.prev }
    reg.curPresent reg.curSlotVal (extractScalarsCosted (Or2Config.forWire w) obs).val hSt1Wf hScal.2
  have hIdleAll : st.base.stepIdx.toNat < minEvalSeen →
      (extractActiveFeatsCosted (Or2Config.forWire w)
        { base := st.base, chan := reg.chan, pair := reg.pair, alloc := st.alloc, prev := st.prev }
        reg.curPresent reg.curSlotVal (extractScalarsCosted (Or2Config.forWire w) obs).val).val.2.size = 0 ∧
      (extractActiveFeatsCosted (Or2Config.forWire w)
        { base := st.base, chan := reg.chan, pair := reg.pair, alloc := st.alloc, prev := st.prev }
        reg.curPresent reg.curSlotVal (extractScalarsCosted (Or2Config.forWire w) obs).val).val.1 = st.alloc := by
    intro hLt
    have hChZ : reg.chan.admittedChans.size = 0 := by
      rw [hReg.2.2.2.2.2.2.1]; exact hWf.chanWf.admittedChansIdle hLt
    have hPrZ : reg.pair.admittedPairs.size = 0 := by
      rw [hReg.2.2.2.2.2.2.2]; exact hWf.pairWf.admittedPairsIdle hLt
    have hIdle := hExt.2.2.2 hChZ hPrZ
    exact ⟨hIdle.2, hIdle.1⟩
  refine ⟨⟨hWf.baseWf, hReg.1, hReg.2.1, hExt.1, hWf.prevWf⟩,
    ⟨hExt.2.1, hExt.2.2.1, fun hLt => (hIdleAll hLt).1, hReg.2.2.1.symm ▸ obs.tokensBounded,
      hReg.2.2.2.1, hScal.1, hScal.2, hReg.2.2.2.2.1, hReg.2.2.2.2.2.1⟩,
    trivial, hReg.2.2.2.2.2.2.1, hReg.2.2.2.2.2.2.2, hIdleAll⟩

theorem evalAllocQ_size_and_finite (w : Acorn.Wire.WireInterface) (st : Or2State)
    (curFeats : Array Or2ActiveFeat) :
    let q := (evalAllocQCosted (Or2Config.forWire w) st curFeats).val
    q.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Binary32.Finite q := by
  unfold evalAllocQCosted
  rw [CostedWith.ite_val]
  split
  · rw [or2ReplicateArrayCosted_val]
    exact ⟨Array.size_replicate, or2ArrayAll_replicate _ or2Zero32_finite⟩
  · refine or2FoldNatCosted_inv (fun i out => out.size = i ∧ Or2ArrayAll Binary32.Finite out)
      w.iface.maxActions.word.toNat (Array.mkEmpty _) _ ⟨rfl, or2ArrayAll_empty⟩ ?_
    intro a out _ ⟨hSz, hF⟩
    rw [or2CostedBind_val, CostedWith.op_val]
    unfold evalAllocQActionCosted
    rw [or2CostedBind_val, CostedWith.op_val]
    exact ⟨by rw [Array.size_push, hSz], or2ArrayAll_push hF (or2Admit32_finite _)⟩

private theorem allocReadoutPass2_preserves (n : Nat) (betaAlloc : Array Binary32)
    (prevFeats : Array Or2ActiveFeat) (live : Array Or2LiveFeat)
    (entryStride paOff : Nat) (eff : Binary32)
    (hBSz : betaAlloc.size = n) (hBB : Or2ArrayAll or2BetaLinRange.Contains betaAlloc)
    (hLive : Or2ArrayAll (fun lf : Or2LiveFeat => or2BetaLinRange.Contains lf.beta1) live) :
    let r2 := (allocReadoutPass2Costed betaAlloc prevFeats live entryStride paOff eff).val
    r2.1.size = n ∧ Or2ArrayAll or2BetaLinRange.Contains r2.1 := by
  have hFoldDecay : ∀ (dDecay : Binary32),
      let out := (or2FoldNatCosted live.size betaAlloc fun curB m =>
        let lf := if h : m < live.size then live[m] else ⟨0, or2BetaMaxLin⟩
        let f := getFeat prevFeats lf.featIdx
        let idx := f.entry.toNat * entryStride + paOff + f.basis.toNat
        let bFinal :=
          if abs32 f.val != .zero then or2UpdateBeta32 lf.beta1 dDecay else lf.beta1
        CostedWith.op .readoutUpdate (setB32 curB idx bFinal)).val
      out.size = n ∧ Or2ArrayAll or2BetaLinRange.Contains out := by
    intro dDecay
    refine or2FoldNatCosted_const_inv
      (fun bA => bA.size = n ∧ Or2ArrayAll or2BetaLinRange.Contains bA)
      live.size betaAlloc _ ⟨hBSz, hBB⟩ ?_
    intro m bA _ ⟨hS, hB⟩
    rw [CostedWith.op_val]
    refine ⟨(setB32_size _ _ _).trans hS, or2ArrayAll_setB32 hB _ ?_⟩
    by_cases hNz : (abs32 (getFeat prevFeats (if h : m < live.size then live[m] else ⟨0, or2BetaMaxLin⟩).featIdx).val != Binary32.zero) = true
    · simp only [hNz, ↓reduceIte]; exact or2UpdateBeta32_contains _ _
    · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : m < live.size
      · simp only [hm, ↓reduceDIte]; exact hLive m hm
      · simp only [hm, ↓reduceDIte]; exact or2BetaMaxLin_in_range
  have hFoldNoDecay :
      let out := (or2FoldNatCosted live.size betaAlloc fun curB m =>
        let lf := if h : m < live.size then live[m] else ⟨0, or2BetaMaxLin⟩
        let f := getFeat prevFeats lf.featIdx
        let idx := f.entry.toNat * entryStride + paOff + f.basis.toNat
        CostedWith.op .readoutUpdate (setB32 curB idx lf.beta1)).val
      out.size = n ∧ Or2ArrayAll or2BetaLinRange.Contains out := by
    refine or2FoldNatCosted_const_inv
      (fun bA => bA.size = n ∧ Or2ArrayAll or2BetaLinRange.Contains bA)
      live.size betaAlloc _ ⟨hBSz, hBB⟩ ?_
    intro m bA _ ⟨hS, hB⟩
    rw [CostedWith.op_val]
    refine ⟨(setB32_size _ _ _).trans hS, or2ArrayAll_setB32 hB _ ?_⟩
    by_cases hm : m < live.size
    · simp only [hm, ↓reduceDIte]; exact hLive m hm
    · simp only [hm, ↓reduceDIte]; exact or2BetaMaxLin_in_range
  unfold allocReadoutPass2Costed
  rw [CostedWith.ite_val]
  by_cases hEta : or2EtaLin.less eff = true
  · simp only [hEta, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
    exact hFoldDecay _
  · simp only [hEta, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
    exact hFoldNoDecay

theorem updateAllocReadout_preserves_wf (w : Acorn.Wire.WireInterface) (alloc : Or2AllocTable)
    (prevFeats : Array Or2ActiveFeat) (pa : Nat) (td : Binary32)
    (hA : Or2AllocWellFormed w alloc) :
    Or2AllocWellFormed w (updateAllocReadoutCosted (Or2Config.forWire w) alloc prevFeats pa td).val := by
  unfold updateAllocReadoutCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact hA
  · rw [or2CostedBind_val]
    let p1 := (allocReadoutPass1FieldsCosted (Or2Config.forWire w) alloc.allocKey alloc.allocOcc
      alloc.betaAlloc alloc.hAlloc alloc.vAlloc prevFeats pa td).val
    have hP1 :
        p1.vAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Nonneg32 p1.vAlloc ∧
        Or2ArrayAll (fun lf : Or2LiveFeat => or2BetaLinRange.Contains lf.beta1) p1.live := by
      dsimp only [p1]
      unfold allocReadoutPass1FieldsCosted
      refine or2FoldNatCosted_const_inv (fun (acc : ReadoutPass1Acc) =>
        acc.vAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
            w.iface.maxActions.word.toNat * basisDimFor w ∧
        Or2ArrayAll Nonneg32 acc.vAlloc ∧
        Or2ArrayAll (fun lf : Or2LiveFeat => or2BetaLinRange.Contains lf.beta1) acc.live)
        prevFeats.size _ _ ⟨hA.vAllocSize, hA.vAllocNonneg, or2ArrayAll_empty⟩ ?_
      intro k acc _ ⟨hVS, hVN, hL⟩
      rw [CostedWith.op_val]
      split
      · exact ⟨hVS, hVN, hL⟩
      · exact ⟨(setB32_size _ _ _).trans hVS,
          or2ArrayAll_setB32 hVN _ (or2ComputeDb_vNew_nonneg _ _ _ _),
          or2ArrayAll_push hL (or2UpdateBeta32_contains _ _)⟩
    rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]
      exact { hA with vAllocSize := hP1.1, vAllocNonneg := hP1.2.1 }
    · rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val]
      let entryStride := (Or2Config.forWire w).actCount * (Or2Config.forWire w).basisDim
      let paOff := pa * (Or2Config.forWire w).basisDim
      have hP2 := allocReadoutPass2_preserves
        (allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w)
        alloc.betaAlloc prevFeats p1.live entryStride paOff p1.eff
        hA.betaAllocSize hA.betaAllocBounded hP1.2.2
      let r2 := (allocReadoutPass2Costed alloc.betaAlloc prevFeats p1.live entryStride paOff p1.eff).val
      let r3 := (allocReadoutPass3Costed alloc.wAlloc alloc.hAlloc prevFeats p1.live
        entryStride paOff td r2.2).val
      have hP3 :
          r3.wAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
              w.iface.maxActions.word.toNat * basisDimFor w ∧
          Or2ArrayAll Binary32.Finite r3.wAlloc ∧
          r3.hAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
              w.iface.maxActions.word.toNat * basisDimFor w ∧
          Or2ArrayAll Binary32.Finite r3.hAlloc := by
        dsimp only [r3]
        unfold allocReadoutPass3Costed
        refine or2FoldNatCosted_const_inv (fun (ra : ReadoutPass3Acc) =>
          ra.wAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
              w.iface.maxActions.word.toNat * basisDimFor w ∧
          Or2ArrayAll Binary32.Finite ra.wAlloc ∧
          ra.hAlloc.size = allocCapFor w.iface.maxActions.word.toNat *
              w.iface.maxActions.word.toNat * basisDimFor w ∧
          Or2ArrayAll Binary32.Finite ra.hAlloc)
          p1.live.size ⟨alloc.wAlloc, alloc.hAlloc⟩ _
          ⟨hA.wAllocSize, hA.wAllocFinite, hA.hAllocSize, hA.hAllocFinite⟩ ?_
        intro m ra _ ⟨hWS, hWF, hHS, hHF⟩
        rw [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans hWS, or2ArrayAll_setB32 hWF _ (or2SaturateWeight_finite _),
          (setB32_size _ _ _).trans hHS, or2ArrayAll_setB32 hHF _ (or2SaturateWeight_finite _)⟩
      exact { hA with
        wAllocSize := hP3.1, wAllocFinite := hP3.2.1,
        betaAllocSize := hP2.1, betaAllocBounded := hP2.2,
        hAllocSize := hP3.2.2.1, hAllocFinite := hP3.2.2.2,
        vAllocSize := hP1.1, vAllocNonneg := hP1.2.1 }

theorem or2PostLearn_preserves_wf (w : Acorn.Wire.WireInterface) (st : Or2State)
    (cur : Or2StepCache) (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32)
    (hWf : Or2WellFormed w st) (hCur : Or2StepCacheWellFormed w st.base.stepIdx cur) :
    Or2WellFormed w
      (or2PostLearnCosted (Or2Config.forWire w) st cur hasPrev pa rewNorm td).val := by
  have hNextPrev : Or2PrevWellFormed w (satIncU64 st.base.stepIdx)
      { prevFeats := cur.curFeats, prevToks := cur.curToks, prevScal := cur.curScal } :=
    ⟨hCur.curFeatsLe, hCur.curFeatsWf,
      fun hLt => hCur.curFeatsIdle (Nat.lt_of_le_of_lt (satIncU64_le st.base.stepIdx) hLt),
      hCur.curToksLe, hCur.curToksValid, hCur.curScalSize, hCur.curScalFinite⟩
  unfold or2PostLearnCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    exact ⟨{ hWf.baseWf with },
      chanBank_wf_mono (satIncU64_le st.base.stepIdx) hWf.chanWf,
      pairBank_wf_mono (satIncU64_le st.base.stepIdx) hWf.pairWf,
      hWf.allocWf, hNextPrev⟩
  · simp only [or2CostedBind_val, CostedWith.op_val]
    have hAlloc1 := updateAllocReadout_preserves_wf w st.alloc st.prev.prevFeats pa td hWf.allocWf
    let bRes := (updateBaselineCosted (Or2Config.forWire w) st.base st.prev.prevScal pa rewNorm).val
    have hBase1 := updateBaseline_preserves_wf w st.base st.prev.prevScal pa rewNorm hWf.baseWf
    let cRes := (updateChanPredictorsCosted (Or2Config.forWire w) st.chan st.prev.prevToks
      st.prev.prevScal st.base.stepIdx pa bRes.2).val
    have hChan1 := updateChanPredictors_preserves_wf w st.chan st.prev.prevToks st.prev.prevScal
      st.base.stepIdx pa bRes.2 hWf.chanWf hBase1.2.2.2
    let chan2 := (refreshAdmittedChansCosted cRes.1).val
    have hChan2 := refreshAdmittedChans_preserves_wf w (satIncU64 st.base.stepIdx) cRes.1 hChan1
    have hPair1 := updatePairPredictors_preserves_wf chan2 st.pair cRes.2
      st.base.stepIdx pa bRes.2 hWf.pairWf
    have hStepEq : bRes.1.stepIdx = st.base.stepIdx := hBase1.2.1
    refine ⟨{ hBase1.1 with }, ?_, ?_, hAlloc1, ?_⟩
    · change Or2ChanWellFormed w (satIncU64 bRes.1.stepIdx) chan2
      rw [hStepEq]; exact hChan2
    · change Or2PairWellFormed (satIncU64 bRes.1.stepIdx)
        (updatePairPredictorsCosted chan2 st.pair cRes.2
          st.base.stepIdx pa bRes.2).val
      rw [hStepEq]; exact hPair1
    · change Or2PrevWellFormed w (satIncU64 bRes.1.stepIdx) _
      rw [hStepEq]; exact hNextPrev


end Acorn.Or2
