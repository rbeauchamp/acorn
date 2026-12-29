module

public import AcornPrimitives.CsluOr2Or3Step
public import AcornPrimitives.Or2WfPart2
public import AcornPrimitives.Or3WfPart1

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

private theorem rebuildCtrlChans_loop_wf (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (stepNext : UInt64)
    (d : Or3DiscoverState) (hDW : Or3DiscoverWellFormed w stepNext d)
    (nBound : Nat) (hNBLe : nBound ≤ cMax)
    (tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 tauSqScaled64 : Binary64) :
    let actCount := (Or3Config.forWire w).actCount
    let initAut : AutArrays :=
      ⟨d.autChg, d.autPTries, d.autQRev, d.autRTries, d.autAdm, d.autGen⟩
    let res := (or3FoldNatCosted nBound (CtrlRebuildAcc.mk d.ctrl (Array.mkEmpty nBound) 0 initAut)
      fun acc s =>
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
                CostedWith.ite d.everOverflowed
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
                        aut := curAut })))).val
    let rb : Or3DiscoverState × Bool :=
      ({ ctrl := res.ctrl
         evtO := d.evtO, evtE := d.evtE, evtGen := d.evtGen, prevPolicyPi := d.prevPolicyPi
         trTag := d.trTag, trGen := d.trGen, trPred := d.trPred, trLru := d.trLru
         naTag := d.naTag, naGen := d.naGen, naPred := d.naPred, naLru := d.naLru
         ctrlChans := res.ctrlChans
         activeSetHash := res.newHash
         everOverflowed := d.everOverflowed
         autChg := res.aut.autChg
         autPTries := res.aut.autPTries
         autQRev := res.aut.autQRev
         autRTries := res.aut.autRTries
         autAdm := res.aut.autAdm
         autGen := res.aut.autGen },
       res.newHash != d.activeSetHash)
    Or3DiscoverWellFormed w stepNext rb.1 ∧
    (stepNext.toNat ≤ or3MinEvalSeen → rb.2 = false) := by
  dsimp only
  let actCount := (Or3Config.forWire w).actCount
  let nEvt := cMax * w.iface.maxActions.word.toNat
  let initAut : AutArrays :=
    ⟨d.autChg, d.autPTries, d.autQRev, d.autRTries, d.autAdm, d.autGen⟩
  let rebF : CtrlRebuildAcc → Nat → CostedWith Or3Site CtrlRebuildAcc := fun acc s =>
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
            CostedWith.ite d.everOverflowed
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
                    aut := curAut })))
  have hInv := or3FoldNatCosted_inv
    (fun k (acc : CtrlRebuildAcc) =>
      acc.ctrl.size = cMax ∧
      Or2ArrayAll (Or3CtrlChan.WellFormed stepNext) acc.ctrl ∧
      acc.ctrlChans.size ≤ k ∧
      Or2ArrayAll (fun s : UInt16 => s.toNat < cMax) acc.ctrlChans ∧
      (stepNext.toNat ≤ or3MinEvalSeen → acc.ctrlChans.size = 0) ∧
      (stepNext.toNat ≤ or3MinEvalSeen → acc.newHash = 0) ∧
      AutArraysWf nEvt acc.aut)
    nBound ⟨d.ctrl, Array.mkEmpty nBound, 0, initAut⟩ rebF
    ⟨hDW.ctrlSize, hDW.ctrlWf, Nat.zero_le _, or2ArrayAll_empty, fun _ => rfl, fun _ => rfl,
      autArraysWf_of_disc w stepNext d hDW⟩
    (fun k acc hk ⟨hCSz, hCWf, hCCLe, hCCV, hCCIdle, hHashIdle, hAutWf⟩ => by
      dsimp only [rebF]
      have hKLt : k < cMax := Nat.lt_of_lt_of_le hk hNBLe
      have hC : Or3CtrlChan.WellFormed stepNext (getCtrlChan acc.ctrl k) :=
        getCtrlChan_prop hCWf (ctrlChan_empty_wf stepNext) k
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]
        refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
          or3ArrayAll_setCtrlChan hCWf k
            ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
              hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
              hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.1,
              hC.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              (fun h => by cases h)⟩,
          Nat.le_succ_of_le hCCLe, hCCV, hCCIdle, hHashIdle, hAutWf⟩
      · rename_i hOcValid
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hOcValid
        have hOcGenNe : (getChan or2Chans k).gen ≠ 0 := hOcValid.2
        rw [CostedWith.ite_val]
        split
        · rw [or3CostedBind_val, CostedWith.op_val]
          have hEmptyGen : Or3CtrlChan.WellFormed stepNext
              { Or3CtrlChan.empty with gen := (getChan or2Chans k).gen } :=
            ⟨hOcGenNe, (ctrlChan_empty_wf stepNext).2.1, (ctrlChan_empty_wf stepNext).2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.1, (ctrlChan_empty_wf stepNext).2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.1, (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
            or3ArrayAll_setCtrlChan hCWf k hEmptyGen,
            Nat.le_succ_of_le hCCLe, hCCV, hCCIdle, hHashIdle,
            resetAutSlot_wf nEvt actCount k (getChan or2Chans k).gen acc.aut hAutWf⟩
        · have hC' := updateCtrlChanFlags_wf stepNext (getCtrlChan acc.ctrl k)
            tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 hC
          have hKToU16 : k.toUInt16.toNat < cMax := by
            rw [Nat.toUInt16, UInt16.toNat_ofNat']
            change k % 65536 < cMax
            rw [Nat.mod_eq_of_lt (Nat.lt_trans hKLt (by unfold cMax; decide))]
            exact hKLt
          have hNotInOfLe : stepNext.toNat ≤ or3MinEvalSeen →
              (updateCtrlChanFlags (getCtrlChan acc.ctrl k)
                tauCh64 tauSq64 halfTau64 stayHi64 stayLo64).inState = false := by
            intro hLe
            cases hIn : (updateCtrlChanFlags (getCtrlChan acc.ctrl k)
                tauCh64 tauSq64 halfTau64 stayHi64 stayLo64).inState
            · rfl
            · exfalso
              have hMaxVal : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
              have hM16 : or3MinEvalSeen = 16 := rfl
              have hNotMax : stepNext ≠ or2U64Max := by
                intro heq; rw [heq, hMaxVal] at hLe; omega
              have ⟨_, hStayB, _, _, hPerC', _, _, hE1B, _, _, _, _, _, hFastC', hInC'⟩ := hC'
              rcases hInC' hIn with hp | hf
              · have hGe := hPerC' hp
                rcases hStayB with hB | hM
                · unfold or3MinEvalSeen minEvalSeen at hGe hLe; omega
                · exact hNotMax hM
              · have hGe := hFastC' hf
                rcases hE1B with hB | hM
                · unfold or3MinEvalSeen minEvalSeen at hGe hLe; omega
                · exact hNotMax hM
          rw [CostedWith.ite_val]
          split
          · rw [or3CostedBind_val, CostedWith.op_val]
            have hAdmOut :
                let autEval := (CostedWith.ite
                  (updateCtrlChanFlags (getCtrlChan acc.ctrl k)
                    tauCh64 tauSq64 halfTau64 stayHi64 stayLo64).inState
                  (fun _ => evalAutChanCosted actCount (k * actCount) autNEffMax tauSqScaled64
                    acc.aut.autChg acc.aut.autPTries acc.aut.autQRev acc.aut.autRTries acc.aut.autAdm)
                  (fun _ => clearAutAdmSlotCosted actCount (k * actCount) acc.aut.autAdm)).val
                autEval.1.size = nEvt ∧
                Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) autEval.1 := by
              rw [CostedWith.ite_val]
              split
              · exact evalAutChan_preserves nEvt actCount (k * actCount) autNEffMax tauSqScaled64
                  acc.aut.autChg acc.aut.autPTries acc.aut.autQRev acc.aut.autRTries acc.aut.autAdm
                  hAutWf.autAdmSize hAutWf.autAdmValid
              · have hCl := clearAutAdmSlot_preserves nEvt actCount (k * actCount) acc.aut.autAdm
                  hAutWf.autAdmSize hAutWf.autAdmValid
                exact ⟨hCl.1, hCl.2.1⟩
            refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
              or3ArrayAll_setCtrlChan hCWf k hC', ?_, ?_, ?_, ?_,
              ⟨hAutWf.autChgSize, hAutWf.autChgLe, hAutWf.autPTriesSize,
               hAutWf.autQRevSize, hAutWf.autQRevLe, hAutWf.autRTriesSize,
               hAdmOut.1, hAdmOut.2, hAutWf.autGenSize⟩⟩
            · split
              · rw [Array.size_push]; omega
              · dsimp only; omega
            · split
              · exact or2ArrayAll_push hCCV hKToU16
              · exact hCCV
            · intro hLe
              simp only [hNotInOfLe hLe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact hCCIdle hLe
            · intro hLe
              simp only [hNotInOfLe hLe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact hHashIdle hLe
          · rw [CostedWith.op_val]
            refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
              or3ArrayAll_setCtrlChan hCWf k hC', ?_, ?_, ?_, ?_, hAutWf⟩
            · split
              · rw [Array.size_push]; omega
              · dsimp only; omega
            · split
              · exact or2ArrayAll_push hCCV hKToU16
              · exact hCCV
            · intro hLe
              simp only [hNotInOfLe hLe, Bool.false_eq_true, ↓reduceIte]
              exact hCCIdle hLe
            · intro hLe
              simp only [hNotInOfLe hLe, Bool.false_eq_true, ↓reduceIte]
              exact hHashIdle hLe)
  have hAutOut := hInv.2.2.2.2.2.2
  refine ⟨{ hDW with
      ctrlSize := hInv.1
      ctrlWf := hInv.2.1
      ctrlChansLe := Nat.le_trans hInv.2.2.1 hNBLe
      ctrlChansValid := hInv.2.2.2.1
      ctrlChansIdle := hInv.2.2.2.2.1
      activeHashIdle := hInv.2.2.2.2.2.1
      autChgSize := hAutOut.autChgSize
      autChgLe := hAutOut.autChgLe
      autPTriesSize := hAutOut.autPTriesSize
      autQRevSize := hAutOut.autQRevSize
      autQRevLe := hAutOut.autQRevLe
      autRTriesSize := hAutOut.autRTriesSize
      autAdmSize := hAutOut.autAdmSize
      autAdmValid := hAutOut.autAdmValid
      autGenSize := hAutOut.autGenSize }, ?_⟩
  intro hLe
  rw [hInv.2.2.2.2.2.1 hLe, hDW.activeHashIdle hLe]
  rfl

private theorem rebuildCtrlChans_preserves_wf_and_idle (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16) (stepNext : UInt64)
    (d : Or3DiscoverState) (hDW : Or3DiscoverWellFormed w stepNext d) :
    let rb := (rebuildCtrlChansCosted (Or3Config.forWire w).actCount or2Chans or2NChans d).val
    Or3DiscoverWellFormed w stepNext rb.1 ∧
    (stepNext.toNat ≤ or3MinEvalSeen → rb.2 = false) := by
  dsimp only
  unfold rebuildCtrlChansCosted
  dsimp only
  rw [or3CostedBind_val, CostedWith.op_val]
  exact rebuildCtrlChans_loop_wf w or2Chans stepNext d hDW
    (min cMax or2NChans.toNat) (Nat.min_le_left _ _) _ _ _ _ _ _

theorem updateStateChannels_preserves_wf_and_idle (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (disc : Or3DiscoverState)
    (hStep : stepIdx ≠ 0)
    (hD : Or3DiscoverWellFormed w stepIdx disc) :
    let r := (updateStateChannelsCosted (Or3Config.forWire w) or2Chans or2NChans prevToks curToks
      stepIdx pa disc).val
    Or3DiscoverWellFormed w (satIncU64 stepIdx) r.1 ∧
    ((satIncU64 stepIdx).toNat ≤ or3MinEvalSeen → r.2 = false) := by
  dsimp only
  let stepNext := satIncU64 stepIdx
  have hStepLe : stepIdx.toNat ≤ stepNext.toNat := satIncU64_le stepIdx
  unfold updateStateChannelsCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨discover_wf_mono hStepLe hD, fun _ => rfl⟩
  · simp only [or3CostedBind_val]
    have hScratchSize :
        (buildPrevTokScratchCosted prevToks).val.prevPresent.size = cMax := by
      unfold buildPrevTokScratchCosted
      simp only [or3CostedBind_val, or3ReplicateArrayCosted_val]
      exact or3FoldNatCosted_const_inv (fun a : PrevTokScratch => a.prevPresent.size = cMax)
        prevToks.size _ _ Array.size_replicate (fun _ acc _ hSz => by
          rw [CostedWith.op_val]
          split
          · exact (setBool_size _ _ _).trans hSz
          · exact hSz)
    have hLoop := or3FoldNatCosted_const_inv
      (fun acc : StateChanLoopAcc =>
        Or3DiscoverWellFormed w stepNext acc.disc ∧
        acc.scratch.prevPresent.size = cMax ∧
        (∀ i (hi : i < acc.disc.ctrl.size),
          getBool acc.scratch.prevPresent i = true →
          Or3CtrlChan.WellFormed stepIdx (acc.disc.ctrl[i]'hi)))
      curToks.size
      (StateChanLoopAcc.mk disc (buildPrevTokScratchCosted prevToks).val)
      (fun acc k =>
        updateOneStateChanCosted (Or3Config.forWire w) or2Chans stepIdx pa
          (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))
          (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
          acc (getTok curToks k))
      ⟨discover_wf_mono hStepLe hD, hScratchSize, fun i hi _ => hD.ctrlWf i hi⟩
      (fun k acc _ ⟨hDWf, hPSz, hUntouched⟩ =>
        updateOneStateChan_preserves_wf w or2Chans stepIdx pa _ _ acc (getTok curToks k)
          hStep hDWf hPSz hUntouched)
    exact rebuildCtrlChans_preserves_wf_and_idle w or2Chans or2NChans stepNext _ hLoop.1

theorem updateStateChannels_preserves_wf (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (disc : Or3DiscoverState)
    (hStep : stepIdx ≠ 0)
    (hD : Or3DiscoverWellFormed w stepIdx disc) :
    Or3DiscoverWellFormed w (satIncU64 stepIdx)
      (updateStateChannelsCosted (Or3Config.forWire w) or2Chans or2NChans prevToks curToks
        stepIdx pa disc).val.1 :=
  (updateStateChannels_preserves_wf_and_idle w or2Chans or2NChans prevToks curToks
    stepIdx pa disc hStep hD).1

theorem findOrAllocNode_preserves_wf (w : Acorn.Wire.WireInterface) (wfStepIdx lruStepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (keyHash : UInt64)
    (hN : Or3NodesWellFormed w wfStepIdx nodes) (hE : Or3EdgesWellFormed w edges) :
    let r := (findOrAllocNodeCosted (Or3Config.forWire w) nodes edges lruStepIdx keyHash).val
    Or3NodesWellFormed w wfStepIdx r.nodes ∧
    Or3EdgesWellFormed w r.edges ∧
    r.node.toNat < nStatesFor w.iface.maxActions.word.toNat := by
  dsimp only
  let cfg := Or3Config.forWire w
  let ns := nStatesFor w.iface.maxActions.word.toNat
  have hNsPos : 0 < ns := nStatesFor_pos w.iface.maxActions.word.toNat
  have hActPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  have hSetsPos : 0 < nSetsFor w.iface.maxActions.word.toNat :=
    nSetsFor_pos w.iface.maxActions.word.toNat
  let baseIdx := (keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets * nWays
  have hSetModLt : (keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets < cfg.nSets := by
    have hMaxEq : max 1 cfg.nSets = cfg.nSets := Nat.max_eq_right hSetsPos
    rw [hMaxEq]
    exact Nat.mod_lt _ hSetsPos
  have hScanWay :
      let sc := scanNodeWays nodes baseIdx keyHash
      sc.hitWay < nWays ∧ sc.emptyWay < nWays ∧ sc.lruWay < nWays := by
    unfold scanNodeWays
    dsimp only
    let step : NodeWayScan → Nat → NodeWayScan := fun acc w =>
      if acc.hit then acc
      else
        let idx := baseIdx + w
        if nodes.graphGen ≤ getU32 nodes.nodeGen idx then
          if getU64 nodes.nodeKey idx == keyHash then
            { acc with hit := true, hitWay := w }
          else
            let lu := getU64 nodes.nodeLru idx
            if lu < acc.bestLru then { acc with lruWay := w, bestLru := lu } else acc
        else if !acc.hasEmpty then
          { acc with hasEmpty := true, emptyWay := w }
        else acc
    have hStep : ∀ (a : NodeWayScan) (way : Nat),
        a.hitWay < nWays → a.emptyWay < nWays → a.lruWay < nWays → way < nWays →
        (step a way).hitWay < nWays ∧ (step a way).emptyWay < nWays ∧
        (step a way).lruWay < nWays := by
      intro a way h1 h2 h3 hw
      dsimp only [step]
      split
      · exact ⟨h1, h2, h3⟩
      · split
        · split
          · exact ⟨hw, h2, h3⟩
          · split
            · exact ⟨h1, h2, hw⟩
            · exact ⟨h1, h2, h3⟩
        · split
          · exact ⟨h1, hw, h3⟩
          · exact ⟨h1, h2, h3⟩
    have s0 : (⟨false, 0, false, 0, 0, or2U64Max⟩ : NodeWayScan).hitWay < nWays ∧
        (⟨false, 0, false, 0, 0, or2U64Max⟩ : NodeWayScan).emptyWay < nWays ∧
        (⟨false, 0, false, 0, 0, or2U64Max⟩ : NodeWayScan).lruWay < nWays := by
      unfold nWays; decide
    have s1 := hStep _ 0 s0.1 s0.2.1 s0.2.2 (by unfold nWays; decide)
    have s2 := hStep _ 1 s1.1 s1.2.1 s1.2.2 (by unfold nWays; decide)
    have s3 := hStep _ 2 s2.1 s2.2.1 s2.2.2 (by unfold nWays; decide)
    exact hStep _ 3 s3.1 s3.2.1 s3.2.2 (by unfold nWays; decide)
  have hChosenLt : ∀ way, way < nWays →
      let ch := baseIdx + way
      ch < ns ∧ ch.toUInt16.toNat < ns := by
    intro way hw
    have hLt : baseIdx + way < ns := by
      change (keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets * nWays + way <
        cfg.nSets * nWays
      have hMul : ((keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets + 1) * nWays ≤
          cfg.nSets * nWays := Nat.mul_le_mul_right nWays hSetModLt
      rw [Nat.add_mul, Nat.one_mul] at hMul
      omega
    have hNsLe : ns ≤ 4096 := nStatesFor_le_4096 w.iface.maxActions.word.toNat
    have hU16 : (baseIdx + way).toUInt16.toNat = baseIdx + way := by
      rw [Nat.toUInt16, UInt16.toNat_ofNat']
      change (baseIdx + way) % 65536 = baseIdx + way
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hLt, by rw [hU16]; exact hLt⟩
  unfold findOrAllocNodeCosted
  dsimp only
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    have hCh := hChosenLt _ hScanWay.1
    exact ⟨{ hN with nodeLruSize := (setU64_size _ _ _).trans hN.nodeLruSize }, hE, hCh.2⟩
  · simp only [or3CostedBind_val, CostedWith.op_val]
    have hClearIn :
        ∀ (ch : Nat),
          let inE' := (clearNodeInEdgesCosted nodes.inEdges ch).val
          inE'.size = ns * inDeg ∧
          Or2ArrayAll (Or3InEdge.WellFormed ns w.iface.maxActions.word.toNat) inE' := by
      intro ch
      unfold clearNodeInEdgesCosted
      exact or3FoldNatCosted_const_inv
        (fun arr : Array Or3InEdge => arr.size = ns * inDeg ∧
          Or2ArrayAll (Or3InEdge.WellFormed ns w.iface.maxActions.word.toNat) arr)
        inDeg nodes.inEdges _ ⟨hN.inEdgesSize, hN.inEdgesWf⟩
        (fun _ arr _ ⟨hS, hW⟩ => by
          rw [CostedWith.op_val]
          exact ⟨(setInEdge_size _ _ _).trans hS,
            or3ArrayAll_setInEdge hW _ ⟨hNsPos, hActPos⟩⟩)
    have hClearOut :
        ∀ (ch : Nat),
          Or3EdgesWellFormed w (clearNodeOutEdgesCosted (Or3Config.forWire w) edges ch).val := by
      intro ch
      unfold clearNodeOutEdgesCosted
      exact or3FoldNatCosted_const_inv (Or3EdgesWellFormed w) w.iface.maxActions.word.toNat edges _ hE
        (fun a ed _ hEd => by
          rw [or3CostedBind_val, CostedWith.op_val]
          have hScal :
              let sp := (clearEdgeScalarsCosted ed.edgeRs ed.edgeQs
                ((ch * (Or3Config.forWire w).actCount + a) * (Or3Config.forWire w).scalCount)
                (Or3Config.forWire w).scalCount).val
              sp.1.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
              Or2ArrayAll Binary32.Finite sp.1 ∧
              sp.2.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
              Or2ArrayAll Binary32.Finite sp.2 := by
            unfold clearEdgeScalarsCosted
            exact or3FoldNatCosted_const_inv
              (fun p : Array Binary32 × Array Binary32 =>
                p.1.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
                Or2ArrayAll Binary32.Finite p.1 ∧
                p.2.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
                Or2ArrayAll Binary32.Finite p.2)
              (Or3Config.forWire w).scalCount (ed.edgeRs, ed.edgeQs) _
              ⟨hEd.edgeRsSize, hEd.edgeRsFinite, hEd.edgeQsSize, hEd.edgeQsFinite⟩
              (fun _ p _ ⟨h1, h2, h3, h4⟩ => by
                rw [CostedWith.op_val]
                exact ⟨(setB32_size _ _ _).trans h1, or2ArrayAll_setB32 h2 _ or2Zero32_finite,
                  (setB32_size _ _ _).trans h3, or2ArrayAll_setB32 h4 _ or2Zero32_finite⟩)
          exact
            { edgeNextSize := (setU16_size _ _ _).trans hEd.edgeNextSize
              edgeNextValid := or2ArrayAll_setU16 hEd.edgeNextValid _ hNsPos
              edgeNextGenSize := (setU32_size _ _ _).trans hEd.edgeNextGenSize
              edgeHasNextSize := (setU8_size _ _ _).trans hEd.edgeHasNextSize
              edgeHasNextValid := or3ArrayAll_setU8 hEd.edgeHasNextValid _ (by decide)
              edgeDetProbSize := (setB32_size _ _ _).trans hEd.edgeDetProbSize
              edgeDetProbNonneg := or2ArrayAll_setB32 hEd.edgeDetProbNonneg _ or2Zero32_nonneg
              edgeVisitsSize := (setU8_size _ _ _).trans hEd.edgeVisitsSize
              edgeVisitsValid := or3ArrayAll_setU8 hEd.edgeVisitsValid _ (by decide)
              edgeLastStepSize := (setU64_size _ _ _).trans hEd.edgeLastStepSize
              edgeR0Size := (setB32_size _ _ _).trans hEd.edgeR0Size
              edgeR0Finite := or2ArrayAll_setB32 hEd.edgeR0Finite _ or2Zero32_finite
              edgeRVarSize := (setB32_size _ _ _).trans hEd.edgeRVarSize
              edgeRVarNonneg := or2ArrayAll_setB32 hEd.edgeRVarNonneg _ or2Zero32_nonneg
              edgeQ0Size := (setB32_size _ _ _).trans hEd.edgeQ0Size
              edgeQ0Finite := or2ArrayAll_setB32 hEd.edgeQ0Finite _ or2Zero32_finite
              edgeRsSize := hScal.1
              edgeRsFinite := hScal.2.1
              edgeQsSize := hScal.2.2.1
              edgeQsFinite := hScal.2.2.2 })
    have hChWay : (if (scanNodeWays nodes baseIdx keyHash).hasEmpty
        then (scanNodeWays nodes baseIdx keyHash).emptyWay
        else (scanNodeWays nodes baseIdx keyHash).lruWay) < nWays := by
      split
      · exact hScanWay.2.1
      · exact hScanWay.2.2
    have hCh := hChosenLt _ hChWay
    let chIdx := baseIdx + (if (scanNodeWays nodes baseIdx keyHash).hasEmpty
      then (scanNodeWays nodes baseIdx keyHash).emptyWay
      else (scanNodeWays nodes baseIdx keyHash).lruWay)
    have hIn := hClearIn chIdx
    refine ⟨?_, hClearOut chIdx, hCh.2⟩
    exact
      { graphGenNe := hN.graphGenNe
        compositeIdle := hN.compositeIdle
        graphDetHitNonneg := hN.graphDetHitNonneg
        nodeKeySize := (setU64_size _ _ _).trans hN.nodeKeySize
        nodeGenSize := (setU32_size _ _ _).trans hN.nodeGenSize
        nodeLruSize := (setU64_size _ _ _).trans hN.nodeLruSize
        nodeVExpSize := (setB32_size _ _ _).trans hN.nodeVExpSize
        nodeVExpNonneg := or2ArrayAll_setB32 hN.nodeVExpNonneg _ or3One32_nonneg
        nodeRVarSize := (setB32_size _ _ _).trans hN.nodeRVarSize
        nodeRVarNonneg := or2ArrayAll_setB32 hN.nodeRVarNonneg _ or2Zero32_nonneg
        nodeInQSize := (setU8_size _ _ _).trans hN.nodeInQSize
        nodeInQValid := or3ArrayAll_setU8 hN.nodeInQValid _ (by decide)
        nodeInHeadSize := (setU8_size _ _ _).trans hN.nodeInHeadSize
        nodeInHeadValid := or3ArrayAll_setU8 hN.nodeInHeadValid _ (by decide)
        inEdgesSize := hIn.1
        inEdgesWf := hIn.2 }

theorem recordInEdge_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (v u : UInt16) (uGen : UInt32) (a : UInt16)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hU : u.toNat < nStatesFor w.iface.maxActions.word.toNat)
    (hA : a.toNat < w.iface.maxActions.word.toNat) :
    Or3NodesWellFormed w stepIdx
      (recordInEdgeCosted (Or3Config.forWire w) nodes v u uGen a).val := by
  unfold recordInEdgeCosted
  dsimp only
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact hN
  · rw [or3CostedBind_val, CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact hN
    · rw [CostedWith.op_val]
      have hHMod : ((getU8 nodes.nodeInHead v.toNat).toNat % inDeg + 1) % inDeg < inDeg :=
        Nat.mod_lt _ (by unfold inDeg; decide)
      have hHByte : (((getU8 nodes.nodeInHead v.toNat).toNat % inDeg + 1) % inDeg).toUInt8.toNat < inDeg := by
        rw [Nat.toUInt8, UInt8.toNat_ofNat']
        change (((getU8 nodes.nodeInHead v.toNat).toNat % inDeg + 1) % inDeg) % 256 < inDeg
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hHMod (by unfold inDeg; decide))]
        exact hHMod
      exact
        { hN with
          nodeInHeadSize := (setU8_size _ _ _).trans hN.nodeInHeadSize
          nodeInHeadValid := or3ArrayAll_setU8 hN.nodeInHeadValid _ hHByte
          inEdgesSize := (setInEdge_size _ _ _).trans hN.inEdgesSize
          inEdgesWf := or3ArrayAll_setInEdge hN.inEdgesWf _ ⟨hU, hA⟩ }

theorem pushFifo_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (fifo : Or3FifoAndPrev) (u : UInt16)
    (hN : Or3NodesWellFormed w stepIdx nodes) (hF : Or3FifoWellFormed w fifo) :
    let r := (pushFifoCosted (Or3Config.forWire w) nodes fifo u).val
    Or3NodesWellFormed w stepIdx r.nodes ∧ Or3FifoWellFormed w r.fifo ∧
    r.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold pushFifoCosted
  dsimp only
  split
  · rw [CostedWith.op_val]; exact ⟨hN, hF, rfl⟩
  · rename_i hNotSkip
    rw [CostedWith.op_val]
    dsimp only
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, Nat.not_le] at hNotSkip
    have hULt : u.toNat < nStatesFor w.iface.maxActions.word.toNat := hNotSkip.1.1
    have hCntLt : fifo.fifoCount.toNat < qCap := hNotSkip.2
    have hTailMod : (fifo.fifoTail.toNat % qCap + 1) % qCap < qCap :=
      Nat.mod_lt _ (by unfold qCap; decide)
    have hTailU32 : ((fifo.fifoTail.toNat % qCap + 1) % qCap).toUInt32.toNat < qCap := by
      rw [Nat.toUInt32, UInt32.toNat_ofNat']
      change ((fifo.fifoTail.toNat % qCap + 1) % qCap) % 4294967296 < qCap
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hTailMod (by unfold qCap; decide))]
      exact hTailMod
    have hCntInc : (fifo.fifoCount + 1).toNat ≤ qCap := by
      rw [UInt32.toNat_add, UInt32.toNat_one]
      have hQ : qCap = 1024 := rfl
      omega
    exact
      ⟨{ hN with
          nodeInQSize := (setU8_size _ _ _).trans hN.nodeInQSize
          nodeInQValid := or3ArrayAll_setU8 hN.nodeInQValid _ (by decide) },
       { hF with
          fifoQSize := (setU16_size _ _ _).trans hF.fifoQSize
          fifoQValid := or2ArrayAll_setU16 hF.fifoQValid _ hULt
          fifoTailLt := hTailU32
          fifoCountLe := hCntInc },
       rfl⟩

theorem backupEdge_preserves_wf (w : Acorn.Wire.WireInterface)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (u : UInt16) (a : Nat)
    (hE : Or3EdgesWellFormed w edges) :
    Or3EdgesWellFormed w (backupEdgeCosted (Or3Config.forWire w) nodes edges u a).val.edges := by
  unfold backupEdgeCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact hE
  · dsimp only
    rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
    have hScal :
        ∀ (ed : Or3GraphEdges) (ei : Nat) (rel gam64 : Binary64) (hasNext : Bool) (nxt : UInt16)
          (initDiff : Binary32),
          Or3EdgesWellFormed w ed →
          let qs' := (backupEdgeScalarsFieldsCosted (Or3Config.forWire w) ed.edgeQ0 ed.edgeRs
            ei rel gam64 hasNext nxt ed.edgeQs initDiff).val.edgeQs
          qs'.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
          Or2ArrayAll Binary32.Finite qs' := by
      intro ed ei rel gam64 hasNext nxt initDiff hEd
      unfold backupEdgeScalarsFieldsCosted
      exact or3FoldNatCosted_const_inv
        (fun p : BackupScalAcc =>
          p.edgeQs.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
          Or2ArrayAll Binary32.Finite p.edgeQs)
        (Or3Config.forWire w).scalCount ⟨ed.edgeQs, initDiff⟩ _
        ⟨hEd.edgeQsSize, hEd.edgeQsFinite⟩
        (fun _ p _ ⟨hS, hF⟩ => by
          rw [or3CostedBind_val, CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans hS, or2ArrayAll_setB32 hF _ (or3ProjectWeight_finite _)⟩)
    exact
      { hE with
        edgeQ0Size := (setB32_size _ _ _).trans hE.edgeQ0Size
        edgeQ0Finite := or2ArrayAll_setB32 hE.edgeQ0Finite _ (or3ProjectWeight_finite _)
        edgeQsSize := (hScal edges _ _ _ _ _ _ hE).1
        edgeQsFinite := (hScal edges _ _ _ _ _ _ hE).2 }

private theorem or3FoldNatRecCosted_val_congr {α : Type} (P : Nat → α → Prop)
    (f g : α → Nat → CostedWith Or3Site α) :
    ∀ (rem i : Nat) (acc : α),
      P i acc →
      (∀ k a, i ≤ k → k < i + rem → P k a →
        (f a k).val = (g a k).val ∧ P (k + 1) (f a k).val) →
      (or3FoldNatRecCosted rem i acc f).val = (or3FoldNatRecCosted rem i acc g).val
  | 0, _, _, _, _ => by unfold or3FoldNatRecCosted; rfl
  | rem + 1, i, acc, hAcc, hStep => by
    unfold or3FoldNatRecCosted
    rw [CostedWith.charge_val, CostedWith.charge_val, or3CostedBind_val, or3CostedBind_val]
    have ⟨hEq, hNext⟩ := hStep i acc (Nat.le_refl _) (by omega) hAcc
    rw [← hEq]
    exact or3FoldNatRecCosted_val_congr P f g rem (i + 1) (f acc i).val hNext
      (fun k a hGe hLt hP => hStep k a (by omega) (by omega) hP)

private theorem getB32_setB32_ne_or3 (arr : Array Binary32) (i j : Nat) (v : Binary32)
    (hNe : i ≠ j) : getB32 (setB32 arr i v) j = getB32 arr j := by
  unfold getB32 setB32
  split
  · rename_i hI
    have hSz : (arr.set i v hI).size = arr.size := Array.size_set hI
    by_cases hJ : j < arr.size
    · rw [dite_eq_left (hSz ▸ hJ), dite_eq_left hJ, Array.getElem_set_ne hI _ hNe]
    · rw [dite_eq_right (by omega), dite_eq_right hJ]
  · rfl

theorem evalNodeVBasisFieldsCosted_val_congr (actCount scalCount : Nat)
    (edgeQ0 qs1 qs2 : Array Binary32) (u : UInt16) (j : Nat)
    (hEq : ∀ eIdx, getB32 qs1 (eIdx * scalCount + j) = getB32 qs2 (eIdx * scalCount + j)) :
    (evalNodeVBasisFieldsCosted actCount scalCount edgeQ0 qs1 u j).val =
    (evalNodeVBasisFieldsCosted actCount scalCount edgeQ0 qs2 u j).val := by
  unfold evalNodeVBasisFieldsCosted
  dsimp only
  rw [hEq (u.toNat * actCount)]
  unfold or3FoldNatCosted
  exact or3FoldNatRecCosted_val_congr (fun _ _ => True) _ _ (actCount - 1) 0 _ trivial
    (fun k a _ _ _ => ⟨by
      rw [CostedWith.op_val, CostedWith.op_val, hEq (u.toNat * actCount + 1 + k)], trivial⟩)

theorem backupEdgeScalarsFieldsCosted_val_eq (cfg : Or3Config) (edges : Or3GraphEdges)
    (ei : Nat) (rel gam64 : Binary64) (hasValidNext : Bool) (nxt : UInt16)
    (initDiff : Binary32) :
    (backupEdgeScalarsFieldsCosted cfg edges.edgeQ0 edges.edgeRs ei rel gam64 hasValidNext nxt
      edges.edgeQs initDiff).val =
    (backupEdgeScalarsCosted cfg edges ei rel gam64 hasValidNext nxt edges.edgeQs initDiff).val := by
  unfold backupEdgeScalarsFieldsCosted backupEdgeScalarsCosted or3FoldNatCosted
  refine or3FoldNatRecCosted_val_congr
    (fun (j : Nat) (acc : BackupScalAcc) => ∀ eIdx k, j ≤ k → k < cfg.scalCount →
      getB32 acc.edgeQs (eIdx * cfg.scalCount + k) =
      getB32 edges.edgeQs (eIdx * cfg.scalCount + k))
    _ _ cfg.scalCount 0 (BackupScalAcc.mk edges.edgeQs initDiff)
    (fun _ _ _ _ => rfl) ?_
  intro j acc _ hJLt hP
  have hJLt' : j < cfg.scalCount := by omega
  have hVB : (evalNodeVBasisFieldsCosted cfg.actCount cfg.scalCount edges.edgeQ0 acc.edgeQs nxt j).val =
      (evalNodeVBasisCosted cfg.actCount cfg.scalCount edges nxt j).val := by
    unfold evalNodeVBasisCosted
    exact evalNodeVBasisFieldsCosted_val_congr cfg.actCount cfg.scalCount edges.edgeQ0 acc.edgeQs
      edges.edgeQs nxt j (fun eIdx => hP eIdx j (Nat.le_refl j) hJLt')
  refine ⟨?_, ?_⟩
  · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val, CostedWith.op_val,
      CostedWith.ite_val, CostedWith.ite_val]
    cases hasValidNext
    · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
    · simp only [↓reduceIte, or3CostedBind_val, CostedWith.op_val, hVB]
  · intro eIdx k hGe hKLt
    rw [or3CostedBind_val, CostedWith.op_val]
    dsimp only
    have hNe : ei * cfg.scalCount + j ≠ eIdx * cfg.scalCount + k := by
      intro hEq
      have hMod := congrArg (· % cfg.scalCount) hEq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hJLt', Nat.mod_eq_of_lt hKLt] at hMod
      omega
    rw [getB32_setB32_ne_or3 _ _ _ _ hNe]
    exact hP eIdx k (by omega) hKLt

theorem evalEdgeExp_nonneg (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) (a : Nat) :
    Nonneg32 (evalEdgeExp cfg nodes edges stepIdx u a) := by
  have hNov : ∀ (vis : UInt8) (s lst : UInt64), Nonneg32 (evalEdgeNov vis s lst) := by
    intro vis s lst
    unfold evalEdgeNov
    split
    · exact or3One32_nonneg
    · dsimp only
      by_cases hA : ((if lst ≤ s then s - lst else 0) == 0) = true
      · rw [ite_eq_left hA]; exact or2Zero32_nonneg
      · rw [ite_eq_right hA]; exact or2AdmitNonneg32_nonneg _
  have hMax : ∀ (x y : Binary32), Nonneg32 x → Nonneg32 y →
      Nonneg32 (if x.less y then y else x) := by
    intro x y hx hy
    split
    · exact hy
    · exact hx
  unfold evalEdgeExp
  split
  · exact or2Zero32_nonneg
  · dsimp only
    apply hMax
    · exact hNov _ _ _
    · split
      · split
        · exact or2AdmitNonneg32_nonneg _
        · exact or2Zero32_nonneg
      · exact or2Zero32_nonneg

theorem recomputeNodeVExp_nonneg (w : Acorn.Wire.WireInterface) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) :
    Nonneg32 (recomputeNodeVExpCosted (Or3Config.forWire w) nodes edges stepIdx u).val := by
  unfold recomputeNodeVExpCosted
  exact or3FoldNatCosted_const_inv Nonneg32 w.iface.maxActions.word.toNat Binary32.zero _
    or2Zero32_nonneg (fun a best _ hB => by
      rw [CostedWith.op_val]
      split
      · exact evalEdgeExp_nonneg (Or3Config.forWire w) nodes edges stepIdx u a
      · exact hB)

theorem runFifoBackups_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hE : Or3EdgesWellFormed w edges)
    (hF : Or3FifoWellFormed w fifo) :
    let r := (runFifoBackupsCosted (Or3Config.forWire w) nodes edges fifo).val
    Or3NodesWellFormed w stepIdx r.nodes ∧
    Or3EdgesWellFormed w r.edges ∧
    Or3FifoWellFormed w r.fifo ∧
    r.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold runFifoBackupsCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : Or3BackupAcc =>
      Or3NodesWellFormed w stepIdx acc.nodes ∧
      Or3EdgesWellFormed w acc.edges ∧
      Or3FifoWellFormed w acc.fifo ∧
      acc.fifo.stepIdx = fifo.stepIdx)
    kPlan ⟨nodes, edges, fifo⟩ _ ⟨hN, hE, hF, rfl⟩
    (fun _ acc _ ⟨hAN, hAE, hAF, hAS⟩ => by
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ⟨hAN, hAE, hAF, hAS⟩
      · rename_i hCntNe
        have hCntPos : 0 < acc.fifo.fifoCount.toNat := by
          by_cases h0 : 0 < acc.fifo.fifoCount.toNat
          · exact h0
          · exfalso
            apply hCntNe
            apply beq_iff_eq.mpr
            apply UInt32.toNat_inj.mp
            change acc.fifo.fifoCount.toNat = 0
            omega
        have hHeadMod : (acc.fifo.fifoHead.toNat % qCap + 1) % qCap < qCap :=
          Nat.mod_lt _ (by unfold qCap; decide)
        have hHeadU32 : ((acc.fifo.fifoHead.toNat % qCap + 1) % qCap).toUInt32.toNat < qCap := by
          rw [Nat.toUInt32, UInt32.toNat_ofNat']
          change ((acc.fifo.fifoHead.toNat % qCap + 1) % qCap) % 4294967296 < qCap
          rw [Nat.mod_eq_of_lt (Nat.lt_trans hHeadMod (by unfold qCap; decide))]
          exact hHeadMod
        have hCntDec : (acc.fifo.fifoCount - 1).toNat ≤ qCap := by
          have hGe1 : (1 : UInt32) ≤ acc.fifo.fifoCount := UInt32.le_iff_toNat_le.mpr hCntPos
          rw [UInt32.toNat_sub_of_le _ _ hGe1, UInt32.toNat_one]
          have := hAF.fifoCountLe; omega
        let headIdx := acc.fifo.fifoHead.toNat % qCap
        let v := getU16 acc.fifo.fifoQ headIdx
        let ff1 : Or3FifoAndPrev :=
          { acc.fifo with
            fifoHead := ((headIdx + 1) % qCap).toUInt32
            fifoCount := acc.fifo.fifoCount - 1 }
        let nd1 : Or3GraphNodes :=
          { acc.nodes with nodeInQ := setU8 acc.nodes.nodeInQ v.toNat 0 }
        have hAF1 : Or3FifoWellFormed w ff1 :=
          { hAF with fifoHeadLt := hHeadU32, fifoCountLe := hCntDec }
        have hAN1 : Or3NodesWellFormed w stepIdx nd1 :=
          { hAN with
            nodeInQSize := (setU8_size _ _ _).trans hAN.nodeInQSize
            nodeInQValid := or3ArrayAll_setU8 hAN.nodeInQValid _ (by decide) }
        rw [CostedWith.ite_val]
        split
        · rw [CostedWith.op_val]; exact ⟨hAN1, hAE, hAF1, hAS⟩
        · let nd2 : Or3GraphNodes := { nd1 with diagPlanBackups := satIncU64 nd1.diagPlanBackups }
          have hAN2 : Or3NodesWellFormed w stepIdx nd2 := { hAN1 with }
          refine or3FoldNatCosted_const_inv
            (fun iAcc : Or3BackupAcc =>
              Or3NodesWellFormed w stepIdx iAcc.nodes ∧
              Or3EdgesWellFormed w iAcc.edges ∧
              Or3FifoWellFormed w iAcc.fifo ∧
              iAcc.fifo.stepIdx = fifo.stepIdx)
            inDeg ⟨nd2, acc.edges, ff1⟩ _ ⟨hAN2, hAE, hAF1, hAS⟩ ?_
          intro i iAcc _ ⟨hIN, hIE, hIF, hIS⟩
          unfold backupOneInEdgeCosted
          rw [CostedWith.ite_val]
          split
          · rw [CostedWith.op_val]; exact ⟨hIN, hIE, hIF, hIS⟩
          · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.ite_val]
            let ie := getInEdge iAcc.nodes.inEdges (v.toNat * inDeg + i)
            have hIE' := backupEdge_preserves_wf w iAcc.nodes iAcc.edges ie.src ie.act.toNat hIE
            have hNewExp := recomputeNodeVExp_nonneg w iAcc.nodes
              (backupEdgeCosted (Or3Config.forWire w) iAcc.nodes iAcc.edges ie.src ie.act.toNat).val.edges
              iAcc.fifo.stepIdx ie.src
            let uNewE := (recomputeNodeVExpCosted (Or3Config.forWire w) iAcc.nodes
              (backupEdgeCosted (Or3Config.forWire w) iAcc.nodes iAcc.edges ie.src ie.act.toNat).val.edges
              iAcc.fifo.stepIdx ie.src).val
            have hIN1 : Or3NodesWellFormed w stepIdx
                { iAcc.nodes with nodeVExp := setB32 iAcc.nodes.nodeVExp ie.src.toNat uNewE } :=
              { hIN with
                nodeVExpSize := (setB32_size _ _ _).trans hIN.nodeVExpSize
                nodeVExpNonneg := or2ArrayAll_setB32 hIN.nodeVExpNonneg _ hNewExp }
            split
            · rw [or3CostedBind_val, CostedWith.op_val]
              have hP := pushFifo_preserves_wf w stepIdx _ iAcc.fifo ie.src hIN1 hIF
              exact ⟨hP.1, hIE', hP.2.1, hP.2.2.trans hIS⟩
            · rw [CostedWith.op_val]; exact ⟨hIN1, hIE', hIF, hIS⟩)

theorem updatePlanner_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (curNode : UInt16) (rewNorm : Binary32)
    (hStepGt : or3MinEvalSeen < stepIdx.toNat)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hE : Or3EdgesWellFormed w edges)
    (hF : Or3FifoWellFormed w fifo) :
    let r := (updatePlannerCosted (Or3Config.forWire w) nodes edges fifo curNode rewNorm).val
    Or3NodesWellFormed w stepIdx r.nodes ∧
    Or3EdgesWellFormed w r.edges ∧
    Or3FifoWellFormed w r.fifo ∧
    r.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold updatePlannerCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨hN, hE, hF, rfl⟩
  · rename_i hValid
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, not_or,
      Nat.not_le] at hValid
    obtain ⟨⟨⟨⟨⟨_, hPrevLt⟩, hPaLt⟩, hCurLt⟩, _⟩, _⟩ := hValid
    rw [or3CostedBind_val, or3CostedBind_val]
    have hNodes1 : Or3NodesWellFormed w stepIdx
        (checkCompositeCtrlCosted (Or3Config.forWire w) nodes edges fifo.prevNode curNode
          fifo.prevActPlan.toNat).val := by
      unfold checkCompositeCtrlCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact hN
      · rw [or3CostedBind_val]
        split
        · rw [CostedWith.op_val]
          exact { hN with compositeIdle := fun hLe => absurd hLe (Nat.not_le.mpr hStepGt) }
        · rw [CostedWith.op_val]; exact hN
    let nodes1 := (checkCompositeCtrlCosted (Or3Config.forWire w) nodes edges fifo.prevNode
      curNode fifo.prevActPlan.toNat).val
    have hRew :
        let rwOut := (updatePlannerRewardCosted (Or3Config.forWire w) nodes1 edges
          fifo.prevScalBuf fifo.prevNode
          (fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat)
          fifo.stepIdx rewNorm).val
        Or3NodesWellFormed w stepIdx rwOut.1 ∧ Or3EdgesWellFormed w rwOut.2 := by
      unfold updatePlannerRewardCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ⟨hNodes1, hE⟩
      · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
        have hN2 : ∀ (v : Binary32), Nonneg32 v →
            Or3NodesWellFormed w stepIdx
              (if 2 ≤ (satIncVisit (getU8 edges.edgeVisits
                  (fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat))).toNat
               then { nodes1 with nodeRVar := setB32 nodes1.nodeRVar fifo.prevNode.toNat v }
               else nodes1) := by
          intro v hv
          split
          · exact { hNodes1 with
              nodeRVarSize := (setB32_size _ _ _).trans hNodes1.nodeRVarSize
              nodeRVarNonneg := or2ArrayAll_setB32 hNodes1.nodeRVarNonneg _ hv }
          · exact hNodes1
        have hRs :
            ∀ (stepRs : Binary64),
            let rs' := (CostedWith.ite (decide (0 < (Or3Config.forWire w).scalCount))
              (fun _ => updateEdgeRsCosted (Or3Config.forWire w).scalCount
                ((fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat) *
                  (Or3Config.forWire w).scalCount) edges.edgeRs fifo.prevScalBuf stepRs)
              (fun _ => CostedWith.op .edgeUpdate edges.edgeRs)).val
            rs'.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
            Or2ArrayAll Binary32.Finite rs' := by
          intro stepRs
          rw [CostedWith.ite_val]
          split
          · unfold updateEdgeRsCosted
            exact or3FoldNatCosted_const_inv
              (fun arr : Array Binary32 =>
                arr.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
                Or2ArrayAll Binary32.Finite arr)
              (Or3Config.forWire w).scalCount edges.edgeRs _ ⟨hE.edgeRsSize, hE.edgeRsFinite⟩
              (fun _ arr _ ⟨hS, hFi⟩ => by
                rw [CostedWith.op_val]
                split
                · exact ⟨hS, hFi⟩
                · exact ⟨(setB32_size _ _ _).trans hS,
                    or2ArrayAll_setB32 hFi _ (or3ProjectTd_finite _)⟩)
          · rw [CostedWith.op_val]; exact ⟨hE.edgeRsSize, hE.edgeRsFinite⟩
        exact ⟨hN2 _ (or2AdmitNonneg32_nonneg _),
          { hE with
            edgeVisitsSize := (setU8_size _ _ _).trans hE.edgeVisitsSize
            edgeVisitsValid := or3ArrayAll_setU8 hE.edgeVisitsValid _ (satIncVisit_le _)
            edgeLastStepSize := (setU64_size _ _ _).trans hE.edgeLastStepSize
            edgeR0Size := (setB32_size _ _ _).trans hE.edgeR0Size
            edgeR0Finite := or2ArrayAll_setB32 hE.edgeR0Finite _ (or3ProjectTd_finite _)
            edgeRVarSize := (setB32_size _ _ _).trans hE.edgeRVarSize
            edgeRVarNonneg := or2ArrayAll_setB32 hE.edgeRVarNonneg _ (or2AdmitNonneg32_nonneg _)
            edgeRsSize := (hRs _).1
            edgeRsFinite := (hRs _).2 }⟩
    let rwOut := (updatePlannerRewardCosted (Or3Config.forWire w) nodes1 edges
      fifo.prevScalBuf fifo.prevNode
      (fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat)
      fifo.stepIdx rewNorm).val
    let ei := fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat
    let detRate64 := or2Widen or3EtaLin
    let omDet64 := or2Sub64 PortableTrig.one64 detRate64
    let wasDetEdge :=
      getU8 rwOut.2.edgeHasNext ei == 2 && !(getB32 rwOut.2.edgeDetProb ei).less or3DetThresh
    let edgeMatched :=
      getU8 rwOut.2.edgeHasNext ei != 0 &&
      getU16 rwOut.2.edgeNext ei == curNode &&
      getU32 rwOut.2.edgeNextGen ei == getU32 rwOut.1.nodeGen curNode.toNat
    let trigPair : Or3GraphNodes × Bool :=
      if wasDetEdge then
        let gUpd :=
          if edgeMatched then or2Add64 (or2Mul64 omDet64 (or2Widen rwOut.1.graphDetHit)) detRate64
          else or2Mul64 omDet64 (or2Widen rwOut.1.graphDetHit)
        let gHit' := or2AdmitNonneg32 (or2Narrow gUpd)
        let gSeen' := satIncU64 rwOut.1.graphDetSeen
        let trig := rwOut.1.diagNodeEvictions == 0 &&
          decide (tStale ≤ gSeen'.toNat) && gHit'.less or3DetThresh
        ({ rwOut.1 with graphDetHit := gHit', graphDetSeen := gSeen' }, trig)
      else (rwOut.1, false)
    let nodes3 : Or3GraphNodes := trigPair.1
    have hNodes3 : Or3NodesWellFormed w stepIdx nodes3 := by
      dsimp only [nodes3, trigPair]
      split
      · exact { hRew.1 with graphDetHitNonneg := or2AdmitNonneg32_nonneg _ }
      · exact hRew.1
    rw [CostedWith.ite_val]
    by_cases hTrig : trigPair.2 = true
    · rw [ite_eq_left hTrig, or3CostedBind_val, CostedWith.op_val]
      have hRst := resetGraph_restores_invariants w stepIdx nodes3 rwOut.2 fifo hNodes3 hRew.2 hF
      exact ⟨hRst.1, hRst.2.1, hRst.2.2.1, hRst.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [ite_eq_right hTrig, or3CostedBind_val]
      have hOldNxt : (getU16 rwOut.2.edgeNext ei).toNat <
          nStatesFor w.iface.maxActions.word.toNat :=
        getU16_prop hRew.2.edgeNextValid (nStatesFor_pos _) _
      have hOldHas : (getU8 rwOut.2.edgeHasNext ei).toNat ≤ 2 :=
        getU8_prop hRew.2.edgeHasNextValid (by decide) _
      have hTr := edgeHasNext_domain_and_transition (nStatesFor w.iface.maxActions.word.toNat)
        curNode (getU16 rwOut.2.edgeNext ei)
        (getU32 rwOut.1.nodeGen curNode.toNat) (getU32 rwOut.2.edgeNextGen ei)
        (getU8 rwOut.2.edgeHasNext ei) (getB32 rwOut.2.edgeDetProb ei)
        hCurLt hOldNxt hOldHas
      let trOut := stepEdgeTransition curNode (getU32 rwOut.1.nodeGen curNode.toNat)
        (getU16 rwOut.2.edgeNext ei) (getU32 rwOut.2.edgeNextGen ei)
        (getU8 rwOut.2.edgeHasNext ei) (getB32 rwOut.2.edgeDetProb ei)
      have hE3 : Or3EdgesWellFormed w
          { rwOut.2 with
            edgeNext := setU16 rwOut.2.edgeNext ei trOut.edgeNext
            edgeNextGen := setU32 rwOut.2.edgeNextGen ei trOut.edgeNextGen
            edgeHasNext := setU8 rwOut.2.edgeHasNext ei trOut.edgeHasNext
            edgeDetProb := setB32 rwOut.2.edgeDetProb ei trOut.edgeDetProb } :=
        { hRew.2 with
          edgeNextSize := (setU16_size _ _ _).trans hRew.2.edgeNextSize
          edgeNextValid := or2ArrayAll_setU16 hRew.2.edgeNextValid _ hTr.1
          edgeNextGenSize := (setU32_size _ _ _).trans hRew.2.edgeNextGenSize
          edgeHasNextSize := (setU8_size _ _ _).trans hRew.2.edgeHasNextSize
          edgeHasNextValid := or3ArrayAll_setU8 hRew.2.edgeHasNextValid _ hTr.2.1
          edgeDetProbSize := (setB32_size _ _ _).trans hRew.2.edgeDetProbSize
          edgeDetProbNonneg := or2ArrayAll_setB32 hRew.2.edgeDetProbNonneg _ hTr.2.2.1 }
      let e3 : Or3GraphEdges :=
        { rwOut.2 with
          edgeNext := setU16 rwOut.2.edgeNext ei trOut.edgeNext
          edgeNextGen := setU32 rwOut.2.edgeNextGen ei trOut.edgeNextGen
          edgeHasNext := setU8 rwOut.2.edgeHasNext ei trOut.edgeHasNext
          edgeDetProb := setB32 rwOut.2.edgeDetProb ei trOut.edgeDetProb }
      have hNodes4 : Or3NodesWellFormed w stepIdx
          (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
            (fun _ => recordInEdgeCosted (Or3Config.forWire w) nodes3 curNode
              fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16)
            (fun _ => CostedWith.op .edgeUpdate nodes3)).val := by
        rw [CostedWith.ite_val]
        split
        · have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
          have hPaLt' : fifo.prevActPlan.toNat < w.iface.maxActions.word.toNat := hPaLt
          have hPaU16 : fifo.prevActPlan.toNat.toUInt16.toNat < w.iface.maxActions.word.toNat := by
            rw [Nat.toUInt16, UInt16.toNat_ofNat']
            change fifo.prevActPlan.toNat % 65536 < w.iface.maxActions.word.toNat
            rw [Nat.mod_eq_of_lt (by omega)]
            exact hPaLt'
          exact recordInEdge_preserves_wf w stepIdx nodes3 curNode fifo.prevNode fifo.prevNodeGen _
            hNodes3 hPrevLt hPaU16
        · rw [CostedWith.op_val]; exact hNodes3
      let nodes4 :=
        (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
          (fun _ => recordInEdgeCosted (Or3Config.forWire w) nodes3 curNode
            fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16)
          (fun _ => CostedWith.op .edgeUpdate nodes3)).val
      unfold finishPlannerBackupsCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ⟨hNodes4, hE3, hF, rfl⟩
      · simp only [or3CostedBind_val, CostedWith.op_val]
        have hBE := backupEdge_preserves_wf w nodes4 e3 fifo.prevNode fifo.prevActPlan.toNat hE3
        let bOut := (backupEdgeCosted (Or3Config.forWire w) nodes4 e3 fifo.prevNode
          fifo.prevActPlan.toNat).val
        have hNewE := recomputeNodeVExp_nonneg w nodes4 bOut.edges fifo.stepIdx fifo.prevNode
        let newExp := (recomputeNodeVExpCosted (Or3Config.forWire w) nodes4 bOut.edges
          fifo.stepIdx fifo.prevNode).val
        let nodes5 : Or3GraphNodes :=
          { nodes4 with nodeVExp := setB32 nodes4.nodeVExp fifo.prevNode.toNat newExp }
        have hNodes5 : Or3NodesWellFormed w stepIdx nodes5 :=
          { hNodes4 with
            nodeVExpSize := (setB32_size _ _ _).trans hNodes4.nodeVExpSize
            nodeVExpNonneg := or2ArrayAll_setB32 hNodes4.nodeVExpNonneg _ hNewE }
        let dExp := abs32 (or2Admit32 (or2Sub32 newExp (getB32 nodes4.nodeVExp fifo.prevNode.toNat)))
        have hPush :
            let p := (CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less dExp)
              (fun _ => pushFifoCosted (Or3Config.forWire w) nodes5 fifo fifo.prevNode)
              (fun _ => CostedWith.op .backup ⟨nodes5, fifo⟩)).val
            Or3NodesWellFormed w stepIdx p.nodes ∧ Or3FifoWellFormed w p.fifo ∧
            p.fifo.stepIdx = fifo.stepIdx := by
          rw [CostedWith.ite_val]
          split
          · exact pushFifo_preserves_wf w stepIdx nodes5 fifo fifo.prevNode hNodes5 hF
          · rw [CostedWith.op_val]; exact ⟨hNodes5, hF, rfl⟩
        let pushed := (CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less dExp)
          (fun _ => pushFifoCosted (Or3Config.forWire w) nodes5 fifo fifo.prevNode)
          (fun _ => CostedWith.op .backup ⟨nodes5, fifo⟩)).val
        have hRun := runFifoBackups_preserves_wf w stepIdx pushed.nodes bOut.edges pushed.fifo
          hPush.1 hBE hPush.2.1
        exact ⟨hRun.1, hRun.2.1, hRun.2.2.1, hRun.2.2.2.trans hPush.2.2⟩

theorem or3PrePlan_preserves_wf (w : Acorn.Wire.WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (hWf : Or3WellFormed w st) :
    let pre := (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val
    let stepNext := satIncU64 st.fifo.stepIdx
    Or3DiscoverWellFormed w stepNext pre.state.disc ∧
    Or3NodesWellFormed w stepNext pre.state.nodes ∧
    Or3EdgesWellFormed w pre.state.edges ∧
    Or3FifoWellFormed w pre.state.fifo ∧
    pre.state.fifo.stepIdx = st.fifo.stepIdx ∧
    (pre.planActive = true → pre.curNode.toNat < nStatesFor w.iface.maxActions.word.toNat) ∧
    (st.fifo.stepIdx.toNat < or3MinEvalSeen →
      pre.state.disc.ctrlChans.size = 0 ∧
      pre.state.disc.activeSetHash = 0 ∧
      pre.planActive = false ∧
      pre.qVals = qMf ∧
      pre.state.nodes = st.nodes ∧
      pre.state.edges = st.edges ∧
      pre.state.fifo = st.fifo ∧
      pre.state.nodes.compositeControllable = false ∧
      pre.state.fifo.hasPrevNode = false) := by
  dsimp only
  let stepNext := satIncU64 st.fifo.stepIdx
  have hStepLe : st.fifo.stepIdx.toNat ≤ stepNext.toNat := satIncU64_le st.fifo.stepIdx
  unfold or3PrePlanCosted
  rw [or3CostedBind_val]
  have hSt1 :
      let st1 := (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
        (fun _ =>
          CostedWith.bind
            (updateStateChannelsCosted (Or3Config.forWire w) chan.chans chan.nChans prevToks
              cur.curToks st.fifo.stepIdx pa st.disc)
            fun (disc1, hashChanged) =>
              CostedWith.ite hashChanged
                (fun _ =>
                  CostedWith.bind
                    (resetGraphCosted (Or3Config.forWire w) st.nodes st.edges st.fifo)
                    fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
        (fun _ => CostedWith.op .scalarOp st)).val
      Or3DiscoverWellFormed w stepNext st1.disc ∧
      Or3NodesWellFormed w stepNext st1.nodes ∧
      Or3EdgesWellFormed w st1.edges ∧
      Or3FifoWellFormed w st1.fifo ∧
      st1.fifo.stepIdx = st.fifo.stepIdx ∧
      (stepNext.toNat ≤ or3MinEvalSeen →
        st1.nodes = st.nodes ∧ st1.edges = st.edges ∧ st1.fifo = st.fifo) := by
    rw [CostedWith.ite_val]
    split
    · rename_i hDoPrev
      simp only [Bool.and_eq_true, bne_iff_ne] at hDoPrev
      rw [or3CostedBind_val, CostedWith.ite_val]
      have hD1 := updateStateChannels_preserves_wf_and_idle w chan.chans chan.nChans prevToks
        cur.curToks st.fifo.stepIdx pa st.disc hDoPrev.2 hWf.discWf
      split
      · rename_i hHashCh
        rw [or3CostedBind_val, CostedWith.op_val]
        have hR := resetGraph_restores_invariants w stepNext st.nodes st.edges st.fifo
          (nodes_wf_mono hStepLe hWf.nodesWf) hWf.edgesWf hWf.fifoWf
        refine ⟨hD1.1, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
        intro hLe
        have hF := hD1.2 hLe
        rw [hF] at hHashCh
        cases hHashCh
      · rw [CostedWith.op_val]
        exact ⟨hD1.1, nodes_wf_mono hStepLe hWf.nodesWf, hWf.edgesWf, hWf.fifoWf, rfl,
          fun _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [CostedWith.op_val]
      exact ⟨discover_wf_mono hStepLe hWf.discWf, nodes_wf_mono hStepLe hWf.nodesWf,
        hWf.edgesWf, hWf.fifoWf, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have hStepNextLt : st.fifo.stepIdx.toNat < or3MinEvalSeen → stepNext.toNat ≤ or3MinEvalSeen := by
    intro hLt
    have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
    have hM16 : or3MinEvalSeen = 16 := rfl
    have hNe : (st.fifo.stepIdx == or2U64Max) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; rw [heq, hMax] at hLt; omega
    have hInc : stepNext.toNat = st.fifo.stepIdx.toNat + 1 := by
      change (satIncU64 st.fifo.stepIdx).toNat = st.fifo.stepIdx.toNat + 1
      unfold satIncU64
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
      omega
    omega
  rw [CostedWith.ite_val]
  split
  · rename_i hEmpty
    rw [CostedWith.op_val]
    refine ⟨hSt1.1, hSt1.2.1, hSt1.2.2.1, hSt1.2.2.2.1, hSt1.2.2.2.2.1,
      (fun h => by cases h), (fun hLt => ?_)⟩
    have hNLe := hStepNextLt hLt
    have hUnch := hSt1.2.2.2.2.2 hNLe
    exact ⟨hSt1.1.ctrlChansIdle hNLe, hSt1.1.activeHashIdle hNLe, rfl, rfl,
      hUnch.1, hUnch.2.1, hUnch.2.2,
      hSt1.2.1.compositeIdle hNLe,
      hSt1.2.2.2.1.hasPrevIdle (by rw [hSt1.2.2.2.2.1]; omega)⟩
  · rename_i hNotEmpty
    have hStepNextGt : or3MinEvalSeen < stepNext.toNat := by
      by_cases hGt : or3MinEvalSeen < stepNext.toNat
      · exact hGt
      · exfalso
        have h0 := hSt1.1.ctrlChansIdle (Nat.le_of_not_lt hGt)
        exact hNotEmpty (Array.isEmpty_iff_size_eq_zero.mpr h0)
    simp only [or3CostedBind_val, CostedWith.op_val]
    let st1 := (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
      (fun _ =>
        CostedWith.bind
          (updateStateChannelsCosted (Or3Config.forWire w) chan.chans chan.nChans prevToks
            cur.curToks st.fifo.stepIdx pa st.disc)
          fun (disc1, hashChanged) =>
            CostedWith.ite hashChanged
              (fun _ =>
                CostedWith.bind
                  (resetGraphCosted (Or3Config.forWire w) st.nodes st.edges st.fifo)
                  fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
              (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
      (fun _ => CostedWith.op .scalarOp st)).val
    let zKey := (computeStateKeyCosted chan.chans st1.disc.ctrl cur.curPresent cur.curSlotVal
      st1.disc.ctrlChans st1.disc.activeSetHash).val
    have hNa := findOrAllocNode_preserves_wf w stepNext st1.fifo.stepIdx st1.nodes st1.edges zKey
      hSt1.2.1 hSt1.2.2.1
    let na := (findOrAllocNodeCosted (Or3Config.forWire w) st1.nodes st1.edges st1.fifo.stepIdx zKey).val
    let d1' :=
      if !st1.disc.everOverflowed && na.nodes.diagNodeEvictions != 0 then
        { st1.disc with everOverflowed := true }
      else st1.disc
    have hD1' : Or3DiscoverWellFormed w stepNext d1' := by
      dsimp only [d1']
      split
      · exact discover_wf_setOverflow true hSt1.1
      · exact hSt1.1
    have hSt2 :
        let p2 := (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
          (fun _ =>
            CostedWith.bind
              (updatePlannerCosted (Or3Config.forWire w) na.nodes na.edges st1.fifo na.node rewNorm)
              fun pl =>
                CostedWith.ite pl.wasReset
                  (fun _ =>
                    CostedWith.bind
                      (findOrAllocNodeCosted (Or3Config.forWire w) pl.nodes pl.edges pl.fifo.stepIdx zKey)
                      fun na2 =>
                        let d2 :=
                          if !d1'.everOverflowed && na2.nodes.diagNodeEvictions != 0 then
                            { d1' with everOverflowed := true }
                          else d1'
                        CostedWith.op .scalarOp (Or3State.mk d2 na2.nodes na2.edges pl.fifo, na2.node))
                  (fun _ => CostedWith.op .scalarOp (Or3State.mk d1' pl.nodes pl.edges pl.fifo, na.node)))
          (fun _ => CostedWith.op .scalarOp (Or3State.mk d1' na.nodes na.edges st1.fifo, na.node))).val
        Or3DiscoverWellFormed w stepNext p2.1.disc ∧
        Or3NodesWellFormed w stepNext p2.1.nodes ∧
        Or3EdgesWellFormed w p2.1.edges ∧
        Or3FifoWellFormed w p2.1.fifo ∧
        p2.1.fifo.stepIdx = st.fifo.stepIdx ∧
        p2.2.toNat < nStatesFor w.iface.maxActions.word.toNat := by
      rw [CostedWith.ite_val]
      split
      · rw [or3CostedBind_val, CostedWith.ite_val]
        have hPl := updatePlanner_preserves_wf w stepNext na.nodes na.edges st1.fifo na.node rewNorm
          hStepNextGt hNa.1 hNa.2.1 hSt1.2.2.2.1
        split
        · rw [or3CostedBind_val, CostedWith.op_val]
          let pl := (updatePlannerCosted (Or3Config.forWire w) na.nodes na.edges st1.fifo na.node rewNorm).val
          have hNa2 := findOrAllocNode_preserves_wf w stepNext pl.fifo.stepIdx pl.nodes pl.edges zKey hPl.1 hPl.2.1
          have hD2 : Or3DiscoverWellFormed w stepNext
              (if !d1'.everOverflowed &&
                (findOrAllocNodeCosted (Or3Config.forWire w) pl.nodes pl.edges pl.fifo.stepIdx zKey).val.nodes.diagNodeEvictions != 0
               then { d1' with everOverflowed := true } else d1') := by
            split
            · exact discover_wf_setOverflow true hD1'
            · exact hD1'
          exact ⟨hD2, hNa2.1, hNa2.2.1, hPl.2.2.1, hPl.2.2.2.trans hSt1.2.2.2.2.1, hNa2.2.2⟩
        · rw [CostedWith.op_val]
          exact ⟨hD1', hPl.1, hPl.2.1, hPl.2.2.1, hPl.2.2.2.trans hSt1.2.2.2.2.1, hNa.2.2⟩
      · rw [CostedWith.op_val]
        exact ⟨hD1', hNa.1, hNa.2.1, hSt1.2.2.2.1, hSt1.2.2.2.2.1, hNa.2.2⟩
    exact ⟨hSt2.1, hSt2.2.1, hSt2.2.2.1, hSt2.2.2.2.1, hSt2.2.2.2.2.1,
      fun _ => hSt2.2.2.2.2.2,
      fun hLt => absurd (hStepNextLt hLt) (Nat.not_le.mpr hStepNextGt)⟩

theorem or3PostStep_preserves_wf (w : Acorn.Wire.WireInterface)
    (st : Or3State) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat)
    (hD : Or3DiscoverWellFormed w (satIncU64 st.fifo.stepIdx) st.disc)
    (hN : Or3NodesWellFormed w (satIncU64 st.fifo.stepIdx) st.nodes)
    (hE : Or3EdgesWellFormed w st.edges)
    (hF : Or3FifoWellFormed w st.fifo)
    (hScalSz : curScal.size = scalCountFor w)
    (hScalFin : Or2ArrayAll Binary32.Finite curScal)
    (hIdle : (satIncU64 st.fifo.stepIdx).toNat ≤ or3MinEvalSeen → planActive = false) :
    let st' := (or3PostStepCosted (Or3Config.forWire w) st qVals mask curScal planActive curNode action).val
    Or3WellFormed w st' ∧ st'.fifo.stepIdx = satIncU64 st.fifo.stepIdx := by
  dsimp only
  unfold or3PostStepCosted
  rw [or3CostedBind_val, CostedWith.op_val]
  have hPi := recordPolicyPi_preserves_wf qVals mask
  have hDisc' : Or3DiscoverWellFormed w (satIncU64 st.fifo.stepIdx)
      { st.disc with prevPolicyPi := (recordPolicyPiCosted qVals mask).val } :=
    { hD with prevPolicyPiSize := hPi.1, prevPolicyPiNonneg := hPi.2 }
  by_cases hCan : (planActive && decide (curNode.toNat < (Or3Config.forWire w).nStates) &&
      decide (action < (Or3Config.forWire w).actCount)) = true
  · rw [ite_eq_left hCan]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
    have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
    have hActU32 : action.toUInt32.toNat < w.iface.maxActions.word.toNat := by
      have hALt : action < w.iface.maxActions.word.toNat := hCan.2
      rw [Nat.toUInt32, UInt32.toNat_ofNat']
      change action % 4294967296 < w.iface.maxActions.word.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hALt
    refine ⟨⟨hDisc', hN, hE, ?_⟩, rfl⟩
    exact
      { hF with
        prevNodeLt := hCan.1.2
        prevActLt := hActU32
        hasPrevIdle := fun hLe => by
          have hP := hIdle hLe
          rw [hP] at hCan
          cases hCan.1.1
        prevScalSize := hScalSz
        prevScalFinite := hScalFin }
  · rw [ite_eq_right hCan]
    refine ⟨⟨hDisc', hN, hE, ?_⟩, rfl⟩
    exact
      { hF with
        prevNodeLt := nStatesFor_pos _
        prevActLt := w.iface.maxActions.positive
        hasPrevIdle := fun _ => rfl
        prevScalSize := hScalSz
        prevScalFinite := hScalFin }

theorem or3PostStep_nodes_edges_eq {maxActions : Word.Count} (cfg : Or3Config)
    (st : Or3State) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions)
    (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat) :
    let post := (or3PostStepCosted cfg st qVals mask curScal planActive curNode action).val
    post.nodes = st.nodes ∧ post.edges = st.edges := by
  dsimp only
  unfold or3PostStepCosted
  rw [or3CostedBind_val, CostedWith.op_val]
  exact ⟨rfl, rfl⟩


theorem csluOr2Or3Step_preserves_or2_or3_wf (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hOr2 : Acorn.Or2.Or2WellFormed w state.or2)
    (hOr3 : Acorn.Or3.Or3WellFormed w state.or3) :
    Acorn.Or2.Or2WellFormed w (csluOr2Or3Step w state percept).2.or2 ∧
    Acorn.Or3.Or3WellFormed w (csluOr2Or3Step w state percept).2.or3 ∧
    (csluOr2Or3Step w state percept).2.or2.base.stepIdx = satIncU64 state.or2.base.stepIdx ∧
    (csluOr2Or3Step w state percept).2.or3.fifo.stepIdx = satIncU64 state.or3.fifo.stepIdx := by
  have hOr2Pre := or2PreLearn_preserves_wf w state.or2 percept.obs hOr2
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let or2Pre := (or2PreLearnCosted (Or2Config.forWire w) state.or2 percept.obs).val
  let rew := csluOr2Or3ComputeRewCtx w state.cslu
    (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)
  let fwd := (csluForwardStageCosted w state.cslu percept.obs).val
  let qMf := (addAllocQCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2.curFeats fwd.qBase).val
  have hOr3Pre := or3PrePlan_preserves_wf w state.or3 or2Pre.1.chan or2Pre.1.prev.prevToks
    or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf hOr3
  let pre := (or3PrePlanCosted (Or3Config.forWire w) state.or3 or2Pre.1.chan
    or2Pre.1.prev.prevToks or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf).val
  let sel := (csluOr2Or3SelectStageCosted w state.cslu pre.qVals qMf percept.available).val
  have hCachePre : Or2StepCacheWellFormed w or2Pre.1.base.stepIdx or2Pre.2 := by
    rw [hOr2Pre.2.2.1]; exact hOr2Pre.2.1
  have hOr2Post :
      let lrn := (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val
      Or2WellFormed w lrn.2 ∧ lrn.2.base.stepIdx = satIncU64 state.or2.base.stepIdx := by
    unfold csluOr2Or3LearnStageCosted
    cases hPrev : state.cslu.prev with
    | none =>
      simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      have hPost := or2PostLearn_preserves_wf w or2Pre.1 or2Pre.2 false 0 .zero .zero
        hOr2Pre.1 hCachePre
      have hStepEq : (or2PostLearnCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2 false 0 .zero .zero).val.base.stepIdx =
          satIncU64 state.or2.base.stepIdx := by
        unfold or2PostLearnCosted
        simp only [CostedWith.ite_val, Bool.not_false, ↓reduceIte, CostedWith.op_val]
        exact congrArg (fun b => satIncU64 b.stepIdx) hOr2Pre.2.2.1
      exact ⟨hPost, hStepEq⟩
    | some pr =>
      simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      let td := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (rew.rewNorm.add ((state.cslu.cfg.baseCfg.gamma.mul sel.qMfAct).sub pr.base.qVal))).project
          Acorn.Cslu.defaultTdClip
      have hPost := or2PostLearn_preserves_wf w or2Pre.1 or2Pre.2 true pr.base.action.val
        rew.rewNorm td hOr2Pre.1 hCachePre
      have hStepEq : (or2PostLearnCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2 true
          pr.base.action.val rew.rewNorm td).val.base.stepIdx =
          satIncU64 state.or2.base.stepIdx := by
        unfold or2PostLearnCosted
        simp only [CostedWith.ite_val, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          or2CostedBind_val, CostedWith.op_val]
        have hB := updateBaseline_preserves_wf w or2Pre.1.base or2Pre.1.prev.prevScal
          pr.base.action.val rew.rewNorm hOr2Pre.1.baseWf
        rw [hB.2.1]
        exact congrArg (fun b => satIncU64 b.stepIdx) hOr2Pre.2.2.1
      exact ⟨hPost, hStepEq⟩
  have hIdlePost : (satIncU64 pre.state.fifo.stepIdx).toNat ≤ or3MinEvalSeen → pre.planActive = false := by
    intro hLe
    rw [hOr3Pre.2.2.2.2.1] at hLe
    have hLt : state.or3.fifo.stepIdx.toNat < or3MinEvalSeen := by
      have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
      have hM16 : or3MinEvalSeen = 16 := rfl
      by_cases hM : state.or3.fifo.stepIdx == or2U64Max
      · have hEq : satIncU64 state.or3.fifo.stepIdx = or2U64Max := by
          unfold satIncU64; simp only [hM, ↓reduceIte]; exact beq_iff_eq.mp hM
        rw [hEq, hMax] at hLe; omega
      · have hInc : (satIncU64 state.or3.fifo.stepIdx).toNat = state.or3.fifo.stepIdx.toNat + 1 := by
          unfold satIncU64
          simp only [hM, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
          have hNe : state.or3.fifo.stepIdx.toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hM (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by omega)))
          have := state.or3.fifo.stepIdx.toNat_lt
          omega
        omega
    exact (hOr3Pre.2.2.2.2.2.2 hLt).2.2.1
  have hOr3Post := or3PostStep_preserves_wf w pre.state pre.qVals percept.available or2Pre.2.curScal
    pre.planActive pre.curNode sel.action.val
    (by rw [hOr3Pre.2.2.2.2.1]; exact hOr3Pre.1)
    (by rw [hOr3Pre.2.2.2.2.1]; exact hOr3Pre.2.1)
    hOr3Pre.2.2.1 hOr3Pre.2.2.2.1
    hOr2Pre.2.1.curScalSize hOr2Pre.2.1.curScalFinite hIdlePost
  refine ⟨hOr2Post.1, hOr3Post.1, hOr2Post.2, ?_⟩
  rw [hOr3Post.2, hOr3Pre.2.2.2.2.1]

end Acorn.Or3
