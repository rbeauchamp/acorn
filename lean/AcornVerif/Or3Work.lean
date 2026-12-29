module

public import AcornVerif.Or3WellFormed
public import AcornVerif.Or2Work
public import AcornVerif.CsluWork

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

private theorem or3Bind_within {α β : Type} {first : CostedWith Or3Site α}
    {next : α → CostedWith Or3Site β} {κ : CostsOf Or3Site} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

private theorem or3Bind_within_le {α β : Type} {first : CostedWith Or3Site α}
    {next : α → CostedWith Or3Site β} {κ : CostsOf Or3Site} {a b c : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) (hle : a + b ≤ c) :
    (CostedWith.bind first next).Within κ c :=
  (or3Bind_within h1 h2).mono hle

private theorem or3Charge_within_le {α : Type} {site : Or3Site} {inner : CostedWith Or3Site α}
    {κ : CostsOf Or3Site} {a c : Nat}
    (h : inner.Within κ a) (hle : κ site + a ≤ c) :
    (CostedWith.charge site inner).Within κ c :=
  (CostedWith.charge_within h).mono hle

private theorem or3Ite_within {α : Type} {c : Bool}
    {t e : Unit → CostedWith Or3Site α} {κ : CostsOf Or3Site} {a b : Nat}
    (ht : c = true → (t ()).Within κ a) (he : ¬(c = true) → (e ()).Within κ b) :
    (CostedWith.ite c t e).Within κ (max a b) :=
  CostedWith.ite_within (fun h => (ht h).mono (Nat.le_max_left _ _))
    (fun h => (he h).mono (Nat.le_max_right _ _))

@[expose] def or3FoldWork (κ : CostsOf Or3Site) (n body : Nat) : Nat :=
  n * (κ .visit + body) + κ .visit

private theorem or3FoldWork_mono {κ : CostsOf Or3Site} {n1 n2 b1 b2 : Nat}
    (hn : n1 ≤ n2) (hb : b1 ≤ b2) : or3FoldWork κ n1 b1 ≤ or3FoldWork κ n2 b2 := by
  unfold or3FoldWork
  have h1 : n1 * (κ .visit + b1) ≤ n2 * (κ .visit + b2) :=
    Nat.mul_le_mul hn (Nat.add_le_add_left hb _)
  omega

private theorem or3FoldNatRec_within {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Or3Site α) (κ : CostsOf Or3Site) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (or3FoldNatRecCosted rem i acc f).Within κ (or3FoldWork κ rem bound) := by
  induction rem generalizing i acc with
  | zero =>
    unfold or3FoldNatRecCosted or3FoldWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold or3FoldNatRecCosted or3FoldWork
    have hNext := ih (i + 1) (f acc i).val
    unfold or3FoldWork at hNext
    exact or3Charge_within_le (or3Bind_within (hf acc i) hNext)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem or3FoldNat_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or3Site α) (κ : CostsOf Or3Site) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (or3FoldNatCosted n init f).Within κ (or3FoldWork κ n bound) :=
  or3FoldNatRec_within n 0 init f κ bound hf

private theorem or3FoldNatRec_amortized_within {α : Type} (μ : α → Nat)
    (P : α → Prop) (missB hitB : Nat) (κ : CostsOf Or3Site) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → CostedWith Or3Site α),
      P acc →
      (∀ a k, P a →
        P (f a k).val ∧
        (((f a k).Within κ missB ∧ μ (f a k).val ≤ μ a) ∨
         ((f a k).Within κ hitB ∧ μ (f a k).val + 1 ≤ μ a))) →
      (or3FoldNatRecCosted rem i acc f).Within κ
        (rem * (κ .visit + missB) + μ acc * hitB + κ .visit)
  | 0, _, acc, _, _, _ => by
    unfold or3FoldNatRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using
      (CostedWith.op_within .visit acc κ).mono (Nat.le_add_left _ _)
  | rem + 1, i, acc, f, hP, hStep => by
    unfold or3FoldNatRecCosted
    have ⟨hP1, hCase⟩ := hStep acc i hP
    have hRec := or3FoldNatRec_amortized_within μ P missB hitB κ rem (i + 1) (f acc i).val f hP1 hStep
    rcases hCase with ⟨hW, hM⟩ | ⟨hW, hM⟩
    · refine or3Charge_within_le (or3Bind_within hW hRec) ?_
      have hMul : μ (f acc i).val * hitB ≤ μ acc * hitB := Nat.mul_le_mul_right hitB hM
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · refine or3Charge_within_le (or3Bind_within hW hRec) ?_
      have hMul : (μ (f acc i).val + 1) * hitB ≤ μ acc * hitB := Nat.mul_le_mul_right hitB hM
      rw [Nat.add_mul, Nat.one_mul] at hMul
      rw [Nat.add_mul, Nat.one_mul]
      omega

private def countTrueRec (arr : Array Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countTrueRec arr k + if getBool arr k then 1 else 0

private theorem countTrueRec_le (arr : Array Bool) : ∀ n, countTrueRec arr n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold countTrueRec
    have ih := countTrueRec_le arr k
    split <;> omega

private theorem countTrueRec_setBool_false (arr : Array Bool) (slot : Nat) :
    ∀ n, slot < n → slot < arr.size → getBool arr slot = true →
      countTrueRec (setBool arr slot false) n + 1 ≤ countTrueRec arr n
  | 0, hLt, _, _ => absurd hLt (Nat.not_lt_zero _)
  | k + 1, hLt, hSz, hTrue => by
    unfold countTrueRec
    by_cases hEq : k = slot
    · subst hEq
      have hSelf : getBool (setBool arr k false) k = false :=
        getBool_setBool_self arr k false hSz
      have hRest : countTrueRec (setBool arr k false) k = countTrueRec arr k := by
        have hAux : ∀ m, m ≤ k → countTrueRec (setBool arr k false) m = countTrueRec arr m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            unfold countTrueRec
            rw [ihm (by omega), getBool_setBool_ne arr k m false (by omega)]
        exact hAux k (Nat.le_refl k)
      rw [hSelf, hTrue, hRest]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have hNe : getBool (setBool arr slot false) k = getBool arr k :=
        getBool_setBool_ne arr slot k false hEq
      rw [hNe]
      have ih := countTrueRec_setBool_false arr slot k (by omega) hSz hTrue
      split <;> omega

private theorem or3Replicate_within {α : Type} (n : Nat) (v : α) (κ : CostsOf Or3Site) :
    (or3ReplicateArrayCosted n v).Within κ (Library.replicate.control (κ .visit) n) := by
  unfold or3ReplicateArrayCosted
  apply or3Bind_within_le
  · exact CostedWith.replicate_within n v κ
  · exact CostedWith.pure_within _ κ
  · dsimp only [CostSite.visit]; omega

private theorem or3FindLegalRec_within {n : Nat} (allowed : Vector Bool n) (rem i : Nat)
    (κ : CostsOf Or3Site) :
    (or3FindLegalRecCosted allowed rem i).Within κ (rem * κ .visit + κ .read) := by
  induction rem generalizing i with
  | zero =>
    unfold or3FindLegalRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .read (none : Option (Fin n)) κ
  | succ rem ih =>
    unfold or3FindLegalRecCosted
    have hBody : (if h : i < n then
        if allowed[i] = true then CostedWith.op (σ := Or3Site) .read (some ⟨i, h⟩)
        else or3FindLegalRecCosted allowed rem (i + 1)
      else CostedWith.op .read none).Within κ (rem * κ .visit + κ .read) := by
      split
      · split
        · exact (CostedWith.op_within .read _ κ).mono (Nat.le_add_left _ _)
        · exact ih (i + 1)
      · exact (CostedWith.op_within .read _ κ).mono (Nat.le_add_left _ _)
    exact or3Charge_within_le hBody (by rw [Nat.add_mul, Nat.one_mul]; omega)

@[expose] def recordPolicyPiWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  actCount * κ .visit + κ .read + κ .policyPi +
  3 * or3FoldWork κ actCount (κ .policyPi)

theorem recordPolicyPi_within {maxActions : Word.Count} (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask maxActions) (κ : CostsOf Or3Site) :
    (recordPolicyPiCosted qVals mask).Within κ (recordPolicyPiWork κ maxActions.word.toNat) := by
  unfold recordPolicyPiCosted recordPolicyPiWork
  apply or3Bind_within_le
  · unfold or3FirstLegalCosted
    apply or3Bind_within (or3FindLegalRec_within mask.allowed maxActions.word.toNat 0 κ)
    cases (or3FindLegalRecCosted mask.allowed maxActions.word.toNat 0).val <;>
      exact CostedWith.op_within .policyPi _ κ
  · apply or3Bind_within
    · unfold policyPiQMaxCosted
      exact or3FoldNat_within _ _ _ κ (κ .policyPi) (fun _ _ => CostedWith.op_within .policyPi _ κ)
    · apply or3Bind_within
      · unfold policyPiCountsCosted
        exact or3FoldNat_within _ _ _ κ (κ .policyPi) (fun _ _ => CostedWith.op_within .policyPi _ κ)
      · exact or3FoldNat_within _ _ _ κ (κ .policyPi) (fun _ _ => CostedWith.op_within .policyPi _ κ)
  · omega

@[expose] def updateSlotEvtWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  3 * or3FoldWork κ actCount (κ .discoverUpdate) + 3 * κ .discoverUpdate

theorem updateSlotEvt_within (actCount slot pa : Nat) (cGen : UInt32) (om64 : Binary64)
    (evalEvt : UInt64) (evtL : Binary64) (ev : EvtArrays) (prevPi : Array Binary64)
    (κ : CostsOf Or3Site) :
    (updateSlotEvtCosted actCount slot pa cGen om64 evalEvt evtL ev prevPi).Within κ
      (updateSlotEvtWork κ actCount) := by
  unfold updateSlotEvtCosted updateSlotEvtWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .discoverUpdate _ κ)
    (fun _ => by
      apply or3Bind_within
      · apply or3Ite_within
        · intro _
          unfold resetSlotEvtCosted
          exact or3FoldNat_within _ _ _ κ (κ .discoverUpdate)
            (fun _ _ => CostedWith.op_within .discoverUpdate _ κ)
        · intro _
          exact CostedWith.op_within .discoverUpdate _ κ
      · apply or3Bind_within
        · apply or3Ite_within
          · intro _
            apply or3Bind_within
            · unfold computeTiltSumsCosted
              exact or3FoldNat_within _ _ _ κ (κ .discoverUpdate)
                (fun _ _ => CostedWith.op_within .discoverUpdate _ κ)
            · split
              · dsimp only
                split <;> exact CostedWith.op_within .discoverUpdate _ κ
              · exact CostedWith.op_within .discoverUpdate _ κ
          · intro _
            exact CostedWith.op_within .discoverUpdate _ κ
        · apply or3Bind_within
          · unfold updateSlotEvtCountsCosted
            exact or3FoldNat_within _ _ _ κ (κ .discoverUpdate)
              (fun _ _ => CostedWith.op_within .discoverUpdate _ κ)
          · exact CostedWith.op_within .discoverUpdate _ κ)).mono ?_
  omega

@[expose] def resetAutSlotWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  or3FoldWork κ actCount (κ .discoverUpdate)

theorem resetAutSlot_within (actCount slot : Nat) (cGen : UInt32) (aut : AutArrays)
    (κ : CostsOf Or3Site) :
    (resetAutSlotCosted actCount slot cGen aut).Within κ (resetAutSlotWork κ actCount) := by
  unfold resetAutSlotCosted resetAutSlotWork
  exact or3FoldNat_within _ _ _ κ (κ .discoverUpdate)
    (fun _ _ => CostedWith.op_within .discoverUpdate _ κ)

theorem evalAutChan_within (actCount aBase nEffMax : Nat) (tauSqScaled64 : Binary64)
    (autChg autPTries autQRev autRTries : Array UInt16) (autAdm : Array UInt8)
    (κ : CostsOf Or3Site) :
    (evalAutChanCosted actCount aBase nEffMax tauSqScaled64
      autChg autPTries autQRev autRTries autAdm).Within κ
      (or3FoldWork κ actCount (κ .ctrlRebuild)) := by
  unfold evalAutChanCosted
  exact or3FoldNat_within _ _ _ κ (κ .ctrlRebuild)
    (fun _ _ => CostedWith.op_within .ctrlRebuild _ κ)

theorem clearAutAdmSlot_within (actCount aBase : Nat) (autAdm : Array UInt8)
    (κ : CostsOf Or3Site) :
    (clearAutAdmSlotCosted actCount aBase autAdm).Within κ
      (or3FoldWork κ actCount (κ .ctrlRebuild)) := by
  unfold clearAutAdmSlotCosted
  exact or3FoldNat_within _ _ _ κ (κ .ctrlRebuild)
    (fun _ _ => CostedWith.op_within .ctrlRebuild _ κ)

@[expose] def updateOneStateChanHitWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  or3FoldWork κ actCount (κ .discoverUpdate) + updateSlotEvtWork κ actCount + 3 * κ .discoverUpdate

private theorem updateOneStateChan_within (cfg : Or3Config) (or2Chans : Array Or2ChanInfo)
    (stepIdx : UInt64) (pa : Nat) (lu64 om64 : Binary64) (acc : StateChanLoopAcc)
    (ct : Or2PrevTok) (κ : CostsOf Or3Site)
    (hPSz : acc.scratch.prevPresent.size = cMax) :
    let r := updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 acc ct
    r.val.scratch.prevPresent.size = cMax ∧
    ((r.Within κ (κ .discoverUpdate) ∧
      countTrueRec r.val.scratch.prevPresent cMax ≤ countTrueRec acc.scratch.prevPresent cMax) ∨
     (r.Within κ (updateOneStateChanHitWork κ cfg.actCount) ∧
      countTrueRec r.val.scratch.prevPresent cMax + 1 ≤ countTrueRec acc.scratch.prevPresent cMax)) := by
  dsimp only
  unfold updateOneStateChanCosted
  by_cases hSkip :
      (decide (cMax ≤ ct.slot.toNat) || decide (cfg.actCount ≤ pa) ||
       !getBool acc.scratch.prevPresent ct.slot.toNat ||
       !(getChan or2Chans ct.slot.toNat).valid || (getChan or2Chans ct.slot.toNat).gen == 0) = true
  · refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [CostedWith.ite_val, ite_eq_left hSkip, CostedWith.op_val]; exact hPSz
    · exact CostedWith.ite_within (fun _ => CostedWith.op_within .discoverUpdate acc κ)
        (fun h => absurd hSkip h)
    · rw [CostedWith.ite_val, ite_eq_left hSkip, CostedWith.op_val]; exact Nat.le_refl _
  · have hSkipF := hSkip
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
      not_or, Nat.not_le] at hSkip
    obtain ⟨⟨⟨⟨hSlotLt, _⟩, hPresNF⟩, _⟩, _⟩ := hSkip
    have hPresT : getBool acc.scratch.prevPresent ct.slot.toNat = true := by
      cases hB : getBool acc.scratch.prevPresent ct.slot.toNat
      · exact absurd hB hPresNF
      · rfl
    refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [CostedWith.ite_val, ite_eq_right hSkipF]
      dsimp only
      rw [CostedWith.ite_val]
      split
      · simp only [or3CostedBind_val, CostedWith.op_val, setBool_size, hPSz]
      · simp only [or3CostedBind_val, CostedWith.op_val, setBool_size, hPSz]
    · refine CostedWith.ite_within (fun h => absurd h hSkipF) (fun _ => ?_)
      dsimp only
      unfold updateOneStateChanHitWork
      refine CostedWith.ite_within (fun _ => ?_) (fun _ => ?_)
      · apply or3Bind_within_le
        · unfold resetSlotEvtCosted
          exact or3FoldNat_within _ _ _ κ (κ .discoverUpdate)
            (fun _ _ => CostedWith.op_within .discoverUpdate _ κ)
        · apply or3Bind_within
          · exact resetAutSlot_within cfg.actCount _ _ _ κ
          · exact CostedWith.op_within .discoverUpdate _ κ
        · unfold resetAutSlotWork updateSlotEvtWork; omega
      · apply or3Bind_within_le
        · apply or3Ite_within
          · intro _
            exact resetAutSlot_within cfg.actCount _ _ _ κ
          · intro _
            exact CostedWith.op_within .discoverUpdate _ κ
        · apply or3Bind_within
          · apply or3Ite_within
            · intro _
              exact updateSlotEvt_within cfg.actCount _ pa _ _ _ _ _ _ κ
            · intro _
              exact CostedWith.op_within .discoverUpdate _ κ
          · exact CostedWith.op_within .discoverUpdate _ κ
        · unfold resetAutSlotWork updateSlotEvtWork; omega
    · rw [CostedWith.ite_val, ite_eq_right hSkipF]
      dsimp only
      rw [CostedWith.ite_val]
      split
      · simp only [or3CostedBind_val, CostedWith.op_val]
        exact countTrueRec_setBool_false acc.scratch.prevPresent ct.slot.toNat cMax hSlotLt
          (by rw [hPSz]; exact hSlotLt) hPresT
      · simp only [or3CostedBind_val, CostedWith.op_val]
        exact countTrueRec_setBool_false acc.scratch.prevPresent ct.slot.toNat cMax hSlotLt
          (by rw [hPSz]; exact hSlotLt) hPresT

@[expose] def updateStateChannelsWork (κ : CostsOf Or3Site) (actCount prevLen curLen : Nat) : Nat :=
  2 * Library.replicate.control (κ .visit) cMax +
  or3FoldWork κ prevLen (κ .discoverUpdate) +
  curLen * (κ .visit + κ .discoverUpdate) +
  cMax * updateOneStateChanHitWork κ actCount +
  κ .visit +
  or3FoldWork κ cMax
    (resetAutSlotWork κ actCount + or3FoldWork κ actCount (κ .ctrlRebuild) + κ .ctrlRebuild) +
  κ .ctrlRebuild + κ .discoverUpdate

theorem updateStateChannels_within (cfg : Or3Config) (or2Chans : Array Or2ChanInfo)
    (or2NChans : UInt16) (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (disc : Or3DiscoverState) (κ : CostsOf Or3Site) :
    (updateStateChannelsCosted cfg or2Chans or2NChans prevToks curToks stepIdx pa disc).Within κ
      (updateStateChannelsWork κ cfg.actCount prevToks.size curToks.size) := by
  unfold updateStateChannelsCosted updateStateChannelsWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .discoverUpdate _ κ)
    (fun _ => by
      have hScratchSz : (buildPrevTokScratchCosted prevToks).val.prevPresent.size = cMax := by
        unfold buildPrevTokScratchCosted
        simp only [or3CostedBind_val, or3ReplicateArrayCosted_val]
        exact or3FoldNatCosted_const_inv (fun a : PrevTokScratch => a.prevPresent.size = cMax)
          prevToks.size _ _ Array.size_replicate (fun _ a _ hS => by
            rw [CostedWith.op_val]
            split
            · exact (setBool_size _ _ _).trans hS
            · exact hS)
      apply or3Bind_within
      · unfold buildPrevTokScratchCosted
        apply or3Bind_within (or3Replicate_within cMax false κ)
        apply or3Bind_within (or3Replicate_within cMax (0 : UInt64) κ)
        exact or3FoldNat_within _ _ _ κ (κ .discoverUpdate)
          (fun _ _ => CostedWith.op_within .discoverUpdate _ κ)
      · apply or3Bind_within
        · unfold or3FoldNatCosted
          refine CostedWith.Within.mono
            (b := curToks.size * (κ .visit + κ .discoverUpdate) +
              cMax * updateOneStateChanHitWork κ cfg.actCount + κ .visit)
            (or3FoldNatRec_amortized_within
              (fun a : StateChanLoopAcc => countTrueRec a.scratch.prevPresent cMax)
              (fun a : StateChanLoopAcc => a.scratch.prevPresent.size = cMax)
              (κ .discoverUpdate) (updateOneStateChanHitWork κ cfg.actCount) κ
              curToks.size 0 _ _ hScratchSz
              (fun a k hS =>
                updateOneStateChan_within cfg or2Chans stepIdx pa _ _ a (getTok curToks k) κ hS)) ?_
          have hCntLe : countTrueRec (buildPrevTokScratchCosted prevToks).val.prevPresent cMax ≤ cMax :=
            countTrueRec_le _ cMax
          have hMul : countTrueRec (buildPrevTokScratchCosted prevToks).val.prevPresent cMax *
              updateOneStateChanHitWork κ cfg.actCount ≤
              cMax * updateOneStateChanHitWork κ cfg.actCount :=
            Nat.mul_le_mul_right _ hCntLe
          dsimp only
          omega
        · unfold rebuildCtrlChansCosted
          apply or3Bind_within
          · refine CostedWith.Within.mono
              (b := or3FoldWork κ cMax
                (resetAutSlotWork κ cfg.actCount + or3FoldWork κ cfg.actCount (κ .ctrlRebuild) +
                  κ .ctrlRebuild))
              (or3FoldNat_within _ _ _ κ
                (resetAutSlotWork κ cfg.actCount + or3FoldWork κ cfg.actCount (κ .ctrlRebuild) +
                  κ .ctrlRebuild)
                (fun acc s => by
                  rcases acc with ⟨curCtrl, curList, curHash, ⟨chg, pt, qr, rt, adm, gen⟩⟩
                  apply CostedWith.Within.mono
                  · apply or3Ite_within
                    · intro _; exact CostedWith.op_within .ctrlRebuild _ κ
                    · intro _
                      apply or3Ite_within
                      · intro _
                        exact or3Bind_within (resetAutSlot_within cfg.actCount s _ _ κ)
                          (CostedWith.op_within .ctrlRebuild _ κ)
                      · intro _
                        apply or3Ite_within
                        · intro _
                          apply or3Bind_within
                          · apply or3Ite_within
                            · intro _; exact evalAutChan_within cfg.actCount _ _ _ _ _ _ _ _ κ
                            · intro _; exact clearAutAdmSlot_within cfg.actCount _ _ κ
                          · exact CostedWith.op_within .ctrlRebuild _ κ
                        · intro _; exact CostedWith.op_within .ctrlRebuild _ κ
                  · omega)) ?_
            exact or3FoldWork_mono (Nat.min_le_left _ _) (Nat.le_refl _)
          · exact CostedWith.op_within .ctrlRebuild _ κ)).mono ?_
  omega

@[expose] def computeStateKeyWork (κ : CostsOf Or3Site) (ctrlLen : Nat) : Nat :=
  or3FoldWork κ ctrlLen (κ .stateKey) + κ .stateKey

theorem computeStateKey_within (or2Chans : Array Or2ChanInfo) (ctrl : Array Or3CtrlChan)
    (curPresent : Array Bool) (curSlotVal : Array UInt64)
    (ctrlChans : Array UInt16) (activeSetHash : UInt64) (κ : CostsOf Or3Site) :
    (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal ctrlChans activeSetHash).Within κ
      (computeStateKeyWork κ ctrlChans.size) := by
  unfold computeStateKeyCosted computeStateKeyWork
  exact or3Bind_within
    (or3FoldNat_within _ _ _ κ (κ .stateKey) (fun _ _ => CostedWith.op_within .stateKey _ κ))
    (CostedWith.op_within .stateKey _ κ)

@[expose] def resetGraphWork (κ : CostsOf Or3Site) (nStates nEdges : Nat) : Nat :=
  or3FoldWork κ nStates (κ .graphReset) +
  Library.replicate.control (κ .visit) nStates +
  Library.replicate.control (κ .visit) (nStates * inDeg) +
  2 * Library.replicate.control (κ .visit) nEdges +
  κ .graphReset

theorem resetGraph_within (cfg : Or3Config) (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (κ : CostsOf Or3Site) :
    (resetGraphCosted cfg nodes edges fifo).Within κ
      (resetGraphWork κ cfg.nStates (cfg.nStates * cfg.actCount)) := by
  unfold resetGraphCosted resetGraphWork
  apply or3Bind_within_le
  · exact or3FoldNat_within _ _ _ κ (κ .graphReset) (fun _ _ => CostedWith.op_within .graphReset _ κ)
  · apply or3Ite_within
    · intro _
      apply or3Bind_within (or3Replicate_within cfg.nStates (0 : UInt32) κ)
      apply or3Bind_within (or3Replicate_within (cfg.nStates * inDeg) Or3InEdge.empty κ)
      apply or3Bind_within (or3Replicate_within (cfg.nStates * cfg.actCount) (0 : UInt32) κ)
      apply or3Bind_within (or3Replicate_within (cfg.nStates * cfg.actCount) (0 : UInt8) κ)
      exact CostedWith.op_within .graphReset _ κ
    · intro _
      exact CostedWith.op_within .graphReset _ κ
  · omega

@[expose] def findOrAllocNodeWork (κ : CostsOf Or3Site) (actCount scalCount : Nat) : Nat :=
  or3FoldWork κ inDeg (κ .nodeAlloc) +
  or3FoldWork κ actCount (or3FoldWork κ scalCount (κ .nodeAlloc) + κ .nodeAlloc) +
  κ .nodeAlloc

theorem findOrAllocNode_within (cfg : Or3Config) (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (stepIdx keyHash : UInt64) (κ : CostsOf Or3Site) :
    (findOrAllocNodeCosted cfg nodes edges stepIdx keyHash).Within κ
      (findOrAllocNodeWork κ cfg.actCount cfg.scalCount) := by
  unfold findOrAllocNodeCosted findOrAllocNodeWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .nodeAlloc _ κ)
    (fun _ => by
      apply or3Bind_within
      · unfold clearNodeInEdgesCosted
        exact or3FoldNat_within _ _ _ κ (κ .nodeAlloc) (fun _ _ => CostedWith.op_within .nodeAlloc _ κ)
      · apply or3Bind_within
        · unfold clearNodeOutEdgesCosted
          refine or3FoldNat_within _ _ _ κ (or3FoldWork κ cfg.scalCount (κ .nodeAlloc) + κ .nodeAlloc)
            (fun _ _ => ?_)
          apply or3Bind_within
          · unfold clearEdgeScalarsCosted
            exact or3FoldNat_within _ _ _ κ (κ .nodeAlloc)
              (fun _ _ => CostedWith.op_within .nodeAlloc _ κ)
          · exact CostedWith.op_within .nodeAlloc _ κ
        · exact CostedWith.op_within .nodeAlloc _ κ)).mono ?_
  omega

@[expose] def recordInEdgeWork (κ : CostsOf Or3Site) : Nat :=
  or3FoldWork κ inDeg (κ .edgeUpdate) + κ .edgeUpdate

theorem recordInEdge_within (cfg : Or3Config) (nodes : Or3GraphNodes) (v u : UInt16)
    (uGen : UInt32) (a : UInt16) (κ : CostsOf Or3Site) :
    (recordInEdgeCosted cfg nodes v u uGen a).Within κ (recordInEdgeWork κ) := by
  unfold recordInEdgeCosted recordInEdgeWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .edgeUpdate _ κ)
    (fun _ => by
      apply or3Bind_within
      · exact or3FoldNat_within _ _ _ κ (κ .edgeUpdate)
          (fun _ _ => CostedWith.op_within .edgeUpdate _ κ)
      · exact or3Ite_within (fun _ => CostedWith.op_within .edgeUpdate _ κ)
          (fun _ => CostedWith.op_within .edgeUpdate _ κ))).mono ?_
  omega

theorem pushFifo_within (cfg : Or3Config) (nodes : Or3GraphNodes) (fifo : Or3FifoAndPrev)
    (u : UInt16) (κ : CostsOf Or3Site) :
    (pushFifoCosted cfg nodes fifo u).Within κ (κ .backup) := by
  unfold pushFifoCosted
  dsimp only
  split <;> exact CostedWith.op_within .backup _ κ

@[expose] def evalEdgeQWork (κ : CostsOf Or3Site) (scalCount : Nat) : Nat :=
  or3FoldWork κ scalCount (κ .backup) + κ .backup

theorem evalEdgeQ_within (scalCount : Nat) (edges : Or3GraphEdges) (ei : Nat)
    (curScal : Array Binary32) (κ : CostsOf Or3Site) :
    (evalEdgeQCosted scalCount edges ei curScal).Within κ (evalEdgeQWork κ scalCount) := by
  unfold evalEdgeQCosted evalEdgeQWork
  exact or3Bind_within
    (or3FoldNat_within _ _ _ κ (κ .backup) (fun _ _ => CostedWith.op_within .backup _ κ))
    (CostedWith.op_within .backup _ κ)

@[expose] def evalNodeV0Work (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  or3FoldWork κ (actCount - 1) (κ .backup)

@[expose] def evalNodeVBasisWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  or3FoldWork κ (actCount - 1) (κ .backup)

@[expose] def recomputeNodeVExpWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  or3FoldWork κ actCount (κ .backup)

@[expose] def backupEdgeWork (κ : CostsOf Or3Site) (actCount scalCount : Nat) : Nat :=
  evalNodeV0Work κ actCount + κ .backup +
  or3FoldWork κ scalCount (evalNodeVBasisWork κ actCount + 2 * κ .backup) +
  κ .backup

theorem backupEdge_within (cfg : Or3Config) (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (u : UInt16) (a : Nat) (κ : CostsOf Or3Site) :
    (backupEdgeCosted cfg nodes edges u a).Within κ (backupEdgeWork κ cfg.actCount cfg.scalCount) := by
  unfold backupEdgeCosted backupEdgeWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .backup _ κ)
    (fun _ => by
      apply or3Bind_within
      · apply or3Ite_within
        · intro _
          apply or3Bind_within
          · unfold evalNodeV0Costed
            exact or3FoldNat_within _ _ _ κ (κ .backup) (fun _ _ => CostedWith.op_within .backup _ κ)
          · exact CostedWith.op_within .backup _ κ
        · intro _
          exact CostedWith.op_within .backup _ κ
      · apply or3Bind_within
        · unfold backupEdgeScalarsFieldsCosted
          refine or3FoldNat_within _ _ _ κ (evalNodeVBasisWork κ cfg.actCount + 2 * κ .backup)
            (fun _ _ => ?_)
          apply or3Bind_within_le
          · apply or3Ite_within
            · intro _
              apply or3Bind_within
              · unfold evalNodeVBasisFieldsCosted
                exact or3FoldNat_within _ _ _ κ (κ .backup) (fun _ _ => CostedWith.op_within .backup _ κ)
              · exact CostedWith.op_within .backup _ κ
            · intro _
              exact CostedWith.op_within .backup _ κ
          · exact CostedWith.op_within .backup _ κ
          · unfold evalNodeVBasisWork; omega
        · exact CostedWith.op_within .backup _ κ)).mono ?_
  unfold evalNodeV0Work; omega

theorem recomputeNodeVExp_within (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) (κ : CostsOf Or3Site) :
    (recomputeNodeVExpCosted cfg nodes edges stepIdx u).Within κ
      (recomputeNodeVExpWork κ cfg.actCount) := by
  unfold recomputeNodeVExpCosted recomputeNodeVExpWork
  exact or3FoldNat_within _ _ _ κ (κ .backup) (fun _ _ => CostedWith.op_within .backup _ κ)

@[expose] def backupOneInEdgeWork (κ : CostsOf Or3Site) (actCount scalCount : Nat) : Nat :=
  backupEdgeWork κ actCount scalCount + recomputeNodeVExpWork κ actCount + 2 * κ .backup

theorem backupOneInEdge_within (cfg : Or3Config) (v : UInt16) (vGen : UInt32)
    (acc : Or3BackupAcc) (i : Nat) (κ : CostsOf Or3Site) :
    (backupOneInEdgeCosted cfg v vGen acc i).Within κ
      (backupOneInEdgeWork κ cfg.actCount cfg.scalCount) := by
  unfold backupOneInEdgeCosted backupOneInEdgeWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .backup _ κ)
    (fun _ => by
      apply or3Bind_within (backupEdge_within cfg acc.nodes acc.edges _ _ κ)
      apply or3Bind_within (recomputeNodeVExp_within cfg acc.nodes _ acc.fifo.stepIdx _ κ)
      exact or3Ite_within
        (fun _ => or3Bind_within (pushFifo_within cfg _ acc.fifo _ κ)
          (CostedWith.op_within .backup _ κ))
        (fun _ => CostedWith.op_within .backup _ κ))).mono ?_
  omega

@[expose] def runFifoBackupsWork (κ : CostsOf Or3Site) (actCount scalCount : Nat) : Nat :=
  or3FoldWork κ kPlan (or3FoldWork κ inDeg (backupOneInEdgeWork κ actCount scalCount))

theorem runFifoBackups_within (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) (κ : CostsOf Or3Site) :
    (runFifoBackupsCosted cfg nodes edges fifo).Within κ
      (runFifoBackupsWork κ cfg.actCount cfg.scalCount) := by
  unfold runFifoBackupsCosted runFifoBackupsWork
  refine or3FoldNat_within _ _ _ κ
    (or3FoldWork κ inDeg (backupOneInEdgeWork κ cfg.actCount cfg.scalCount)) (fun acc _ => ?_)
  rcases acc with ⟨nd, ed, ff⟩
  dsimp only
  apply CostedWith.Within.mono
  · apply or3Ite_within
    · intro _; exact CostedWith.op_within .backup _ κ
    · intro _
      apply or3Ite_within
      · intro _; exact CostedWith.op_within .backup _ κ
      · intro _
        exact or3FoldNat_within _ _ _ κ (backupOneInEdgeWork κ cfg.actCount cfg.scalCount)
          (fun innerAcc i => backupOneInEdge_within cfg _ _ innerAcc i κ)
  · unfold or3FoldWork inDeg backupOneInEdgeWork
    omega

@[expose] def updatePlannerWork (κ : CostsOf Or3Site) (actCount scalCount nStates nEdges : Nat) : Nat :=
  or3FoldWork κ actCount (κ .edgeUpdate) + 2 * κ .edgeUpdate +
  2 * or3FoldWork κ scalCount (κ .edgeUpdate) + κ .edgeUpdate +
  resetGraphWork κ nStates nEdges +
  recordInEdgeWork κ +
  backupEdgeWork κ actCount scalCount +
  recomputeNodeVExpWork κ actCount +
  runFifoBackupsWork κ actCount scalCount +
  κ .graphReset + 2 * κ .backup

theorem updatePlanner_within (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) (curNode : UInt16) (rewNorm : Binary32)
    (κ : CostsOf Or3Site) :
    (updatePlannerCosted cfg nodes edges fifo curNode rewNorm).Within κ
      (updatePlannerWork κ cfg.actCount cfg.scalCount cfg.nStates (cfg.nStates * cfg.actCount)) := by
  unfold updatePlannerCosted updatePlannerWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .edgeUpdate _ κ)
    (fun _ => by
      apply or3Bind_within
      · unfold checkCompositeCtrlCosted
        exact or3Ite_within
          (fun _ => CostedWith.op_within .edgeUpdate _ κ)
          (fun _ =>
            or3Bind_within
              (or3FoldNat_within _ _ _ κ (κ .edgeUpdate)
                (fun _ _ => CostedWith.op_within .edgeUpdate _ κ))
              (by dsimp only; split <;> exact CostedWith.op_within .edgeUpdate _ κ))
      · apply or3Bind_within
        · unfold updatePlannerRewardCosted
          exact or3Ite_within
            (fun _ => CostedWith.op_within .edgeUpdate _ κ)
            (fun _ => by
              apply or3Bind_within
              · unfold computePlannerRewStatsCosted
                exact or3FoldNat_within _ _ _ κ (κ .edgeUpdate)
                  (fun _ _ => CostedWith.op_within .edgeUpdate _ κ)
              · apply or3Bind_within
                · exact or3Ite_within
                    (fun _ => by
                      unfold updateEdgeRsCosted
                      exact or3FoldNat_within _ _ _ κ (κ .edgeUpdate)
                        (fun _ _ => CostedWith.op_within .edgeUpdate _ κ))
                    (fun _ => CostedWith.op_within .edgeUpdate _ κ)
                · exact CostedWith.op_within .edgeUpdate _ κ)
        · exact or3Ite_within
            (fun _ => or3Bind_within (resetGraph_within cfg _ _ fifo κ)
              (CostedWith.op_within .graphReset _ κ))
            (fun _ => by
              apply or3Bind_within
              · exact or3Ite_within
                  (fun _ => recordInEdge_within cfg _ curNode fifo.prevNode fifo.prevNodeGen _ κ)
                  (fun _ => CostedWith.op_within .edgeUpdate _ κ)
              · unfold finishPlannerBackupsCosted
                exact or3Ite_within
                  (fun _ => CostedWith.op_within .backup _ κ)
                  (fun _ => by
                    apply or3Bind_within (backupEdge_within cfg _ _ fifo.prevNode _ κ)
                    apply or3Bind_within (recomputeNodeVExp_within cfg _ _ fifo.stepIdx fifo.prevNode κ)
                    apply or3Bind_within
                    · exact or3Ite_within
                        (fun _ => pushFifo_within cfg _ fifo fifo.prevNode κ)
                        (fun _ => CostedWith.op_within .backup _ κ)
                    · apply or3Bind_within (runFifoBackups_within cfg _ _ _ κ)
                      exact CostedWith.op_within .backup _ κ)))).mono ?_
  unfold or3FoldWork recordInEdgeWork
  omega

@[expose] def overlayPlanAndExpWork (κ : CostsOf Or3Site) (actCount scalCount : Nat) : Nat :=
  evalEdgeQWork κ scalCount +
  or3FoldWork κ (actCount - 1) (evalEdgeQWork κ scalCount + κ .overlay) +
  or3FoldWork κ (actCount - 1) (κ .overlay) + 2 * κ .overlay +
  or3FoldWork κ actCount (max (evalEdgeQWork κ scalCount) (κ .overlay) + κ .overlay)

theorem overlayPlanAndExp_within (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (curNode : UInt16)
    (curScal qMf : Array Binary32) (κ : CostsOf Or3Site) :
    (overlayPlanAndExpCosted cfg nodes edges stepIdx curNode curScal qMf).Within κ
      (overlayPlanAndExpWork κ cfg.actCount cfg.scalCount) := by
  unfold overlayPlanAndExpCosted overlayPlanAndExpWork
  refine (or3Ite_within
    (fun _ => CostedWith.op_within .overlay _ κ)
    (fun _ => by
      apply or3Bind_within
      · unfold computeVPlanMaxCosted
        apply or3Bind_within (evalEdgeQ_within cfg.scalCount edges _ curScal κ)
        refine or3FoldNat_within _ _ _ κ (evalEdgeQWork κ cfg.scalCount + κ .overlay) (fun _ _ => ?_)
        exact or3Bind_within (evalEdgeQ_within cfg.scalCount edges _ curScal κ)
          (CostedWith.op_within .overlay _ κ)
      · apply or3Bind_within
        · exact or3Ite_within
            (fun _ => by
              apply or3Bind_within
              · unfold computeQSpanCosted
                exact or3Bind_within
                  (or3FoldNat_within _ _ _ κ (κ .overlay) (fun _ _ => CostedWith.op_within .overlay _ κ))
                  (CostedWith.op_within .overlay _ κ)
              · exact CostedWith.op_within .overlay _ κ)
            (fun _ => CostedWith.op_within .overlay _ κ)
        · refine or3FoldNat_within _ _ _ κ
            (max (evalEdgeQWork κ cfg.scalCount) (κ .overlay) + κ .overlay) (fun _ _ => ?_)
          apply or3Bind_within
          · exact or3Ite_within
              (fun _ => evalEdgeQ_within cfg.scalCount edges _ curScal κ)
              (fun _ => CostedWith.op_within .overlay _ κ)
          · exact CostedWith.op_within .overlay _ κ)).mono ?_
  omega

@[expose] def or3PrePlanWork (κ : CostsOf Or3Site)
    (actCount scalCount nStates nEdges prevLen curLen : Nat) : Nat :=
  updateStateChannelsWork κ actCount prevLen curLen +
  resetGraphWork κ nStates nEdges +
  computeStateKeyWork κ cMax +
  2 * findOrAllocNodeWork κ actCount scalCount +
  updatePlannerWork κ actCount scalCount nStates nEdges +
  overlayPlanAndExpWork κ actCount scalCount +
  2 * κ .scalarOp + κ .overlay

@[expose] def or3PostStepWork (κ : CostsOf Or3Site) (actCount : Nat) : Nat :=
  recordPolicyPiWork κ actCount + κ .scalarOp

theorem or3PrePlan_within (w : Acorn.Wire.WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (hWf : Or3WellFormed w st) (κ : CostsOf Or3Site) :
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).Within κ
      (or3PrePlanWork κ w.iface.maxActions.word.toNat (scalCountFor w)
        (nStatesFor w.iface.maxActions.word.toNat) (nEdgesFor w.iface.maxActions.word.toNat)
        prevToks.size cur.curToks.size) := by
  let cfg := Or3Config.forWire w
  have hSt1CCLe :
      (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
        (fun _ =>
          CostedWith.bind
            (updateStateChannelsCosted cfg chan.chans chan.nChans prevToks cur.curToks
              st.fifo.stepIdx pa st.disc)
            fun (disc1, hashChanged) =>
              CostedWith.ite hashChanged
                (fun _ =>
                  CostedWith.bind (resetGraphCosted cfg st.nodes st.edges st.fifo) fun rst =>
                    CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
        (fun _ => CostedWith.op .scalarOp st)).val.disc.ctrlChans.size ≤ cMax := by
    rw [CostedWith.ite_val]
    split
    · rename_i hDo
      simp only [Bool.and_eq_true, bne_iff_ne] at hDo
      have hD1 := updateStateChannels_preserves_wf w chan.chans chan.nChans prevToks cur.curToks
        st.fifo.stepIdx pa st.disc hDo.2 hWf.discWf
      rw [or3CostedBind_val, CostedWith.ite_val]
      split
      · rw [or3CostedBind_val, CostedWith.op_val]; exact hD1.ctrlChansLe
      · rw [CostedWith.op_val]; exact hD1.ctrlChansLe
    · rw [CostedWith.op_val]; exact hWf.discWf.ctrlChansLe
  unfold or3PrePlanCosted or3PrePlanWork
  apply or3Bind_within_le
  · exact or3Ite_within
      (fun _ =>
        or3Bind_within (updateStateChannels_within cfg chan.chans chan.nChans prevToks
          cur.curToks st.fifo.stepIdx pa st.disc κ)
          (or3Ite_within
            (fun _ => or3Bind_within (resetGraph_within cfg st.nodes st.edges st.fifo κ)
              (CostedWith.op_within .scalarOp _ κ))
            (fun _ => CostedWith.op_within .scalarOp _ κ)))
      (fun _ => CostedWith.op_within .scalarOp _ κ)
  · exact or3Ite_within
      (fun _ => CostedWith.op_within .scalarOp _ κ)
      (fun _ => by
        apply or3Bind_within
        · refine CostedWith.Within.mono (b := computeStateKeyWork κ cMax)
            (computeStateKey_within chan.chans _ cur.curPresent cur.curSlotVal _ _ κ) ?_
          unfold computeStateKeyWork
          exact Nat.add_le_add_right (or3FoldWork_mono hSt1CCLe (Nat.le_refl _)) _
        · apply or3Bind_within (findOrAllocNode_within cfg _ _ _ _ κ)
          apply or3Bind_within
          · exact or3Ite_within
              (fun _ =>
                or3Bind_within (updatePlanner_within cfg _ _ _ _ rewNorm κ)
                  (or3Ite_within
                    (fun _ => or3Bind_within (findOrAllocNode_within cfg _ _ _ _ κ)
                      (CostedWith.op_within .scalarOp _ κ))
                    (fun _ => CostedWith.op_within .scalarOp _ κ)))
              (fun _ => CostedWith.op_within .scalarOp _ κ)
          · exact or3Bind_within (overlayPlanAndExp_within cfg _ _ _ _ cur.curScal qMf κ)
              (CostedWith.op_within .overlay _ κ))
  · dsimp only [cfg, Or3Config.forWire, nEdgesFor, nStatesFor]
    omega

theorem or3PostStep_within (w : Acorn.Wire.WireInterface) (st : Or3State) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (curScal : Array Binary32)
    (planActive : Bool) (curNode : UInt16) (action : Nat) (κ : CostsOf Or3Site) :
    (or3PostStepCosted (Or3Config.forWire w) st qVals mask curScal planActive curNode action).Within κ
      (or3PostStepWork κ w.iface.maxActions.word.toNat) := by
  unfold or3PostStepCosted or3PostStepWork
  exact or3Bind_within (recordPolicyPi_within qVals mask κ)
    (CostedWith.op_within .scalarOp _ κ)

theorem Or3_polyWork (w : Acorn.Wire.WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (action : Nat)
    (hWf : Or3WellFormed w st)
    (hPrevLe : prevToks.size ≤ w.iface.maxTokens)
    (hCurLe : cur.curToks.size ≤ w.iface.maxTokens)
    (κ : CostsOf Or3Site) :
    let pre := or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf
    pre.Within κ
      (or3PrePlanWork κ w.iface.maxActions.word.toNat (scalCountFor w)
        (nStatesFor w.iface.maxActions.word.toNat) (nEdgesFor w.iface.maxActions.word.toNat)
        w.iface.maxTokens w.iface.maxTokens) ∧
    (or3PostStepCosted (Or3Config.forWire w) pre.val.state pre.val.qVals mask cur.curScal
      pre.val.planActive pre.val.curNode action).Within κ
      (or3PostStepWork κ w.iface.maxActions.word.toNat) := by
  refine ⟨?_, or3PostStep_within w _ _ mask cur.curScal _ _ action κ⟩
  refine (or3PrePlan_within w st chan prevToks cur hasPrev pa rewNorm qMf hWf κ).mono ?_
  unfold or3PrePlanWork updateStateChannelsWork
  have h1 := or3FoldWork_mono (κ := κ) hPrevLe (Nat.le_refl (κ .discoverUpdate))
  have h2 := Nat.mul_le_mul_right (κ .visit + κ .discoverUpdate) hCurLe
  omega

theorem Or3_polyWork_unit_linear (w : Acorn.Wire.WireInterface) :
    let κ : CostsOf Or3Site := fun _ => 1
    let a := w.iface.maxActions.word.toNat
    let s := scalCountFor w
    let ns := nStatesFor a
    let ne := nEdgesFor a
    let t := w.iface.maxTokens
    or3PrePlanWork κ a s ns ne t t ≤ 10000000 + 100 * t + 200 * s + 100000 * a ∧
    or3PostStepWork κ a ≤ 50 + 20 * a := by
  have hAct : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hsLe : scalCountFor w ≤ 8 := Nat.min_le_left _ _
  have hNs : nStatesFor w.iface.maxActions.word.toNat ≤ 4096 := nStatesFor_le_4096 _
  have hNe : nEdgesFor w.iface.maxActions.word.toNat ≤ 262144 := nEdgesFor_le hAct
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [or3PrePlanWork, updateStateChannelsWork, updateOneStateChanHitWork,
      resetAutSlotWork, updateSlotEvtWork,
      resetGraphWork, computeStateKeyWork, findOrAllocNodeWork, updatePlannerWork, recordInEdgeWork,
      backupEdgeWork, evalNodeV0Work, evalNodeVBasisWork, recomputeNodeVExpWork, runFifoBackupsWork,
      backupOneInEdgeWork, overlayPlanAndExpWork, evalEdgeQWork, or3FoldWork,
      cMax, inDeg, kPlan, Library.control, Library.passes]
    have hAM : w.iface.maxActions.word.toNat * (1 + (scalCountFor w * (1 + 1) + 1 + 1)) ≤
        20 * w.iface.maxActions.word.toNat := by
      rw [Nat.mul_comm 20]
      exact Nat.mul_le_mul_left _ (by omega)
    have hSA : scalCountFor w * (1 + ((w.iface.maxActions.word.toNat - 1) * (1 + 1) + 1 + 2 * 1)) ≤
        8 * (2 * w.iface.maxActions.word.toNat + 4) :=
      Nat.mul_le_mul hsLe (by omega)
    have hAO : w.iface.maxActions.word.toNat * (1 + (scalCountFor w * (1 + 1) + 1 + 1 + 1)) ≤
        22 * w.iface.maxActions.word.toNat := by
      rw [Nat.mul_comm 22]
      exact Nat.mul_le_mul_left _ (by omega)
    have hAO1 : (w.iface.maxActions.word.toNat - 1) * (1 + (scalCountFor w * (1 + 1) + 1 + 1 + 1)) ≤
        22 * w.iface.maxActions.word.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)) hAO
    have hM : max (scalCountFor w * (1 + 1) + 1 + 1) 1 = scalCountFor w * (1 + 1) + 1 + 1 :=
      Nat.max_eq_left (by omega)
    rw [hM]
    omega
  · simp only [or3PostStepWork, recordPolicyPiWork, or3FoldWork]
    omega

private theorem csluBind_within {α β : Type} {first : CostedWith Acorn.Cslu.CsluSite α}
    {next : α → CostedWith Acorn.Cslu.CsluSite β} {κ : CostsOf Acorn.Cslu.CsluSite} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

private theorem csluFoldNatRec_within {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Acorn.Cslu.CsluSite α) (κ : CostsOf Acorn.Cslu.CsluSite)
    (bound : Nat) (hf : ∀ a k, (f a k).Within κ bound) :
    (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).Within κ (Acorn.Cslu.csluFoldWork κ rem bound) := by
  induction rem generalizing i acc with
  | zero =>
    unfold Acorn.R2A2Cap.foldNatRecCosted Acorn.Cslu.csluFoldWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold Acorn.R2A2Cap.foldNatRecCosted Acorn.Cslu.csluFoldWork
    have hNext := ih (i + 1) (f acc i).val
    unfold Acorn.Cslu.csluFoldWork at hNext
    refine (CostedWith.charge_within (csluBind_within (hf acc i) hNext)).mono ?_
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem csluFoldNat_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Acorn.Cslu.CsluSite α) (κ : CostsOf Acorn.Cslu.CsluSite)
    (bound : Nat) (hf : ∀ a k, (f a k).Within κ bound) :
    (Acorn.R2A2Cap.foldNatCosted n init f).Within κ (Acorn.Cslu.csluFoldWork κ n bound) :=
  csluFoldNatRec_within n 0 init f κ bound hf

private theorem csluFindLegalRec_within {n : Nat} (allowed : Vector Bool n) (rem i : Nat)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.findLegalRecCosted allowed rem i).Within κ (rem * κ .visit + κ .read) := by
  induction rem generalizing i with
  | zero =>
    unfold Acorn.R2A2Cap.findLegalRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .read (none : Option (Fin n)) κ
  | succ rem ih =>
    unfold Acorn.R2A2Cap.findLegalRecCosted
    have hBody : (if h : i < n then
        if allowed[i] = true then CostedWith.op (σ := Acorn.Cslu.CsluSite) .read (some ⟨i, h⟩)
        else Acorn.R2A2Cap.findLegalRecCosted allowed rem (i + 1)
      else CostedWith.op .read none).Within κ (rem * κ .visit + κ .read) := by
      split
      · split
        · exact (CostedWith.op_within .read _ κ).mono (Nat.le_add_left _ _)
        · exact ih (i + 1)
      · exact (CostedWith.op_within .read _ κ).mono (Nat.le_add_left _ _)
    refine (CostedWith.charge_within hBody).mono ?_
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem csluFirstLegal_within {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.firstLegalCosted mask).Within κ
      (Acorn.Cslu.csluFirstLegalWork κ maxActions.word.toNat) := by
  unfold Acorn.R2A2Cap.firstLegalCosted Acorn.Cslu.csluFirstLegalWork
  apply csluBind_within (csluFindLegalRec_within mask.allowed maxActions.word.toNat 0 κ)
  cases (Acorn.R2A2Cap.findLegalRecCosted mask.allowed maxActions.word.toNat 0).val with
  | some a => exact CostedWith.op_within .actionSelect a κ
  | none =>
    exact CostedWith.op_within .actionSelect (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat) κ

private theorem csluReplicateArray_within {α : Type} (n : Nat) (v : α)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.replicateArrayCosted n v).Within κ (Library.replicate.control (κ .visit) n) := by
  unfold Acorn.R2A2Cap.replicateArrayCosted
  apply CostedWith.Within.mono
  · exact csluBind_within (CostedWith.replicate_within n v κ) (CostedWith.pure_within _ κ)
  · dsimp only [CostSite.visit]; omega

private theorem csluListGet_within {α : Type} (xs : List α) (n : Nat)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.listGetCosted xs n).Within κ (xs.length * κ .visit + κ .read) := by
  induction xs generalizing n with
  | nil =>
    unfold Acorn.R2A2Cap.listGetCosted
    simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .read (none : Option α) κ
  | cons x rest ih =>
    cases n with
    | zero =>
      unfold Acorn.R2A2Cap.listGetCosted
      exact (CostedWith.op_within .read (some x) κ).mono (Nat.le_add_left _ _)
    | succ k =>
      unfold Acorn.R2A2Cap.listGetCosted
      refine (CostedWith.charge_within (ih k)).mono ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem csluInsertSorted32_len (x : Binary32) (xs : List Binary32) :
    (Acorn.R2A2Cap.insertSorted32Costed x xs).val.length = xs.length + 1 := by
  induction xs with
  | nil =>
    unfold Acorn.R2A2Cap.insertSorted32Costed
    simp only [CostedWith.op_val, List.length_singleton, List.length_nil]
  | cons y ys ih =>
    unfold Acorn.R2A2Cap.insertSorted32Costed
    simp only [CostedWith.charge_val, CostedWith.ite_val, CostedWith.pure_val, costedBind_val]
    split
    · rfl
    · simp only [List.length_cons, ih]

private theorem csluInsertSorted32_within (x : Binary32) (xs : List Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.insertSorted32Costed x xs).Within κ ((xs.length + 1) * κ .compare) := by
  induction xs with
  | nil =>
    unfold Acorn.R2A2Cap.insertSorted32Costed
    simpa only [List.length_nil, Nat.zero_add, Nat.one_mul] using CostedWith.op_within .compare [x] κ
  | cons y ys ih =>
    unfold Acorn.R2A2Cap.insertSorted32Costed
    have hNo : ((Acorn.R2A2Cap.insertSorted32Costed x ys).bind
        (fun rest => CostedWith.pure (y :: rest))).Within κ ((ys.length + 1) * κ .compare) :=
      (csluBind_within ih (CostedWith.pure_within (y :: (Acorn.R2A2Cap.insertSorted32Costed x ys).val) κ)).mono
        (Nat.le_of_eq (Nat.add_zero _))
    refine (CostedWith.charge_within
      (CostedWith.ite_within
        (fun _ => (CostedWith.pure_within (x :: y :: ys) κ).mono (Nat.zero_le _))
        (fun _ => hNo))).mono ?_
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem csluSort32_len (acc xs : List Binary32) :
    (Acorn.R2A2Cap.sort32Costed acc xs).val.length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil =>
    unfold Acorn.R2A2Cap.sort32Costed
    simp only [CostedWith.op_val, List.length_nil, Nat.add_zero]
  | cons x rest ih =>
    unfold Acorn.R2A2Cap.sort32Costed
    simp only [CostedWith.charge_val, costedBind_val]
    rw [ih, csluInsertSorted32_len]
    simp only [List.length_cons]; omega

private theorem csluSort32_within (acc xs : List Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.sort32Costed acc xs).Within κ
      (xs.length * (κ .visit + (acc.length + xs.length) * κ .compare) + κ .visit) := by
  induction xs generalizing acc with
  | nil =>
    unfold Acorn.R2A2Cap.sort32Costed
    simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | cons x rest ih =>
    unfold Acorn.R2A2Cap.sort32Costed
    have hIns := csluInsertSorted32_within x acc κ
    have hRest := ih (Acorn.R2A2Cap.insertSorted32Costed x acc).val
    rw [csluInsertSorted32_len] at hRest
    have hEq : acc.length + 1 + rest.length = acc.length + (rest.length + 1) := by omega
    rw [hEq] at hRest
    refine (CostedWith.charge_within (csluBind_within hIns hRest)).mono ?_
    have hStepLe : (acc.length + 1) * κ .compare ≤
        (acc.length + (rest.length + 1)) * κ .compare :=
      Nat.mul_le_mul_right (κ .compare) (by omega)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem csluMedianWork_mono' (κ : CostsOf Acorn.Cslu.CsluSite) {a b : Nat} (h : a ≤ b) :
    Acorn.Cslu.csluMedianWork κ a ≤ Acorn.Cslu.csluMedianWork κ b := by
  unfold Acorn.Cslu.csluMedianWork
  have hSq : a * a ≤ b * b := Nat.mul_le_mul h h
  have h1 : a * (κ .visit + a * κ .compare) ≤ b * (κ .visit + b * κ .compare) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ hSq)
  have h2 : a * κ .visit ≤ b * κ .visit := Nat.mul_le_mul_right _ h
  have h3 := Library.control_mono .length (visit := κ .visit) h
  omega

private theorem csluMedian32_within (ops : R2A2CapOps) (xs : List Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.median32Costed ops xs).Within κ (Acorn.Cslu.csluMedianWork κ xs.length) := by
  unfold Acorn.R2A2Cap.median32Costed Acorn.Cslu.csluMedianWork
  have hSort := csluSort32_within [] xs κ
  simp only [List.length_nil, Nat.zero_add] at hSort
  have hLenEq : (Acorn.R2A2Cap.sort32Costed [] xs).val.length = xs.length := by
    simpa only [List.length_nil, Nat.zero_add] using csluSort32_len [] xs
  apply CostedWith.Within.mono
  · apply csluBind_within hSort
    apply csluBind_within (CostedWith.length_within _ κ)
    apply csluBind_within (csluListGet_within _ _ κ)
    cases (Acorn.R2A2Cap.listGetCosted (Acorn.R2A2Cap.sort32Costed [] xs).val _).val <;>
      exact CostedWith.op_within R2A2CapSite.scalarOp _ κ
  · rw [hLenEq]; dsimp only [CostSite.visit]; omega

private theorem csluEncodeObs_within {maxTokens maxScalars : Nat} (ops : R2A2CapOps)
    (bCfg : Acorn.R2A2Cap.Config) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.encodeObsCosted ops bCfg obs).Within κ
      (Acorn.Cslu.csluEncodeObsWork κ bCfg maxTokens maxScalars) := by
  unfold Acorn.R2A2Cap.encodeObsCosted Acorn.Cslu.csluEncodeObsWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within (csluReplicateArray_within _ _ κ)
    apply csluBind_within
      ((CostedWith.foldl_within (fun _ _ _ => CostedWith.op_within .encodeToken _ κ)).mono
        (Library.work_mono .foldl obs.tokensBounded (Nat.le_refl _)))
    apply csluBind_within (csluReplicateArray_within _ _ κ)
    apply csluBind_within (csluReplicateArray_within _ _ κ)
    apply csluBind_within
      (csluFoldNat_within maxScalars _ _ κ (κ .encodeScalar)
        (fun _ _ => CostedWith.op_within .encodeScalar _ κ))
    exact csluFoldNat_within bCfg.obsDim _ _ κ (κ .encodeOut)
      (fun _ _ => CostedWith.op_within .encodeOut _ κ)
  · dsimp only [CostSite.visit]; omega

private theorem csluDotWide_within (ws xs : Array Binary32) (count base : Nat) (init64 : Binary64)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.dotWideCosted ws xs count base init64).Within κ
      (Acorn.Cslu.csluFoldWork κ count (κ .readoutDot)) := by
  unfold Acorn.Cslu.dotWideCosted
  exact csluFoldNat_within count init64 _ κ (κ .readoutDot)
    (fun _ _ => CostedWith.op_within .readoutDot _ κ)

private theorem csluRecForward_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (rec : Acorn.Cslu.RecState) (obs : Array Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recForwardCosted ops cfg rec obs).Within κ (Acorn.Cslu.recForwardWork κ cfg) := by
  unfold Acorn.Cslu.recForwardCosted Acorn.Cslu.recForwardWork
  dsimp only
  refine csluFoldNat_within cfg.memUnits _ _ κ _ fun _ _ => ?_
  apply csluBind_within
  · unfold Acorn.Cslu.recForwardUnitCosted
    dsimp only
    exact csluBind_within
      (csluFoldNat_within cfg.sparseFanIn _ _ κ (κ .sparseForward)
        (fun _ _ => CostedWith.op_within .sparseForward _ κ))
      (CostedWith.op_within .sparseForward _ κ)
  · exact CostedWith.op_within .sparseForward _ κ

private theorem csluForwardBank_within {w : Acorn.Wire.WireInterface} (ops : Acorn.Cslu.CsluOps)
    (state : Acorn.Cslu.CsluState w) (obs hNext : Array Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.forwardBankCsluCosted ops state obs hNext).Within κ
      (Acorn.Cslu.forwardBankCsluWork κ state.cfg) := by
  unfold Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.forwardBankCsluWork
  dsimp only
  refine csluFoldNat_within state.cfg.baseCfg.bankSize _ _ κ _ fun _ _ => ?_
  apply csluBind_within
  · refine CostedWith.ite_within
      (fun _ => by
        unfold Acorn.Cslu.forwardPool0UnitCosted
        dsimp only
        apply CostedWith.Within.mono
        · exact csluBind_within
            (csluFoldNat_within (state.cfg.baseCfg.fanIn / 2) _ _ κ (κ .sparseForward)
              (fun _ _ => CostedWith.op_within .sparseForward _ κ))
            (CostedWith.op_within .sparseForward _ κ)
        · exact Nat.le_max_left _ _)
      (fun _ => by
        unfold Acorn.Cslu.forwardPool1UnitCosted
        dsimp only
        apply CostedWith.Within.mono
        · exact csluBind_within
            (csluDotWide_within state.cross.gateWMem hNext state.cfg.memUnits _ _ κ)
            (CostedWith.op_within .sparseForward _ κ)
        · exact Nat.le_max_right _ _)
  · exact CostedWith.op_within .sparseForward _ κ

private theorem csluEvalQValues_within {w : Acorn.Wire.WireInterface} (ops : Acorn.Cslu.CsluOps)
    (state : Acorn.Cslu.CsluState w) (obs feats hNext : Array Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.evalQValuesCsluCosted ops state obs feats hNext).Within κ
      (Acorn.Cslu.evalQValuesCsluWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.evalQValuesCsluWork
  dsimp only
  refine csluFoldNat_within w.iface.maxActions.word.toNat _ _ κ _ fun _ _ => ?_
  apply CostedWith.Within.mono
  · apply csluBind_within (csluDotWide_within state.head.wLin obs state.cfg.baseCfg.obsDim _ _ κ)
    apply csluBind_within (csluDotWide_within state.head.wNl feats state.cfg.baseCfg.bankSize _ _ κ)
    apply csluBind_within (csluDotWide_within state.memHead.wMem hNext state.cfg.memUnits _ _ κ)
    exact CostedWith.op_within .readoutDot _ κ
  · omega

private theorem csluSelectActionRaw_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (bCfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (rng : Acorn.Rng.Xoshiro256)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.selectActionRawCosted ops bCfg qVals mask rng).Within κ
      (Acorn.Cslu.csluSelectActionRawWork κ w.iface.maxActions.word.toNat) := by
  unfold Acorn.R2A2Cap.selectActionRawCosted Acorn.Cslu.csluSelectActionRawWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within (csluFirstLegal_within mask κ)
    apply csluBind_within
      (csluFoldNat_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
        (fun _ _ => CostedWith.op_within .actionSelect _ κ))
    apply csluBind_within
      (csluFoldNat_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
        (fun _ _ => CostedWith.op_within .actionSelect _ κ))
    exact CostedWith.op_within .actionSelect _ κ
  · omega

private theorem csluUpdateBlockBetas_within (ops : R2A2CapOps) (bCfg : Acorn.R2A2Cap.Config)
    (block : Block) (count base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.updateBlockBetasCosted ops bCfg block count base td xs betas hs vs).Within κ
      (Acorn.Cslu.csluUpdateBlockBetasWork κ count) := by
  unfold Acorn.R2A2Cap.updateBlockBetasCosted Acorn.Cslu.csluUpdateBlockBetasWork
  apply CostedWith.Within.mono
  · apply csluBind_within
      (csluFoldNat_within count _ _ κ (κ .metaBeta) (fun _ _ => CostedWith.op_within .metaBeta _ κ))
    refine CostedWith.ite_within (bound := Acorn.Cslu.csluFoldWork κ count (κ .metaBeta) + κ .scalarOp)
      (fun _ => csluBind_within
        (csluFoldNat_within count _ _ κ (κ .metaBeta) (fun _ _ => CostedWith.op_within .metaBeta _ κ))
        (CostedWith.op_within .scalarOp _ κ))
      (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
  · omega

private theorem csluComputeJPrev_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (wMem oldWNl gateWMem prevP prevQ : Array Binary32) (pa : Nat)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.computeJPrevCosted ops cfg wMem oldWNl gateWMem prevP prevQ pa).Within κ
      (Acorn.Cslu.computeJPrevWork κ cfg) := by
  unfold Acorn.Cslu.computeJPrevCosted Acorn.Cslu.computeJPrevWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
    · exact csluFoldNat_within cfg.memUnits _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ)
    · apply csluBind_within
      · refine csluFoldNat_within (cfg.baseCfg.bankSize / 2) _ _ κ
          (max (κ .scalarOp) (Acorn.Cslu.csluFoldWork κ cfg.memUnits (κ .sparseBackprop)))
          fun _ _ => CostedWith.ite_within
            (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _))
            (fun _ => (csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
              (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)).mono (Nat.le_max_right _ _))
      · exact csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
          (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
  · omega

private theorem csluProposerUpdateLearn_within (ops : Acorn.Cslu.CsluOps)
    (pOps : Acorn.Cslu.ProposerOps) (cfg : Acorn.Cslu.Config) (prop : Acorn.Cslu.ProposerState)
    (pa : Nat) (td : Binary32) (prevObs : Array Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.proposerUpdateLearnCosted ops pOps cfg prop pa td prevObs).Within κ
      (Acorn.Cslu.proposerUpdateLearnWork κ cfg) := by
  unfold Acorn.Cslu.proposerUpdateLearnCosted Acorn.Cslu.proposerUpdateLearnWork
  exact csluBind_within
    (csluFoldNat_within cfg.baseCfg.obsDim _ _ κ (κ .utilUpdate)
      (fun _ _ => CostedWith.op_within .utilUpdate _ κ))
    (CostedWith.op_within .utilUpdate _ κ)

private theorem csluUpdateReadout_within {actCount : Nat} (ops : Acorn.Cslu.CsluOps)
    (cfg : Acorn.Cslu.Config) (hd : ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord actCount) (td : Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.updateReadoutCsluCosted ops cfg hd mh pr td).Within κ
      (Acorn.Cslu.updateReadoutCsluWork κ cfg) := by
  unfold Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.updateReadoutCsluWork
    Acorn.R2A2Cap.updateWeightSliceCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within (csluUpdateBlockBetas_within _ _ .linear _ _ _ _ _ _ _ κ)
    apply csluBind_within (csluUpdateBlockBetas_within _ _ .nonlinear _ _ _ _ _ _ _ κ)
    apply csluBind_within (csluUpdateBlockBetas_within _ _ .linear _ _ _ _ _ _ _ κ)
    apply csluBind_within
      (csluFoldNat_within cfg.baseCfg.obsDim _ _ κ (κ .weightUpdate)
        (fun _ _ => CostedWith.op_within .weightUpdate _ κ))
    apply csluBind_within
      (csluFoldNat_within cfg.baseCfg.bankSize _ _ κ (κ .weightUpdate)
        (fun _ _ => CostedWith.op_within .weightUpdate _ κ))
    apply csluBind_within
      (csluFoldNat_within cfg.memUnits _ _ κ (κ .weightUpdate)
        (fun _ _ => CostedWith.op_within .weightUpdate _ κ))
    exact CostedWith.op_within .weightUpdate _ κ
  · omega

private theorem csluUpdateBankBackprop_within {actCount : Nat} (ops : Acorn.Cslu.CsluOps)
    (cfg : Acorn.Cslu.Config) (sp : SparseParams) (cr : Acorn.Cslu.CrossExtra)
    (oldWNl : Array Binary32) (pr : Acorn.Cslu.CsluPrevRecord actCount) (td : Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.updateBankBackpropCosted ops cfg sp cr oldWNl pr td).Within κ
      (Acorn.Cslu.updateBankBackpropWork κ cfg) := by
  unfold Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.updateBankBackpropWork
  dsimp only
  refine csluFoldNat_within cfg.baseCfg.bankSize _ _ κ _ fun _ _ => ?_
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _))
    (fun _ =>
      (CostedWith.ite_within
        (fun _ => by
          unfold Acorn.Cslu.updatePool1BackpropCosted
          dsimp only
          apply CostedWith.Within.mono
          · exact csluBind_within
              (csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
                (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
              (CostedWith.op_within .sparseBackprop _ κ)
          · exact Nat.le_max_left _ _)
        (fun _ => by
          apply CostedWith.Within.mono
          · apply csluBind_within
            · unfold Acorn.Cslu.updatePool0BackpropCosted
              dsimp only
              exact csluBind_within
                (csluFoldNat_within (cfg.baseCfg.fanIn / 2) _ _ κ (κ .sparseBackprop)
                  (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
                (CostedWith.op_within .sparseBackprop _ κ)
            · exact CostedWith.op_within .sparseBackprop _ κ
          · exact Nat.le_max_right _ _)).mono (Nat.le_max_right _ _))

private theorem csluL2ProjectMatrix_within (ops : Acorn.Cslu.CsluOps) (rows cols : Nat)
    (maxNorm : Binary32) (wArr : Array Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.l2ProjectMatrixCosted ops rows cols maxNorm wArr).Within κ
      (Acorn.Cslu.l2ProjectMatrixWork κ rows cols) := by
  unfold Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.l2ProjectMatrixWork Acorn.Cslu.l2ProjectRowCosted
  dsimp only
  refine csluFoldNat_within rows _ _ κ _ fun _ _ => ?_
  exact csluBind_within
    (csluFoldNat_within cols _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    (CostedWith.ite_within
      (fun _ => (csluFoldNat_within cols _ _ κ (κ .sparseBackprop)
        (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)).mono (Nat.le_max_left _ _))
      (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_right _ _)))

private theorem csluRecLearnCore_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recLearnCoreCosted ops cfg rec jPrev td).Within κ
      (Acorn.Cslu.recLearnCoreWork κ cfg) := by
  unfold Acorn.Cslu.recLearnCoreCosted Acorn.Cslu.recLearnBiasVecCosted
    Acorn.Cslu.recLearnMatCosted Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.recLearnCoreWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within (csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluFoldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
    apply csluBind_within (csluL2ProjectMatrix_within ops cfg.memUnits cfg.sparseFanIn _ _ κ)
    apply csluBind_within (csluL2ProjectMatrix_within ops cfg.memUnits cfg.sparseFanIn _ _ κ)
    exact CostedWith.op_within .sparseBackprop _ κ
  · omega

private theorem csluRecLearn_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recLearnCosted ops cfg rec jPrev td).Within κ (Acorn.Cslu.recLearnWork κ cfg) := by
  unfold Acorn.Cslu.recLearnCosted Acorn.Cslu.anyNonZeroCosted Acorn.Cslu.recLearnWork
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
    (fun _ => csluBind_within
      (csluFoldNat_within cfg.memUnits _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ))
      (CostedWith.ite_within
        (fun _ => (csluRecLearnCore_within ops cfg rec jPrev td κ).mono (Nat.le_max_left _ _))
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_right _ _))))

private theorem csluLearnFromPrev_within {w : Acorn.Wire.WireInterface} (ops : Acorn.Cslu.CsluOps)
    (pOps : Acorn.Cslu.ProposerOps) (state : Acorn.Cslu.CsluState w)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat)
    (rewNorm qAct : Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.learnFromPrevCsluCosted ops pOps state pr rewNorm qAct).Within κ
      (Acorn.Cslu.learnFromPrevCsluWork κ state.cfg) := by
  unfold Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.learnFromPrevCsluWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within (csluComputeJPrev_within ops state.cfg _ _ _ _ _ _ κ)
    apply csluBind_within (csluProposerUpdateLearn_within ops pOps state.cfg _ _ _ _ κ)
    apply csluBind_within (csluUpdateReadout_within ops state.cfg state.head state.memHead pr _ κ)
    apply csluBind_within (csluUpdateBankBackprop_within ops state.cfg _ _ _ pr _ κ)
    apply csluBind_within (csluRecLearn_within ops state.cfg _ _ _ κ)
    exact CostedWith.op_within .scalarOp _ κ
  · omega

private theorem csluFindBankPoolVictim_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (actCount uStart count : Nat) (betaNl : Array Binary32) (stats : UnitStats)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.findBankPoolVictimCosted ops cfg actCount uStart count betaNl stats).Within κ
      (Acorn.Cslu.findBankPoolVictimWork κ count actCount) := by
  unfold Acorn.Cslu.findBankPoolVictimCosted Acorn.Cslu.findBankPoolVictimWork
  dsimp only
  have hSz : ∀ (rem i : Nat) (acc : Array Binary32 × Array Binary32),
      let r := (Acorn.R2A2Cap.foldNatRecCosted rem i acc fun (mA, pU) idx =>
        CostedWith.bind
          (Acorn.R2A2Cap.foldNatCosted actCount Binary32.zero fun s a =>
            CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim
              (Acorn.Cslu.admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * cfg.baseCfg.bankSize + (uStart + idx)))))))
          fun sumA =>
            CostedWith.op .gtVictim
              (mA.push (Acorn.Cslu.admitNonneg32 (sumA.div (Binary32.ofUInt64 (max 1 actCount).toUInt64))),
                pU.push (getB32 stats.rankUtil (uStart + idx)))).val
      r.1.size = acc.1.size + rem ∧ r.2.size = acc.2.size + rem := by
    intro rem
    induction rem with
    | zero =>
      intro i acc
      unfold Acorn.R2A2Cap.foldNatRecCosted
      simp only [CostedWith.op_val, Nat.add_zero, and_self]
    | succ rem ih =>
      intro i acc
      unfold Acorn.R2A2Cap.foldNatRecCosted
      dsimp only
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      have hNext := ih (i + 1)
        (acc.1.push (Acorn.Cslu.admitNonneg32 ((Acorn.R2A2Cap.foldNatCosted actCount Binary32.zero fun s a =>
            CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim
              (Acorn.Cslu.admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * cfg.baseCfg.bankSize + (uStart + i))))))).val.div
          (Binary32.ofUInt64 (max 1 actCount).toUInt64))),
          acc.2.push (getB32 stats.rankUtil (uStart + i)))
      dsimp only at hNext
      rw [Array.size_push, Array.size_push] at hNext
      omega
  obtain ⟨hSz1, hSz2⟩ := hSz count 0 (Array.mkEmpty count, Array.mkEmpty count)
  dsimp only at hSz1 hSz2
  have hE : (Array.mkEmpty (α := Binary32) count).size = 0 := rfl
  rw [hE, Nat.zero_add] at hSz1 hSz2
  apply CostedWith.Within.mono
  · apply csluBind_within
    · refine csluFoldNat_within count _ _ κ
        (Acorn.Cslu.csluFoldWork κ actCount (κ .gtVictim) + κ .gtVictim) fun _ _ => ?_
      exact csluBind_within
        (csluFoldNat_within actCount _ _ κ (κ .gtVictim) (fun _ _ => CostedWith.op_within .gtVictim _ κ))
        (CostedWith.op_within .gtVictim _ κ)
    · apply csluBind_within (CostedWith.arrayToList_within _ κ)
      apply csluBind_within (csluMedian32_within (Acorn.Cslu.r2a2OpsFor ops cfg) _ κ)
      apply csluBind_within (CostedWith.arrayToList_within _ κ)
      apply csluBind_within (csluMedian32_within (Acorn.Cslu.r2a2OpsFor ops cfg) _ κ)
      apply csluBind_within
        (csluFoldNat_within count _ _ κ (κ .gtVictim) (fun _ _ => CostedWith.op_within .gtVictim _ κ))
      exact CostedWith.op_within .scalarOp _ κ
  · dsimp only [CostSite.visit]
    have hS1 : (Acorn.R2A2Cap.foldNatCosted count (Array.mkEmpty count, Array.mkEmpty count)
      fun (mA, pU) idx =>
        CostedWith.bind
          (Acorn.R2A2Cap.foldNatCosted actCount Binary32.zero fun s a =>
            CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim
              (Acorn.Cslu.admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * cfg.baseCfg.bankSize + (uStart + idx)))))))
          fun sumA =>
            CostedWith.op .gtVictim
              (mA.push (Acorn.Cslu.admitNonneg32 (sumA.div (Binary32.ofUInt64 (max 1 actCount).toUInt64))),
                pU.push (getB32 stats.rankUtil (uStart + idx)))).val.1.size = count := hSz1
    have hS2 : (Acorn.R2A2Cap.foldNatCosted count (Array.mkEmpty count, Array.mkEmpty count)
      fun (mA, pU) idx =>
        CostedWith.bind
          (Acorn.R2A2Cap.foldNatCosted actCount Binary32.zero fun s a =>
            CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim
              (Acorn.Cslu.admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * cfg.baseCfg.bankSize + (uStart + idx)))))))
          fun sumA =>
            CostedWith.op .gtVictim
              (mA.push (Acorn.Cslu.admitNonneg32 (sumA.div (Binary32.ofUInt64 (max 1 actCount).toUInt64))),
                pU.push (getB32 stats.rankUtil (uStart + idx)))).val.2.size = count := hSz2
    rw [CostedWith.arrayToList_val, Array.length_toList, CostedWith.arrayToList_val,
      Array.length_toList, hS1, hS2]
    omega

private theorem csluReplaceGtHead_within (ops : R2A2CapOps) (bCfg : Acorn.R2A2Cap.Config)
    (actCount u : Nat) (fm : Binary32) (hd : ReadoutParams) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.replaceGtHeadCosted ops bCfg actCount u fm hd).Within κ
      (Acorn.Cslu.replaceGtHeadWork κ actCount) := by
  unfold Acorn.R2A2Cap.replaceGtHeadCosted Acorn.Cslu.replaceGtHeadWork
  dsimp only
  exact csluBind_within
    (csluFoldNat_within actCount _ _ κ (κ .gtReplace)
      (fun _ _ => CostedWith.op_within .gtReplace _ κ))
    (CostedWith.op_within .gtReplace _ κ)

private theorem csluResetPool1Unit_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (actCount u : Nat) (urRng : Acorn.Rng.Xoshiro256) (hd : ReadoutParams)
    (sp : SparseParams) (cr : Acorn.Cslu.CrossExtra) (prop : Acorn.Cslu.ProposerState)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.resetPool1UnitCosted ops cfg actCount u urRng hd sp cr prop).Within κ
      (Acorn.Cslu.resetPool1UnitWork κ cfg actCount) := by
  unfold Acorn.Cslu.resetPool1UnitCosted Acorn.Cslu.resetPool1UnitWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
      (csluFoldNat_within actCount _ _ κ (κ .gtReplace)
        (fun _ _ => CostedWith.op_within .gtReplace _ κ))
    apply csluBind_within
      (csluFoldNat_within actCount _ _ κ (κ .gtReplace)
        (fun _ _ => CostedWith.op_within .gtReplace _ κ))
    apply csluBind_within
      (csluFoldNat_within cfg.memUnits _ _ κ (κ .gtReplace)
        (fun _ _ => by split <;> exact CostedWith.op_within .gtReplace _ κ))
    exact CostedWith.op_within .gtReplace _ κ
  · omega

private theorem csluReplaceGtSparse_within (ops : R2A2CapOps) (bCfg : Acorn.R2A2Cap.Config)
    (u : Nat) (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.R2A2Cap.replaceGtSparseCosted ops bCfg u sp rng).Within κ
      (Acorn.Cslu.replaceGtSparseWork κ bCfg) := by
  unfold Acorn.R2A2Cap.replaceGtSparseCosted Acorn.Cslu.replaceGtSparseWork
  dsimp only
  exact csluBind_within
    (csluFoldNat_within (bCfg.fanIn / 2) _ _ κ (κ .gtReplace)
      (fun _ _ => CostedWith.op_within .gtReplace _ κ))
    (CostedWith.op_within .gtReplace _ κ)

private theorem csluRunBankGtPool_within {w : Acorn.Wire.WireInterface} (ops : Acorn.Cslu.CsluOps)
    (state : Acorn.Cslu.CsluState w) (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.runBankGtPoolCosted ops state uStart count accrual isCross).Within κ
      (Acorn.Cslu.runBankGtPoolWork κ state.cfg count w.iface.maxActions.word.toNat) := by
  unfold Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.runBankGtPoolWork
  dsimp only
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
    (fun _ => ?_)
  apply CostedWith.Within.mono
  · apply csluBind_within
      (csluFindBankPoolVictim_within ops state.cfg w.iface.maxActions.word.toNat uStart count _ _ κ)
    cases (Acorn.Cslu.findBankPoolVictimCosted ops state.cfg w.iface.maxActions.word.toNat uStart count
        state.head.betaNl state.stats).val with
    | none =>
      exact (CostedWith.op_within .scalarOp _ κ).mono (by
        show κ .scalarOp ≤ Acorn.Cslu.replaceGtHeadWork κ w.iface.maxActions.word.toNat +
          max (Acorn.Cslu.resetPool1UnitWork κ state.cfg w.iface.maxActions.word.toNat)
            (Acorn.Cslu.replaceGtSparseWork κ state.cfg.baseCfg + κ .gtReplace) +
          κ .gtReplace + κ .scalarOp; omega)
    | some u =>
      apply CostedWith.Within.mono
      · apply csluBind_within
          (csluReplaceGtHead_within _ state.cfg.baseCfg w.iface.maxActions.word.toNat u _ _ κ)
        apply csluBind_within
          (CostedWith.ite_within
            (fun _ => (csluResetPool1Unit_within ops state.cfg w.iface.maxActions.word.toNat u _ _ _ _ _ κ).mono
              (Nat.le_max_left _ _))
            (fun _ => by
              apply CostedWith.Within.mono
              · exact csluBind_within
                  (csluReplaceGtSparse_within _ state.cfg.baseCfg u _ _ κ)
                  (CostedWith.op_within .gtReplace _ κ)
              · exact Nat.le_max_right _ _))
        exact CostedWith.op_within .gtReplace _ κ
      · omega
  · omega

private theorem csluProposerTopMissing_within (prop : Acorn.Cslu.ProposerState)
    (existing : Array Nat) (base count : Nat) (minScore : Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.proposerTopMissingCosted prop existing base count minScore).Within κ
      (Acorn.Cslu.proposerTopMissingWork κ count) := by
  unfold Acorn.Cslu.proposerTopMissingCosted Acorn.Cslu.proposerTopMissingWork
    Acorn.Cslu.containsInSliceCosted
  dsimp only
  have hLe : min 16 prop.scores.topChans.size ≤ 16 := Nat.min_le_left _ _
  refine (csluFoldNat_within (min 16 prop.scores.topChans.size) _ _ κ
    (max (κ .read) (Acorn.Cslu.csluFoldWork κ count (κ .read) + κ .compare)) fun picked? _ => ?_).mono ?_
  · cases picked? with
    | some _ => exact (CostedWith.op_within .read _ κ).mono (Nat.le_max_left _ _)
    | none =>
      refine CostedWith.ite_within
        (fun _ => (CostedWith.op_within .compare _ κ).mono
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)))
        (fun _ => by
          apply CostedWith.Within.mono
          · exact csluBind_within
              (csluFoldNat_within count _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ))
              (CostedWith.op_within .compare _ κ)
          · exact Nat.le_max_right _ _)
  · unfold Acorn.Cslu.csluFoldWork
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hLe) _

private theorem csluProposerRefreshScores_within (pOps : Acorn.Cslu.ProposerOps)
    (cfg : Acorn.Cslu.Config) (actCount : Nat) (wLin : Array Binary32)
    (prop : Acorn.Cslu.ProposerState) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.proposerRefreshScoresCosted pOps cfg actCount wLin prop).Within κ
      (Acorn.Cslu.proposerRefreshScoresWork κ cfg actCount) := by
  unfold Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.proposerRefreshScoresWork
    Acorn.Cslu.computeMaxLinCosted Acorn.Cslu.insertTopKCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
    · refine csluFoldNat_within cfg.baseCfg.obsDim _ _ κ
        (Acorn.Cslu.csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate) fun _ _ => ?_
      apply csluBind_within
      · exact csluFoldNat_within actCount _ _ κ (κ .utilUpdate)
          (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
      · exact CostedWith.op_within .utilUpdate _ κ
    · apply csluBind_within (csluReplicateArray_within _ _ κ)
      apply csluBind_within (csluReplicateArray_within _ _ κ)
      apply csluBind_within (csluReplicateArray_within _ _ κ)
      apply csluBind_within (csluReplicateArray_within _ _ κ)
      apply csluBind_within
      · refine csluFoldNat_within cfg.baseCfg.obsDim _ _ κ
          (Acorn.Cslu.csluFoldWork κ actCount (κ .utilUpdate) +
            (Acorn.Cslu.csluFoldWork κ (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopChansK) (κ .compare) + κ .scalarOp) +
            (Acorn.Cslu.csluFoldWork κ (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) (κ .compare) + κ .scalarOp) +
            κ .utilUpdate) fun _ _ => ?_
        apply CostedWith.Within.mono
        · apply csluBind_within
          · exact csluFoldNat_within actCount _ _ κ (κ .utilUpdate)
              (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
          · apply csluBind_within
            · apply csluBind_within
              · exact csluFoldNat_within _ _ _ κ (κ .compare) (fun _ _ => CostedWith.op_within .compare _ κ)
              · exact CostedWith.op_within .scalarOp _ κ
            · apply csluBind_within
              · apply csluBind_within
                · exact csluFoldNat_within _ _ _ κ (κ .compare) (fun _ _ => CostedWith.op_within .compare _ κ)
                · exact CostedWith.op_within .scalarOp _ κ
              · exact CostedWith.op_within .utilUpdate _ κ
        · omega
      · apply csluBind_within
        · exact csluFoldNat_within (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) _ _ κ (κ .read)
            (fun _ _ => CostedWith.op_within .read _ κ)
        · exact CostedWith.op_within .utilUpdate _ κ
  · omega

private theorem csluRecSlotRewireBatch_within (pOps : Acorn.Cslu.ProposerOps)
    (cfg : Acorn.Cslu.Config) (stepCount : Nat) (rec : Acorn.Cslu.RecState)
    (prop : Acorn.Cslu.ProposerState) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recSlotRewireBatchCosted pOps cfg stepCount rec prop).Within κ
      (Acorn.Cslu.recSlotRewireBatchWork κ cfg) := by
  unfold Acorn.Cslu.recSlotRewireBatchCosted Acorn.Cslu.recSlotRewireBatchWork
    Acorn.Cslu.findRewireSlotCosted
  dsimp only
  refine csluFoldNat_within (min 4 cfg.memUnits) _ _ κ _ fun cur _ => ?_
  apply CostedWith.Within.mono
  · apply csluBind_within (csluProposerTopMissing_within prop cur.wiring.inIdx _ cfg.sparseFanIn _ κ)
    cases (Acorn.Cslu.proposerTopMissingCosted prop cur.wiring.inIdx _ cfg.sparseFanIn _).val with
    | none =>
      exact (CostedWith.op_within .scalarOp cur κ).mono
        (show κ .scalarOp ≤
          (Acorn.Cslu.csluFoldWork κ (min cfg.sparseFanIn cfg.adaptSlots) (κ .gtVictim) + κ .scalarOp) +
            max (κ .scalarOp) (κ .gtReplace) by
          have := Nat.le_max_left (κ .scalarOp) (κ .gtReplace); omega)
    | some _ =>
      dsimp only
      apply csluBind_within
      · apply csluBind_within
        · exact csluFoldNat_within (min cfg.sparseFanIn cfg.adaptSlots) _ _ κ (κ .gtVictim)
            (fun _ _ => CostedWith.op_within .gtVictim _ κ)
        · exact CostedWith.op_within .scalarOp _ κ
      · cases (CostedWith.bind
          (Acorn.R2A2Cap.foldNatCosted (min cfg.sparseFanIn cfg.adaptSlots)
            (none : Option (Nat × Int)) _) _).val with
        | none => exact (CostedWith.op_within .scalarOp cur κ).mono (Nat.le_max_left _ _)
        | some _ => exact (CostedWith.op_within .gtReplace _ κ).mono (Nat.le_max_right _ _)
  · omega

private theorem csluRecSlotAndCrossGt_within {w : Acorn.Wire.WireInterface}
    (pOps : Acorn.Cslu.ProposerOps) (state : Acorn.Cslu.CsluState w)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recSlotAndCrossGtStepCosted pOps state).Within κ
      (Acorn.Cslu.recSlotAndCrossGtWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.recSlotAndCrossGtWork
    Acorn.Cslu.updateSlotUtilitiesCosted Acorn.Cslu.crossBindPool1Costed
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
    · apply csluBind_within
      · exact csluFoldNat_within (state.cfg.memUnits * state.cfg.sparseFanIn) _ _ κ (κ .utilUpdate)
          (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
      · exact CostedWith.op_within .utilUpdate _ κ
    · refine CostedWith.ite_within
        (bound := Acorn.Cslu.proposerRefreshScoresWork κ state.cfg w.iface.maxActions.word.toNat +
          Acorn.Cslu.recSlotRewireBatchWork κ state.cfg +
          Acorn.Cslu.csluFoldWork κ (state.cfg.baseCfg.bankSize / 2) (κ .gtReplace) +
          κ .gtReplace + κ .scalarOp + κ .scalarOp + κ .scalarOp)
        (fun _ => by
          apply CostedWith.Within.mono
          · apply csluBind_within
            · exact csluProposerRefreshScores_within pOps state.cfg w.iface.maxActions.word.toNat _ _ κ
            · apply csluBind_within
              · refine CostedWith.ite_within
                  (bound := Acorn.Cslu.recSlotRewireBatchWork κ state.cfg + κ .scalarOp)
                  (fun _ => (csluRecSlotRewireBatch_within pOps state.cfg state.stepCount _ _ κ).mono
                    (Nat.le_add_right _ _))
                  (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
              · apply csluBind_within
                · refine CostedWith.ite_within
                    (bound := Acorn.Cslu.csluFoldWork κ (state.cfg.baseCfg.bankSize / 2) (κ .gtReplace) + κ .scalarOp)
                    (fun _ => CostedWith.ite_within
                      (fun _ => (csluFoldNat_within (state.cfg.baseCfg.bankSize / 2) _ _ κ (κ .gtReplace)
                        (fun _ _ => CostedWith.op_within .gtReplace _ κ)).mono (Nat.le_add_right _ _))
                      (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _)))
                    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
                · exact CostedWith.op_within .gtReplace _ κ
          · omega)
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
  · omega

private theorem csluUpdateRecUnitStats_within (cfg : Acorn.Cslu.Config) (actCount : Nat)
    (rec : Acorn.Cslu.RecState) (wMem wNl gateWMem : Array Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.updateRecUnitStatsCosted cfg actCount rec wMem wNl gateWMem).Within κ
      (Acorn.Cslu.updateRecUnitStatsWork κ cfg actCount) := by
  unfold Acorn.Cslu.updateRecUnitStatsCosted Acorn.Cslu.updateRecUnitStatsWork
    Acorn.Cslu.computeRecUnitOutWeightCosted
  dsimp only
  apply csluBind_within
  · refine csluFoldNat_within cfg.memUnits _ _ κ _ fun _ _ => ?_
    apply CostedWith.Within.mono
    · apply csluBind_within
      · apply csluBind_within
          (csluFoldNat_within actCount _ _ κ (κ .utilUpdate)
            (fun _ _ => CostedWith.op_within .utilUpdate _ κ))
        refine csluFoldNat_within (cfg.baseCfg.bankSize / 2) _ _ κ
          (Acorn.Cslu.csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate + κ .scalarOp)
          fun _ _ => ?_
        refine CostedWith.ite_within
          (fun _ => by
            apply CostedWith.Within.mono
            · exact csluBind_within
                (csluFoldNat_within actCount _ _ κ (κ .utilUpdate)
                  (fun _ _ => CostedWith.op_within .utilUpdate _ κ))
                (CostedWith.op_within .utilUpdate _ κ)
            · omega)
          (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
      · exact CostedWith.op_within .utilUpdate _ κ
    · omega
  · exact CostedWith.op_within .utilUpdate _ κ

private theorem csluFindDeadRecVictim_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (dyn : Acorn.Cslu.RecDyn) (parity : Nat) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.findDeadRecVictimCosted ops cfg dyn parity).Within κ
      (Acorn.Cslu.findDeadRecVictimWork κ cfg) := by
  unfold Acorn.Cslu.findDeadRecVictimCosted Acorn.Cslu.findDeadRecVictimWork
  dsimp only
  have hSz : ∀ (rem j : Nat) (a : Array Binary32 × Binary32),
      (Acorn.R2A2Cap.foldNatRecCosted rem j a fun (arr, pMax) i =>
        let next :=
          if (i % 2 == parity) = true then
            let u := Acorn.Cslu.admitNonneg32 (getB32 dyn.recUtil i)
            let pm := if pMax.less u = true then u else pMax
            (arr.push u, pm)
          else (arr, pMax)
        CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim next).val.1.size ≤
      a.1.size + rem := by
    intro rem
    induction rem with
    | zero =>
      intro j a; unfold Acorn.R2A2Cap.foldNatRecCosted
      simp only [CostedWith.op_val, Nat.add_zero]; exact Nat.le_refl _
    | succ rem ih =>
      intro j a; unfold Acorn.R2A2Cap.foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      refine Nat.le_trans (ih (j + 1) _) ?_
      dsimp only; split
      · simp only [Array.size_push]; omega
      · dsimp only; omega
  have hPoolSz := hSz cfg.memUnits 0 (Array.mkEmpty (cfg.memUnits / 2), Binary32.zero)
  have hE : (Array.mkEmpty (α := Binary32) (cfg.memUnits / 2)).size = 0 := rfl
  rw [hE, Nat.zero_add] at hPoolSz
  apply CostedWith.Within.mono
  · apply csluBind_within
      (csluFoldNat_within cfg.memUnits _ _ κ (κ .gtVictim)
        (fun _ _ => CostedWith.op_within .gtVictim _ κ))
    apply csluBind_within (CostedWith.arrayToList_within _ κ)
    apply csluBind_within (csluMedian32_within (Acorn.Cslu.r2a2OpsFor ops cfg) _ κ)
    apply csluBind_within
      (csluFoldNat_within cfg.memUnits _ _ κ (κ .gtVictim)
        (fun _ _ => CostedWith.op_within .gtVictim _ κ))
    exact CostedWith.op_within .scalarOp _ κ
  · have hPoolSz' : (Acorn.R2A2Cap.foldNatCosted cfg.memUnits
        (Array.mkEmpty (cfg.memUnits / 2), Binary32.zero) fun (arr, pMax) i =>
          let next :=
            if (i % 2 == parity) = true then
              let u := Acorn.Cslu.admitNonneg32 (getB32 dyn.recUtil i)
              let pm := if pMax.less u = true then u else pMax
              (arr.push u, pm)
            else (arr, pMax)
          CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim next).val.1.size ≤ cfg.memUnits := hPoolSz
    have hToList := Library.control_mono .toList (visit := κ .visit) hPoolSz'
    have hLenLe : (CostedWith.arrayToList (σ := Acorn.Cslu.CsluSite)
        (Acorn.R2A2Cap.foldNatCosted cfg.memUnits
          (Array.mkEmpty (cfg.memUnits / 2), Binary32.zero) fun (arr, pMax) i =>
            let next :=
              if (i % 2 == parity) = true then
                let u := Acorn.Cslu.admitNonneg32 (getB32 dyn.recUtil i)
                let pm := if pMax.less u = true then u else pMax
                (arr.push u, pm)
              else (arr, pMax)
            CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtVictim next).val.1).val.length ≤
        cfg.memUnits := by
      rw [CostedWith.arrayToList_val, Array.length_toList]; exact hPoolSz'
    have hMed := csluMedianWork_mono' κ hLenLe
    dsimp only [CostSite.visit]
    have hA : Acorn.Cslu.csluFoldWork κ cfg.memUnits (κ .gtVictim) +
        (Library.toList.control (κ .visit) _ +
          (Acorn.Cslu.csluMedianWork κ _ +
            (Acorn.Cslu.csluFoldWork κ cfg.memUnits (κ .gtVictim) + κ .scalarOp))) ≤
        Acorn.Cslu.csluFoldWork κ cfg.memUnits (κ .gtVictim) +
          (Library.toList.control (κ .visit) cfg.memUnits +
            (Acorn.Cslu.csluMedianWork κ cfg.memUnits +
              (Acorn.Cslu.csluFoldWork κ cfg.memUnits (κ .gtVictim) + κ .scalarOp))) :=
      Nat.add_le_add_left (Nat.add_le_add hToList (Nat.add_le_add hMed (Nat.le_refl _))) _
    exact Nat.le_trans hA (by omega)

private theorem csluRecResetUnit_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (actCount victim : Nat) (baseSeed : UInt64) (wBias : Array Binary32)
    (memHd : Acorn.Cslu.MemReadout) (rec : Acorn.Cslu.RecState) (prop : Acorn.Cslu.ProposerState)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recResetUnitCosted ops cfg actCount victim baseSeed wBias memHd rec prop).Within κ
      (Acorn.Cslu.recResetUnitWork κ cfg actCount) := by
  unfold Acorn.Cslu.recResetUnitCosted Acorn.Cslu.recResetUnitWork
    Acorn.Cslu.resetRecUnitReadoutCosted Acorn.Cslu.resetRecUnitWeightsCosted
    Acorn.Cslu.reloadRecAdaptSlotsCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
    · apply csluBind_within
        (csluFoldNat_within actCount _ _ κ (κ .gtReplace)
          (fun _ _ => CostedWith.op_within .gtReplace _ κ))
      refine CostedWith.ite_within
        (bound := Acorn.Cslu.csluFoldWork κ actCount (κ .gtReplace) +
          Acorn.Cslu.csluFoldWork κ actCount (κ .gtReplace) + κ .gtReplace + κ .scalarOp)
        (fun _ => by
          apply CostedWith.Within.mono
          · apply csluBind_within
              (csluFoldNat_within actCount _ _ κ (κ .gtReplace)
                (fun _ _ => CostedWith.op_within .gtReplace _ κ))
            apply csluBind_within
              (csluFoldNat_within actCount _ _ κ (κ .gtReplace)
                (fun _ _ => CostedWith.op_within .gtReplace _ κ))
            exact CostedWith.op_within .gtReplace _ κ
          · omega)
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
    · apply csluBind_within
      · exact csluBind_within
          (csluFoldNat_within cfg.sparseFanIn _ _ κ (κ .gtReplace)
            (fun _ _ => CostedWith.op_within .gtReplace _ κ))
          (CostedWith.op_within .gtReplace _ κ)
      · apply csluBind_within
        · apply csluBind_within
          · refine csluFoldNat_within (min cfg.sparseFanIn cfg.adaptSlots) _ _ κ
              (Acorn.Cslu.proposerTopMissingWork κ cfg.sparseFanIn +
                max (κ .scalarOp) (κ .gtReplace)) fun arr _ => ?_
            apply csluBind_within
              (csluProposerTopMissing_within prop arr _ cfg.sparseFanIn _ κ)
            cases (Acorn.Cslu.proposerTopMissingCosted prop arr _ cfg.sparseFanIn _).val with
            | none => exact (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _)
            | some _ => exact (CostedWith.op_within .gtReplace _ κ).mono (Nat.le_max_right _ _)
          · exact CostedWith.op_within .gtReplace _ κ
        · exact CostedWith.op_within .gtReplace _ κ
  · omega

private theorem csluRecUnitGt_within {w : Acorn.Wire.WireInterface} (ops : Acorn.Cslu.CsluOps)
    (state : Acorn.Cslu.CsluState w) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recUnitGtStepCosted ops state).Within κ
      (Acorn.Cslu.recUnitGtWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.recUnitGtWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
      (csluUpdateRecUnitStats_within state.cfg w.iface.maxActions.word.toNat state.mem _ _ _ κ)
    refine CostedWith.ite_within
      (bound := Acorn.Cslu.csluFoldWork κ 2
        (Acorn.Cslu.findDeadRecVictimWork κ state.cfg +
          max (κ .scalarOp) (Acorn.Cslu.recResetUnitWork κ state.cfg w.iface.maxActions.word.toNat)) +
        κ .gtReplace + κ .scalarOp)
      (fun _ => by
        apply CostedWith.Within.mono
        · apply csluBind_within
          · refine csluFoldNat_within 2 _ _ κ
              (Acorn.Cslu.findDeadRecVictimWork κ state.cfg +
                max (κ .scalarOp) (Acorn.Cslu.recResetUnitWork κ state.cfg w.iface.maxActions.word.toNat))
              fun acc parity => ?_
            apply csluBind_within (csluFindDeadRecVictim_within ops state.cfg acc.2.2.dyn parity κ)
            cases (Acorn.Cslu.findDeadRecVictimCosted ops state.cfg acc.2.2.dyn parity).val with
            | none => exact (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _)
            | some v =>
              exact (csluRecResetUnit_within ops state.cfg w.iface.maxActions.word.toNat v _ _ _ _ _ κ).mono
                (Nat.le_max_right _ _)
          · exact CostedWith.op_within .gtReplace _ κ
        · omega)
      (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
  · omega

private theorem csluRecAdvanceTraces_within (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (rec : Acorn.Cslu.RecState) (obs fwdG fwdV fwdHNext : Array Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.recAdvanceTracesCosted ops cfg rec obs fwdG fwdV fwdHNext).Within κ
      (Acorn.Cslu.recAdvanceTracesWork κ cfg) := by
  unfold Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.recAdvanceTracesWork
    Acorn.Cslu.recAdvanceUnitTracesCosted
  dsimp only
  exact csluBind_within
    (csluFoldNat_within cfg.memUnits _ _ κ _ fun _ _ =>
      csluBind_within
        (csluFoldNat_within cfg.sparseFanIn _ _ κ (κ .sparseBackprop)
          (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
        (CostedWith.op_within .sparseBackprop _ κ))
    (CostedWith.op_within .sparseBackprop _ κ)

private theorem csluPickGBcast_within (cfg : Acorn.Cslu.Config) (recUtil fwdG : Array Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.pickGBcastCosted cfg recUtil fwdG).Within κ (Acorn.Cslu.pickGBcastWork κ cfg) := by
  unfold Acorn.Cslu.pickGBcastCosted Acorn.Cslu.pickGBcastWork
  apply csluBind_within
    (csluFoldNat_within cfg.memUnits _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ))
  cases (Acorn.R2A2Cap.foldNatCosted cfg.memUnits (none : Option (Nat × Binary32)) _).val <;>
    exact CostedWith.op_within .scalarOp _ κ

private theorem csluProposerAdvanceTraces_within (ops : Acorn.Cslu.CsluOps)
    (cfg : Acorn.Cslu.Config) (prop : Acorn.Cslu.ProposerState) (obs : Array Binary32)
    (gBcast : Binary32) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.proposerAdvanceTracesCosted ops cfg prop obs gBcast).Within κ
      (Acorn.Cslu.proposerAdvanceTracesWork κ cfg) := by
  unfold Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.proposerAdvanceTracesWork
  dsimp only
  exact csluBind_within
    (csluFoldNat_within cfg.baseCfg.obsDim _ _ κ (κ .utilUpdate)
      (fun _ _ => CostedWith.op_within .utilUpdate _ κ))
    (CostedWith.op_within .utilUpdate _ κ)

private theorem csluUpdateBankUtilities_within (cfg : Acorn.Cslu.Config) (actCount : Nat)
    (wNl feats hCur : Array Binary32) (stats : UnitStats) (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.updateBankUtilitiesCsluCosted cfg actCount wNl feats hCur stats).Within κ
      (Acorn.Cslu.updateBankUtilitiesCsluWork κ cfg actCount) := by
  unfold Acorn.Cslu.updateBankUtilitiesCsluCosted Acorn.Cslu.updateBankUtilitiesCsluWork
  dsimp only
  apply CostedWith.Within.mono
  · apply csluBind_within
    · exact csluFoldNat_within cfg.memUnits _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ)
    · apply csluBind_within
      · refine csluFoldNat_within cfg.baseCfg.bankSize _ _ κ
          (Acorn.Cslu.csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate) fun _ _ => ?_
        apply csluBind_within
        · exact csluFoldNat_within actCount _ _ κ (κ .utilUpdate)
            (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
        · exact CostedWith.op_within .utilUpdate _ κ
      · exact CostedWith.op_within .utilUpdate _ κ
  · omega

private theorem csluStepCorePostLearn_within (ops : Acorn.Cslu.CsluOps)
    (pOps : Acorn.Cslu.ProposerOps) (w : Acorn.Wire.WireInterface)
    (st2 : Acorn.Cslu.CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (κ : CostsOf Acorn.Cslu.CsluSite) :
    (Acorn.Cslu.stepCorePostLearnCosted ops pOps w st2 obs fwdG fwdV fwdHNext
      feats pPre qPre action qAct).Within κ
      (Acorn.Cslu.stepCorePostLearnWork κ st2.cfg w.iface.maxActions.word.toNat) := by
  unfold Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.stepCorePostLearnWork
  dsimp only
  have hRunCfg : ∀ (s : Acorn.Cslu.CsluState w) uStart count acc isCross,
      (Acorn.Cslu.runBankGtPoolCosted ops s uStart count acc isCross).val.1.cfg = s.cfg := by
    intro s uStart count acc isCross
    unfold Acorn.Cslu.runBankGtPoolCosted
    dsimp only
    generalize (if s.cfg.baseCfg.maturity ≤ s.stepCount then
      ((Acorn.Cslu.admitNonneg32 acc).add
        (Acorn.Cslu.admitNonneg32 (s.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        Binary32.zero Binary32.one
      else Acorn.Cslu.admitNonneg32 acc) = acc1
    rw [CostedWith.ite_val]
    split
    · simp only [CostedWith.op_val]
    · rw [costedBind_val]
      cases (Acorn.Cslu.findBankPoolVictimCosted ops s.cfg w.iface.maxActions.word.toNat uStart count
        s.head.betaNl s.stats).val with
      | none => simp only [CostedWith.op_val]
      | some _ => simp only [costedBind_val, CostedWith.op_val]
  have hSlotCfg : ∀ (s : Acorn.Cslu.CsluState w),
      (Acorn.Cslu.recSlotAndCrossGtStepCosted pOps s).val.cfg = s.cfg := by
    intro s
    unfold Acorn.Cslu.recSlotAndCrossGtStepCosted
    simp only [costedBind_val, CostedWith.ite_val]
    split <;> simp only [CostedWith.op_val]
  let rec3 := (Acorn.Cslu.recAdvanceTracesCosted ops st2.cfg st2.mem obs fwdG fwdV fwdHNext).val
  let gBcast := (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  let prop3 := (Acorn.Cslu.proposerAdvanceTracesCosted ops st2.cfg st2.prop obs gBcast).val
  let stats3 := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
    st2.head.wNl feats rec3.dyn.hCur st2.stats).val
  let st3 : Acorn.Cslu.CsluState w :=
    { st2 with mem := rec3, prop := prop3, stats := stats3, stepCount := st2.stepCount + 1 }
  let p0 := (Acorn.Cslu.runBankGtPoolCosted ops st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val
  let st4 : Acorn.Cslu.CsluState w := { p0.1 with gtAccrualP0 := p0.2.1 }
  let p1 := (Acorn.Cslu.runBankGtPoolCosted ops st4 (st3.cfg.baseCfg.bankSize / 2)
    (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val
  let st5 : Acorn.Cslu.CsluState w := { p1.1 with gtAccrualP1 := p1.2.1 }
  let st6 := (Acorn.Cslu.recSlotAndCrossGtStepCosted pOps st5).val
  have hCfg4 : st4.cfg = st2.cfg := hRunCfg st3 0 _ _ false
  have hCfg5 : st5.cfg = st2.cfg := (hRunCfg st4 _ _ _ true).trans hCfg4
  have hCfg6 : st6.cfg = st2.cfg := (hSlotCfg st5).trans hCfg5
  apply CostedWith.Within.mono
  · apply csluBind_within (csluRecAdvanceTraces_within ops st2.cfg st2.mem obs fwdG fwdV fwdHNext κ)
    apply csluBind_within (csluPickGBcast_within st2.cfg _ fwdG κ)
    apply csluBind_within (csluProposerAdvanceTraces_within ops st2.cfg st2.prop obs _ κ)
    apply csluBind_within (csluUpdateBankUtilities_within st2.cfg _ _ feats _ st2.stats κ)
    apply csluBind_within
      (csluRunBankGtPool_within ops st3 0 (st2.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false κ)
    apply csluBind_within
      ((csluRunBankGtPool_within ops st4 (st2.cfg.baseCfg.bankSize / 2)
        (st2.cfg.baseCfg.bankSize - st2.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true κ).mono
        (by rw [hCfg4]; exact Nat.le_refl _))
    apply csluBind_within
      ((csluRecSlotAndCrossGt_within pOps st5 κ).mono (by rw [hCfg5]; exact Nat.le_refl _))
    apply csluBind_within
      ((csluRecUnitGt_within ops st6 κ).mono (by rw [hCfg6]; exact Nat.le_refl _))
    exact CostedWith.op_within .stepClose _ κ
  · dsimp only [st3]; omega

private theorem csluOr2Or3Bind_within {α β : Type} {first : CostedWith CsluOr2Or3Site α}
    {next : α → CostedWith CsluOr2Or3Site β} {κ : CostsOf CsluOr2Or3Site} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

@[expose] def csluOr2Or3StepWork (κ : CostsOf CsluOr2Or3Site) (w : Acorn.Wire.WireInterface) : Nat :=
  let κC : CostsOf Acorn.Cslu.CsluSite := fun s => κ (.cslu s)
  let κ2 : CostsOf Or2Site := fun s => κ (.or2 s)
  let κ3 : CostsOf Or3Site := fun s => κ (.or3 s)
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let b := basisDimFor w
  let ns := nStatesFor a
  let ne := nEdgesFor a
  let t := w.iface.maxTokens
  let sc := w.iface.maxScalars
  let cfgC := Acorn.Cslu.Config.forWire w
  5 * κC .scalarOp +
  Acorn.Cslu.csluEncodeObsWork κC cfgC.baseCfg t sc +
  Acorn.Cslu.recForwardWork κC cfgC +
  Acorn.Cslu.forwardBankCsluWork κC cfgC +
  Acorn.Cslu.evalQValuesCsluWork κC cfgC a +
  Acorn.Cslu.csluSelectActionRawWork κC a +
  2 * Acorn.Cslu.csluFirstLegalWork κC a +
  Acorn.Cslu.learnFromPrevCsluWork κC cfgC +
  Acorn.Cslu.stepCorePostLearnWork κC cfgC a +
  or2PreLearnWork κ2 a b s t +
  or2AddAllocQWork κ2 a (maxActiveFeatsFor s) +
  or2PostLearnWork κ2 s (maxActiveFeatsFor s) t +
  or3PrePlanWork κ3 a s ns ne t t +
  or3PostStepWork κ3 a +
  κ .stepClose

theorem CsluOr2Or3_polyWork (w : Acorn.Wire.WireInterface) (state : CsluOr2Or3State w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state) (κ : CostsOf CsluOr2Or3Site) :
    (csluOr2Or3StepCosted w state percept).Within κ (csluOr2Or3StepWork κ w) := by
  let κC : CostsOf Acorn.Cslu.CsluSite := fun s => κ (.cslu s)
  let κ2 : CostsOf Or2Site := fun s => κ (.or2 s)
  let κ3 : CostsOf Or3Site := fun s => κ (.or3 s)
  have hCfg : state.cslu.cfg = Acorn.Cslu.Config.forWire w := hWf.csluCfg
  have hOr2Pre := or2PreLearn_preserves_wf w state.or2 percept.obs hWf.or2Wf
  have hOr2W := Or2_polyWork w state.or2 percept.obs
    (csluForwardStageCosted w state.cslu percept.obs).val.qBase
    (csluOr2Or3ComputeRewCtx w state.cslu
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)).hasPrev
    (csluOr2Or3ComputeRewCtx w state.cslu
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)).prevAct
    (csluOr2Or3ComputeRewCtx w state.cslu
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)).rewNorm
    .zero hWf.or2Wf κ2
  unfold csluOr2Or3StepCosted csluOr2Or3StepWork
  apply CostedWith.Within.mono
  · apply csluOr2Or3Bind_within (CostedWith.op_within (.cslu .scalarOp) _ κ)
    apply csluOr2Or3Bind_within (CostedWith.op_within (.cslu .scalarOp) _ κ)
    apply csluOr2Or3Bind_within
    · unfold csluForwardStageCosted
      apply csluOr2Or3Bind_within
        (CostedWith.mapSite_within
          ((csluEncodeObs_within _ state.cslu.cfg.baseCfg percept.obs κC).mono
            (by rw [hCfg]; exact Nat.le_refl _)))
      apply csluOr2Or3Bind_within
        (CostedWith.mapSite_within
          ((csluRecForward_within _ state.cslu.cfg state.cslu.mem _ κC).mono
            (by rw [hCfg]; exact Nat.le_refl _)))
      apply csluOr2Or3Bind_within
        (CostedWith.mapSite_within
          ((csluForwardBank_within _ state.cslu _ _ κC).mono
            (by rw [hCfg]; exact Nat.le_refl _)))
      apply csluOr2Or3Bind_within
        (CostedWith.mapSite_within
          ((csluEvalQValues_within _ state.cslu _ _ _ κC).mono
            (by rw [hCfg]; exact Nat.le_refl _)))
      exact CostedWith.op_within (.cslu .scalarOp) _ κ
    · apply csluOr2Or3Bind_within (CostedWith.mapSite_within hOr2W.1)
      dsimp only
      simp only [CostedWith.mapSite_val]
      apply csluOr2Or3Bind_within (CostedWith.mapSite_within hOr2W.2.2.1)
      apply csluOr2Or3Bind_within
      · exact CostedWith.mapSite_within
          (Or3_polyWork w state.or3 _ _ _ _ _ _ _ percept.available 0 hWf.or3Wf
            hOr2Pre.1.prevWf.prevToksLe hOr2Pre.2.1.curToksLe κ3).1
      · apply csluOr2Or3Bind_within
        · unfold csluOr2Or3SelectStageCosted
          apply csluOr2Or3Bind_within
          · exact CostedWith.mapSite_within
              (csluSelectActionRaw_within _ state.cslu.cfg.baseCfg _ percept.available state.cslu.actRng κC)
          · dsimp only
            apply csluOr2Or3Bind_within
            · exact CostedWith.mapSite_within
                (CostedWith.ite_within
                  (fun _ => (CostedWith.pure_within _ κC).mono (Nat.zero_le _))
                  (fun _ => csluFirstLegal_within percept.available κC))
            · exact CostedWith.op_within (.cslu .scalarOp) _ κ
        · apply csluOr2Or3Bind_within
          · unfold csluOr2Or3LearnStageCosted
            cases hPrev : state.cslu.prev with
            | none =>
              apply CostedWith.Within.mono
                (b := Acorn.Cslu.learnFromPrevCsluWork κC (Acorn.Cslu.Config.forWire w) +
                  or2PostLearnWork κ2 (scalCountFor w) (maxActiveFeatsFor (scalCountFor w)) w.iface.maxTokens +
                  κC .scalarOp)
              · apply csluOr2Or3Bind_within
                · exact CostedWith.mapSite_within
                    ((Or2_polyWork w state.or2 percept.obs
                      (csluForwardStageCosted w state.cslu percept.obs).val.qBase
                      false 0 .zero .zero hWf.or2Wf κ2).2.2.2)
                · exact CostedWith.op_within (.cslu .scalarOp) _ κ
              · dsimp only [κC]; omega
            | some pr =>
              apply CostedWith.Within.mono
                (b := Acorn.Cslu.learnFromPrevCsluWork κC (Acorn.Cslu.Config.forWire w) +
                  or2PostLearnWork κ2 (scalCountFor w) (maxActiveFeatsFor (scalCountFor w)) w.iface.maxTokens +
                  κC .scalarOp)
              · apply csluOr2Or3Bind_within
                · exact CostedWith.mapSite_within
                    ((csluLearnFromPrev_within _ _ _ pr _ _ κC).mono
                      (by rw [hCfg]; exact Nat.le_refl _))
                · apply csluOr2Or3Bind_within
                  · exact CostedWith.mapSite_within
                      ((Or2_polyWork w state.or2 percept.obs
                        (csluForwardStageCosted w state.cslu percept.obs).val.qBase
                        true pr.base.action.val _ _ hWf.or2Wf κ2).2.2.2)
                  · exact CostedWith.op_within (.cslu .scalarOp) _ κ
              · dsimp only [κC]; omega
          · apply csluOr2Or3Bind_within
            · have hCfg2 : ∀ or2_1 or2Cur rew sel,
                  (csluOr2Or3LearnStageCosted w state.cslu or2_1 or2Cur rew sel).val.1.cfg =
                    Acorn.Cslu.Config.forWire w := by
                intro or2_1 or2Cur rew sel
                unfold csluOr2Or3LearnStageCosted
                cases state.cslu.prev with
                | none =>
                  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]
                  exact hCfg
                | some pr =>
                  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val,
                    CostedWith.op_val]
                  unfold Acorn.Cslu.learnFromPrevCsluCosted
                  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]
                  exact hCfg
              exact CostedWith.mapSite_within
                ((csluStepCorePostLearn_within _ _ w _ _ _ _ _ _ _ _ _ _ κC).mono
                  (by rw [hCfg2]; exact Nat.le_refl _))
            · simp only [CostedWith.mapSite_val]
              apply csluOr2Or3Bind_within
                (CostedWith.mapSite_within (or3PostStep_within w _ _ percept.available _ _ _ _ κ3))
              apply csluOr2Or3Bind_within
              · exact CostedWith.mapSite_within
                  (CostedWith.ite_within
                    (fun _ => (CostedWith.pure_within _ κC).mono (Nat.zero_le _))
                    (fun _ => csluFirstLegal_within percept.available κC))
              · exact CostedWith.op_within .stepClose _ κ
  · dsimp only [κC, κ2, κ3]
    omega

theorem csluOr2Or3StepCosted_wire_linear (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state) :
    (csluOr2Or3StepCosted w state percept).Within (fun _ => 1)
      (csluOr2Or3WireStepUnitWorkBound w) := by
  refine (CsluOr2Or3_polyWork w state percept hWf (fun _ => 1)).mono ?_
  have hCslu := Acorn.Cslu.csluStepWork_forWire_le w
  have hOr2 := Or2_polyWork_unit_linear w
  have hOr3 := Or3_polyWork_unit_linear w
  have hsLe : scalCountFor w ≤ w.iface.maxScalars := Nat.min_le_right _ _
  unfold csluOr2Or3StepWork csluOr2Or3WireStepUnitWorkBound
  unfold Acorn.Cslu.csluStepWork Acorn.Cslu.csluWireStepUnitWorkBound at hCslu
  dsimp only at hOr2 hOr3 ⊢
  omega

theorem csluOr2Or3WireStepUnitWorkBound_eq_wireEnvelope (w : Acorn.Wire.WireInterface) :
    csluOr2Or3WireStepUnitWorkBound w < 2 ^ 64 ∧
    csluOr2Or3WireStepUnitWorkBound w =
      (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat := by
  have hTok : w.iface.maxTokens ≤ Acorn.Wire.maxWireTokens := w.tokensBounded
  have hSc : w.iface.maxScalars ≤ Acorn.Wire.maxWireScalars := w.scalarsBounded
  have hAct : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
  have hFits : csluOr2Or3WireStepUnitWorkBound w < 2 ^ 64 := by
    unfold csluOr2Or3WireStepUnitWorkBound Acorn.Wire.maxWireTokens Acorn.Wire.maxWireScalars
      Acorn.Wire.maxWireActions at *
    omega
  refine ⟨hFits, ?_⟩
  rw [csluOr2Or3WireFactory_envelope_eq]
  change csluOr2Or3WireStepUnitWorkBound w =
    (UInt64.ofNat (csluOr2Or3WireStepUnitWorkBound w)).toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFits]

end Acorn.Or3
