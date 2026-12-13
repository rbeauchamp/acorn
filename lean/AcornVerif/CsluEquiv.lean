module

public import AcornPrimitives.CsluCodec
public import AcornVerif.CsluWellFormed
public import AcornVerif.R2A2CapEquiv

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

structure CsluStatsEquiv (st1 st2 : UnitStats) : Prop where
  fMeanEq : st1.fMean = st2.fMean
  fVarEq : st1.fVar = st2.fVar
  rankUtilEq : st1.rankUtil = st2.rankUtil
  unitAgeSize1 : st1.unitAge.size = r2a2CapBankSize
  unitAgeSize2 : st2.unitAge.size = r2a2CapBankSize
  unitAgeEq : ∀ (i : Nat), min 400 (st1.unitAge[i]?.getD 0) = min 400 (st2.unitAge[i]?.getD 0)

structure CsluRecEquiv (r1 r2 : RecState) : Prop where
  paramsEq : r1.params = r2.params
  tracesEq : r1.traces = r2.traces
  hCurEq : r1.dyn.hCur = r2.dyn.hCur
  hPrevEq : r1.dyn.hPrev = r2.dyn.hPrev
  hMeanEq : r1.dyn.hMean = r2.dyn.hMean
  hVarEq : r1.dyn.hVar = r2.dyn.hVar
  recUtilEq : r1.dyn.recUtil = r2.dyn.recUtil
  recAgeSize1 : r1.dyn.recAge.size = csluMemUnits
  recAgeSize2 : r2.dyn.recAge.size = csluMemUnits
  recAgeEq : ∀ (i : Nat), min 6000 (r1.dyn.recAge[i]?.getD 0) = min 6000 (r2.dyn.recAge[i]?.getD 0)
  inIdxEq : r1.wiring.inIdx = r2.wiring.inIdx
  slotUtilEq : r1.wiring.slotUtil = r2.wiring.slotUtil
  slotAgeSize1 : r1.wiring.slotAge.size = csluMemSlots
  slotAgeSize2 : r2.wiring.slotAge.size = csluMemSlots
  slotAgeEq : ∀ (i : Nat), min 512 (r1.wiring.slotAge[i]?.getD 0) = min 512 (r2.wiring.slotAge[i]?.getD 0)
  recResetCntEq : r1.wiring.recResetCnt = r2.wiring.recResetCnt

structure CsluStateEquiv (w : Acorn.Wire.WireInterface) (s1 s2 : WireState w) : Prop where
  cfg1 : s1.cfg = Config.forWire w
  cfg2 : s2.cfg = Config.forWire w
  baseSeedEq : s1.baseSeed = s2.baseSeed
  actRngEq : s1.actRng = s2.actRng
  stepCountEq : satStepCount s1.stepCount = satStepCount s2.stepCount
  gtP0Eq : s1.gtAccrualP0 = s2.gtAccrualP0
  gtP1Eq : s1.gtAccrualP1 = s2.gtAccrualP1
  sigmaREq : s1.sigmaR = s2.sigmaR
  sparseEq : s1.sparse = s2.sparse
  crossEq : s1.cross = s2.cross
  headEq : s1.head = s2.head
  memHeadEq : s1.memHead = s2.memHead
  statsEq : CsluStatsEquiv s1.stats s2.stats
  memEq : CsluRecEquiv s1.mem s2.mem
  propEq : s1.prop = s2.prop
  prevEq : s1.prev = s2.prev

theorem CsluStatsEquiv.trans {a b c : UnitStats} (h1 : CsluStatsEquiv a b) (h2 : CsluStatsEquiv b c) :
    CsluStatsEquiv a c :=
  ⟨h1.fMeanEq.trans h2.fMeanEq, h1.fVarEq.trans h2.fVarEq, h1.rankUtilEq.trans h2.rankUtilEq,
    h1.unitAgeSize1, h2.unitAgeSize2, fun i => (h1.unitAgeEq i).trans (h2.unitAgeEq i)⟩

theorem CsluRecEquiv.trans {a b c : RecState} (h1 : CsluRecEquiv a b) (h2 : CsluRecEquiv b c) :
    CsluRecEquiv a c :=
  ⟨h1.paramsEq.trans h2.paramsEq, h1.tracesEq.trans h2.tracesEq,
    h1.hCurEq.trans h2.hCurEq, h1.hPrevEq.trans h2.hPrevEq,
    h1.hMeanEq.trans h2.hMeanEq, h1.hVarEq.trans h2.hVarEq, h1.recUtilEq.trans h2.recUtilEq,
    h1.recAgeSize1, h2.recAgeSize2, fun i => (h1.recAgeEq i).trans (h2.recAgeEq i),
    h1.inIdxEq.trans h2.inIdxEq, h1.slotUtilEq.trans h2.slotUtilEq,
    h1.slotAgeSize1, h2.slotAgeSize2, fun i => (h1.slotAgeEq i).trans (h2.slotAgeEq i),
    h1.recResetCntEq.trans h2.recResetCntEq⟩

theorem CsluStatsEquiv.symm {a b : UnitStats} (h : CsluStatsEquiv a b) : CsluStatsEquiv b a :=
  ⟨h.fMeanEq.symm, h.fVarEq.symm, h.rankUtilEq.symm, h.unitAgeSize2, h.unitAgeSize1, fun i => (h.unitAgeEq i).symm⟩

theorem CsluRecEquiv.symm {a b : RecState} (h : CsluRecEquiv a b) : CsluRecEquiv b a :=
  ⟨h.paramsEq.symm, h.tracesEq.symm, h.hCurEq.symm, h.hPrevEq.symm, h.hMeanEq.symm, h.hVarEq.symm,
    h.recUtilEq.symm, h.recAgeSize2, h.recAgeSize1, fun i => (h.recAgeEq i).symm,
    h.inIdxEq.symm, h.slotUtilEq.symm, h.slotAgeSize2, h.slotAgeSize1, fun i => (h.slotAgeEq i).symm,
    h.recResetCntEq.symm⟩

theorem CsluStateEquiv.symm {w : Acorn.Wire.WireInterface} {a b : WireState w}
    (h : CsluStateEquiv w a b) : CsluStateEquiv w b a :=
  ⟨h.cfg2, h.cfg1, h.baseSeedEq.symm, h.actRngEq.symm, h.stepCountEq.symm, h.gtP0Eq.symm, h.gtP1Eq.symm,
    h.sigmaREq.symm, h.sparseEq.symm, h.crossEq.symm, h.headEq.symm, h.memHeadEq.symm,
    h.statsEq.symm, h.memEq.symm, h.propEq.symm, h.prevEq.symm⟩

theorem CsluStateEquiv.trans {w : Acorn.Wire.WireInterface} {a b c : WireState w}
    (h1 : CsluStateEquiv w a b) (h2 : CsluStateEquiv w b c) : CsluStateEquiv w a c :=
  ⟨h1.cfg1, h2.cfg2, h1.baseSeedEq.trans h2.baseSeedEq, h1.actRngEq.trans h2.actRngEq,
    h1.stepCountEq.trans h2.stepCountEq, h1.gtP0Eq.trans h2.gtP0Eq, h1.gtP1Eq.trans h2.gtP1Eq,
    h1.sigmaREq.trans h2.sigmaREq, h1.sparseEq.trans h2.sparseEq, h1.crossEq.trans h2.crossEq,
    h1.headEq.trans h2.headEq, h1.memHeadEq.trans h2.memHeadEq,
    h1.statsEq.trans h2.statsEq, h1.memEq.trans h2.memEq,
    h1.propEq.trans h2.propEq, h1.prevEq.trans h2.prevEq⟩

private theorem getNat_eq_getElem?_getD (arr : Array Nat) (idx : Nat) :
    getNat arr idx = arr[idx]?.getD 0 := by
  unfold getNat; split
  · rename_i h; rw [Array.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [Array.getElem?_eq_none (Nat.not_lt.mp h)]; rfl

private theorem min_le_iff (m a b : Nat) (h : min m a = min m b) : (m ≤ a ↔ m ≤ b) := by
  omega

private theorem min_add_eq (m d a b : Nat) (h : min m a = min m b) :
    min m (a + d) = min m (b + d) := by
  omega

private theorem setNat_getElem?_getD (arr : Array Nat) (idx val i : Nat) :
    (setNat arr idx val)[i]?.getD 0 =
      if i = idx ∧ idx < arr.size then val else arr[i]?.getD 0 := by
  unfold setNat; split
  · rename_i hIdx
    by_cases hEq : i = idx
    · subst hEq
      have hLt : i < (arr.set i val hIdx).size := by rw [Array.size_set]; exact hIdx
      rw [Array.getElem?_eq_getElem hLt, Array.getElem_set_self]
      simp [hIdx]
    · by_cases hLt : i < arr.size
      · have hLt' : i < (arr.set idx val hIdx).size := by rw [Array.size_set]; exact hLt
        rw [Array.getElem?_eq_getElem hLt', Array.getElem_set_ne hIdx hLt (Ne.symm hEq),
          Array.getElem?_eq_getElem hLt]
        simp [hEq]
      · have hGe' : (arr.set idx val hIdx).size ≤ i := by rw [Array.size_set]; omega
        rw [Array.getElem?_eq_none hGe', Array.getElem?_eq_none (by omega)]
        simp [hEq]
  · rename_i hNot; simp [hNot]

private theorem setNat_sat_congr (m n : Nat) (a1 a2 : Array Nat) (idx v : Nat)
    (hs1 : a1.size = n) (hs2 : a2.size = n)
    (hEq : ∀ (i : Nat), min m (a1[i]?.getD 0) = min m (a2[i]?.getD 0)) :
    (setNat a1 idx v).size = n ∧ (setNat a2 idx v).size = n ∧
    ∀ (i : Nat), min m ((setNat a1 idx v)[i]?.getD 0) = min m ((setNat a2 idx v)[i]?.getD 0) := by
  refine ⟨(setNat_size _ _ _).trans hs1, (setNat_size _ _ _).trans hs2, fun i => ?_⟩
  rw [setNat_getElem?_getD, setNat_getElem?_getD, hs1, hs2]
  split
  · rfl
  · exact hEq i

private theorem setNat_sat_inc_congr (m n : Nat) (a1 a2 : Array Nat) (idx d : Nat)
    (hs1 : a1.size = n) (hs2 : a2.size = n)
    (hEq : ∀ (i : Nat), min m (a1[i]?.getD 0) = min m (a2[i]?.getD 0)) :
    (setNat a1 idx (getNat a1 idx + d)).size = n ∧
    (setNat a2 idx (getNat a2 idx + d)).size = n ∧
    ∀ (i : Nat), min m ((setNat a1 idx (getNat a1 idx + d))[i]?.getD 0) =
      min m ((setNat a2 idx (getNat a2 idx + d))[i]?.getD 0) := by
  refine ⟨(setNat_size _ _ _).trans hs1, (setNat_size _ _ _).trans hs2, fun i => ?_⟩
  rw [setNat_getElem?_getD, setNat_getElem?_getD, hs1, hs2]
  split
  · rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]
    exact min_add_eq m d _ _ (hEq idx)
  · exact hEq i

private theorem foldNatRecCosted_rel {α β : Type} (R : α → β → Prop) :
    ∀ (rem i : Nat) (a : α) (b : β)
      (f1 : α → Nat → CostedWith CsluSite α) (f2 : β → Nat → CostedWith CsluSite β),
      R a b → (∀ x y k, R x y → R (f1 x k).val (f2 y k).val) →
      R (foldNatRecCosted rem i a f1).val (foldNatRecCosted rem i b f2).val
  | 0, _, a, b, _, _, h0, _ => by
    unfold foldNatRecCosted; simpa only [CostedWith.op_val] using h0
  | rem + 1, i, a, b, f1, f2, h0, hS => by
    unfold foldNatRecCosted; rw [CostedWith.charge_val, CostedWith.charge_val,
      costedBind_val, costedBind_val]
    exact foldNatRecCosted_rel R rem (i + 1) _ _ f1 f2 (hS a b i h0) hS

private theorem foldNatCosted_rel {α β : Type} (R : α → β → Prop) (n : Nat) (a : α) (b : β)
    (f1 : α → Nat → CostedWith CsluSite α) (f2 : β → Nat → CostedWith CsluSite β)
    (h0 : R a b) (hS : ∀ x y k, R x y → R (f1 x k).val (f2 y k).val) :
    R (foldNatCosted n a f1).val (foldNatCosted n b f2).val :=
  foldNatRecCosted_rel R n 0 a b f1 f2 h0 hS

private theorem foldNatCosted_rel_apply {α β : Type} (R : α → β → Prop) (n : Nat) (a : α) (b : β)
    {f1 : α → Nat → CostedWith CsluSite α} {f2 : β → Nat → CostedWith CsluSite β}
    (h0 : R a b) (hS : ∀ x y k, R x y → R (f1 x k).val (f2 y k).val) :
    R (foldNatCosted n a f1).val (foldNatCosted n b f2).val :=
  foldNatRecCosted_rel R n 0 a b f1 f2 h0 hS

private theorem gtEligible32_age_congr (cfg : Acorn.R2A2Cap.Config) (hMat : cfg.maturity = 400)
    (a1 a2 : Nat) (hAge : min 400 a1 = min 400 a2) (ma medA ru medU : Binary32) (ar : Bool) :
    gtEligible32 cfg ⟨a1, ma, medA, ru, medU, ar⟩ = gtEligible32 cfg ⟨a2, ma, medA, ru, medU, ar⟩ := by
  unfold gtEligible32; dsimp only; rw [hMat]
  have hDec : decide (400 ≤ a1) = decide (400 ≤ a2) :=
    decide_eq_decide.mpr (min_le_iff 400 a1 a2 hAge)
  rw [hDec]

private theorem slotRewireEligible32_age_congr (cfg : ProposerPolicy) (hMin : cfg.minSlotAge = 512)
    (a1 a2 : Nat) (hAge : min 512 a1 = min 512 a2) (pr : Bool) (su cs cand : Binary32) :
    slotRewireEligible32 cfg ⟨pr, a1, su, cs, cand⟩ = slotRewireEligible32 cfg ⟨pr, a2, su, cs, cand⟩ := by
  unfold slotRewireEligible32; dsimp only; rw [hMin]
  have hDec : decide (512 ≤ a1) = decide (512 ≤ a2) :=
    decide_eq_decide.mpr (min_le_iff 512 a1 a2 hAge)
  rw [hDec]

private theorem foldNatCosted_eq_congr {α : Type} (n : Nat) (a1 a2 : α)
    (f1 f2 : α → Nat → CostedWith CsluSite α)
    (h0 : a1 = a2) (hS : ∀ x k, (f1 x k).val = (f2 x k).val) :
    (foldNatCosted n a1 f1).val = (foldNatCosted n a2 f2).val :=
  foldNatCosted_rel Eq n a1 a2 f1 f2 h0 fun x _ k hxy => hxy ▸ hS x k

private theorem satStepCount_ge_400_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    (400 ≤ n1 ↔ 400 ≤ n2) := by
  rw [← satStepCount_ge_400_iff n1, ← satStepCount_ge_400_iff n2, h]

private theorem satStepCount_ge_512_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    (512 ≤ n1 ↔ 512 ≤ n2) := by
  rw [← satStepCount_ge_512_iff n1, ← satStepCount_ge_512_iff n2, h]

private theorem satStepCount_ge_6000_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    (6000 ≤ n1 ↔ 6000 ≤ n2) := by
  rw [← satStepCount_ge_6000_iff n1, ← satStepCount_ge_6000_iff n2, h]

private theorem satStepCount_mod_128_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    n1 % 128 = n2 % 128 := by
  rw [← satStepCount_mod_128 n1, ← satStepCount_mod_128 n2, h]

private theorem satStepCount_mod_512_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    n1 % 512 = n2 % 512 := by
  rw [← satStepCount_mod_512 n1, ← satStepCount_mod_512 n2, h]

private theorem satStepCount_mod_2500_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    n1 % 2500 = n2 % 2500 := by
  rw [← satStepCount_mod_2500 n1, ← satStepCount_mod_2500 n2, h]

private theorem satStepCount_batchStart_eq {n1 n2 : Nat} (h : satStepCount n1 = satStepCount n2) :
    ((n1 / 128) * 4) % 16 = ((n2 / 128) * 4) % 16 := by
  rw [← satStepCount_batchStart n1, ← satStepCount_batchStart n2, h]

private theorem recForward_eq_of_recEquiv (cfg : Config) (r1 r2 : RecState) (obs : Array Binary32)
    (hR : CsluRecEquiv r1 r2) :
    (recForwardCosted defaultCsluOps cfg r1 obs).val =
      (recForwardCosted defaultCsluOps cfg r2 obs).val := by
  unfold recForwardCosted; dsimp only
  refine foldNatCosted_eq_congr cfg.memUnits _ _ _ _ rfl fun x i => ?_
  simp only [costedBind_val, CostedWith.op_val]
  have hU : (recForwardUnitCosted defaultCsluOps cfg r1 obs i).val =
      (recForwardUnitCosted defaultCsluOps cfg r2 obs i).val := by
    unfold recForwardUnitCosted; simp only [costedBind_val, CostedWith.op_val]
    rw [hR.paramsEq, hR.inIdxEq, hR.hCurEq]
  rw [hU]

private theorem recLearn_equiv (cfg : Config) (r1 r2 : RecState)
    (jPrev : Array Binary32) (td : Binary32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv (recLearnCosted defaultCsluOps cfg r1 jPrev td).val
      (recLearnCosted defaultCsluOps cfg r2 jPrev td).val := by
  unfold recLearnCosted; simp only [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact hR
  · simp only [costedBind_val, CostedWith.ite_val]
    have hP := hR.paramsEq
    have hT := hR.tracesEq
    split
    · unfold recLearnCoreCosted; simp only [costedBind_val, CostedWith.op_val]
      rw [hP, hT]
      exact { hR with paramsEq := rfl, tracesEq := rfl }
    · simp only [CostedWith.op_val]; exact hR

private theorem recAdvanceTraces_equiv (cfg : Config) (r1 r2 : RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv (recAdvanceTracesCosted defaultCsluOps cfg r1 obs fwdG fwdV fwdHNext).val
      (recAdvanceTracesCosted defaultCsluOps cfg r2 obs fwdG fwdV fwdHNext).val := by
  unfold recAdvanceTracesCosted; simp only [costedBind_val, CostedWith.op_val]
  exact { hR with
    tracesEq := by rw [hR.tracesEq, hR.hCurEq, hR.inIdxEq]
    hCurEq := rfl
    hPrevEq := hR.hCurEq }

private theorem updateBankUtilitiesCslu_equiv (cfg : Config) (actCount : Nat)
    (wNl feats hCur : Array Binary32) (st1 st2 : UnitStats) (hS : CsluStatsEquiv st1 st2) :
    CsluStatsEquiv (updateBankUtilitiesCsluCosted cfg actCount wNl feats hCur st1).val
      (updateBankUtilitiesCsluCosted cfg actCount wNl feats hCur st2).val := by
  unfold updateBankUtilitiesCsluCosted; simp only [costedBind_val, CostedWith.op_val]
  let R : (Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) →
      (Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) → Prop :=
    fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧
      a.2.2.2.size = r2a2CapBankSize ∧ b.2.2.2.size = r2a2CapBankSize ∧
      ∀ (i : Nat), min 400 (a.2.2.2[i]?.getD 0) = min 400 (b.2.2.2[i]?.getD 0)
  suffices hF : R _ _ from ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2⟩
  refine foldNatCosted_rel_apply R cfg.baseCfg.bankSize
    (st1.fMean, st1.fVar, st1.rankUtil, st1.unitAge)
    (st2.fMean, st2.fVar, st2.rankUtil, st2.unitAge)
    ⟨hS.fMeanEq, hS.fVarEq, hS.rankUtilEq, hS.unitAgeSize1, hS.unitAgeSize2, hS.unitAgeEq⟩
    fun x y u ⟨h1, h2, h3, hs1, hs2, hAge⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      rw [h1, h2, h3]
      refine ⟨rfl, rfl, rfl, ?_⟩
      exact setNat_sat_inc_congr 400 r2a2CapBankSize x.2.2.2 y.2.2.2 u _ hs1 hs2 hAge

private theorem findBankPoolVictim_eq (w : Acorn.Wire.WireInterface) (uStart count : Nat)
    (betaNl : Array Binary32) (st1 st2 : UnitStats) (hS : CsluStatsEquiv st1 st2) :
    (findBankPoolVictimCosted defaultCsluOps (Config.forWire w) w.iface.maxActions.word.toNat uStart count
      betaNl st1).val =
    (findBankPoolVictimCosted defaultCsluOps (Config.forWire w) w.iface.maxActions.word.toNat uStart count
      betaNl st2).val := by
  unfold findBankPoolVictimCosted; simp only [costedBind_val, CostedWith.op_val, CostedWith.arrayToList_val]
  rw [hS.rankUtilEq]
  congr 1
  refine foldNatCosted_eq_congr count none none _ _ rfl fun best? idx => ?_
  simp only [CostedWith.op_val]
  have hAge : min 400 (getNat st1.unitAge (uStart + idx)) = min 400 (getNat st2.unitAge (uStart + idx)) := by
    rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]; exact hS.unitAgeEq (uStart + idx)
  rw [gtEligible32_age_congr (Config.forWire w).baseCfg rfl _ _ hAge]

private theorem runBankGtPool_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : CsluState w) (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (hEq : CsluStateEquiv w s1 s2) :
    let r1 := (runBankGtPoolCosted defaultCsluOps s1 uStart count accrual isCross).val
    let r2 := (runBankGtPoolCosted defaultCsluOps s2 uStart count accrual isCross).val
    CsluStateEquiv w r1.1 r2.1 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2 := by
  unfold runBankGtPoolCosted; dsimp only
  have hC1 := hEq.cfg1; have hC2 := hEq.cfg2
  have hAccEq :
      (if s1.cfg.baseCfg.maturity ≤ s1.stepCount then
        ((admitNonneg32 accrual).add
          (admitNonneg32 (s1.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
          .zero Binary32.one
      else admitNonneg32 accrual) =
      (if s2.cfg.baseCfg.maturity ≤ s2.stepCount then
        ((admitNonneg32 accrual).add
          (admitNonneg32 (s2.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
          .zero Binary32.one
      else admitNonneg32 accrual) := by
    rw [hC1, hC2]
    have hMat : (Config.forWire w).baseCfg.maturity = 400 := rfl
    rw [hMat]
    by_cases h1 : 400 ≤ s1.stepCount
    · have h2 : 400 ≤ s2.stepCount := (satStepCount_ge_400_eq hEq.stepCountEq).mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (400 ≤ s2.stepCount) := fun hc => h1 ((satStepCount_ge_400_eq hEq.stepCountEq).mpr hc)
      rw [ite_eq_right h1, ite_eq_right h2]
  rw [hAccEq]
  generalize (if s2.cfg.baseCfg.maturity ≤ s2.stepCount then
      ((admitNonneg32 accrual).add
        (admitNonneg32 (s2.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
    else admitNonneg32 accrual) = acc1
  rw [CostedWith.ite_val, CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact ⟨hEq, trivial, trivial⟩
  · simp only [costedBind_val]
    have hVic : (findBankPoolVictimCosted defaultCsluOps s1.cfg w.iface.maxActions.word.toNat uStart count
        s1.head.betaNl s1.stats).val =
        (findBankPoolVictimCosted defaultCsluOps s2.cfg w.iface.maxActions.word.toNat uStart count
          s2.head.betaNl s2.stats).val := by
      rw [hC1, hC2, hEq.headEq]
      exact findBankPoolVictim_eq w uStart count s2.head.betaNl s1.stats s2.stats hEq.statsEq
    rw [hVic]
    cases (findBankPoolVictimCosted defaultCsluOps s2.cfg w.iface.maxActions.word.toNat uStart count
      s2.head.betaNl s2.stats).val with
    | none => simp only [CostedWith.op_val]; exact ⟨hEq, trivial, trivial⟩
    | some u =>
      simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val]
      have hAge := setNat_sat_congr 400 r2a2CapBankSize s1.stats.unitAge s2.stats.unitAge u 0
        hEq.statsEq.unitAgeSize1 hEq.statsEq.unitAgeSize2 hEq.statsEq.unitAgeEq
      have hSt : CsluStatsEquiv (resetGtStats u s1.stats) (resetGtStats u s2.stats) := by
        unfold resetGtStats
        rw [hEq.statsEq.fMeanEq, hEq.statsEq.fVarEq, hEq.statsEq.rankUtilEq]
        exact ⟨rfl, rfl, rfl, hAge.1, hAge.2.1, hAge.2.2⟩
      have hMidEq :
          (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg
            w.iface.maxActions.word.toNat u (getB32 s1.stats.fMean u) s1.head).val =
          (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg
            w.iface.maxActions.word.toNat u (getB32 s2.stats.fMean u) s2.head).val := by
        rw [hC1, hC2, hEq.statsEq.fMeanEq, hEq.headEq]
      have hResEq :
          (if isCross = true then
            (resetPool1UnitCosted defaultCsluOps s1.cfg w.iface.maxActions.word.toNat u
              (Acorn.Rng.Xoshiro256.seed (s1.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
                (getU32 s1.cross.bankResetCnt u + 1).toUInt64))
              (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg
                w.iface.maxActions.word.toNat u (getB32 s1.stats.fMean u) s1.head).val
              s1.sparse s1.cross s1.prop).val
          else
            ((replaceGtHeadCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg
                w.iface.maxActions.word.toNat u (getB32 s1.stats.fMean u) s1.head).val,
              (replaceGtSparseCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg u s1.sparse
                (Acorn.Rng.Xoshiro256.seed (s1.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
                  (getU32 s1.cross.bankResetCnt u + 1).toUInt64))).val.1, s1.cross)) =
          (if isCross = true then
            (resetPool1UnitCosted defaultCsluOps s2.cfg w.iface.maxActions.word.toNat u
              (Acorn.Rng.Xoshiro256.seed (s2.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
                (getU32 s2.cross.bankResetCnt u + 1).toUInt64))
              (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg
                w.iface.maxActions.word.toNat u (getB32 s2.stats.fMean u) s2.head).val
              s2.sparse s2.cross s2.prop).val
          else
            ((replaceGtHeadCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg
                w.iface.maxActions.word.toNat u (getB32 s2.stats.fMean u) s2.head).val,
              (replaceGtSparseCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg u s2.sparse
                (Acorn.Rng.Xoshiro256.seed (s2.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
                  (getU32 s2.cross.bankResetCnt u + 1).toUInt64))).val.1, s2.cross)) := by
        rw [hMidEq, hC1, hC2, hEq.baseSeedEq, hEq.crossEq, hEq.sparseEq, hEq.propEq]
      refine ⟨{ hEq with
        sparseEq := by rw [hResEq]
        crossEq := by rw [hResEq, hEq.crossEq]
        headEq := by rw [hResEq]
        statsEq := hSt }, trivial, trivial⟩

private theorem updateSlotUtilities_equiv (cfg : Config) (r1 r2 : RecState)
    (x2Ema : Array Binary32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv { r1 with wiring := (updateSlotUtilitiesCosted cfg r1 x2Ema).val }
      { r2 with wiring := (updateSlotUtilitiesCosted cfg r2 x2Ema).val } := by
  unfold updateSlotUtilitiesCosted; simp only [costedBind_val, CostedWith.op_val]
  let R : (Array Binary32 × Array Nat) → (Array Binary32 × Array Nat) → Prop :=
    fun a b => a.1 = b.1 ∧ a.2.size = csluMemSlots ∧ b.2.size = csluMemSlots ∧
      ∀ (i : Nat), min 512 (a.2[i]?.getD 0) = min 512 (b.2[i]?.getD 0)
  suffices hF : R _ _ from
    { hR with slotUtilEq := hF.1, slotAgeSize1 := hF.2.1, slotAgeSize2 := hF.2.2.1, slotAgeEq := hF.2.2.2 }
  refine foldNatCosted_rel_apply R (cfg.memUnits * cfg.sparseFanIn)
    (r1.wiring.slotUtil, r1.wiring.slotAge) (r2.wiring.slotUtil, r2.wiring.slotAge)
    ⟨hR.slotUtilEq, hR.slotAgeSize1, hR.slotAgeSize2, hR.slotAgeEq⟩
    fun x y idx ⟨hu, hs1, hs2, hAge⟩ => by
      simp only [CostedWith.op_val]
      rw [hu, hR.inIdxEq, hR.paramsEq]
      have hInc := setNat_sat_inc_congr 512 csluMemSlots x.2 y.2 idx 1 hs1 hs2 hAge
      exact ⟨rfl, hInc.1, hInc.2.1, hInc.2.2⟩

private theorem findRewireSlot_eq (w : Acorn.Wire.WireInterface) (r1 r2 : RecState)
    (prop : ProposerState) (base candCh : Nat) (hR : CsluRecEquiv r1 r2) :
    (findRewireSlotCosted defaultProposerOps (Config.forWire w) r1.wiring prop base candCh).val =
    (findRewireSlotCosted defaultProposerOps (Config.forWire w) r2.wiring prop base candCh).val := by
  unfold findRewireSlotCosted; simp only [costedBind_val, CostedWith.op_val]
  congr 1
  refine foldNatCosted_eq_congr (min (Config.forWire w).sparseFanIn (Config.forWire w).adaptSlots)
    none none _ _ rfl fun best? k => ?_
  simp only [CostedWith.op_val]
  rw [hR.slotUtilEq, hR.inIdxEq]
  have hAge : min 512 (getNat r1.wiring.slotAge (base + k)) = min 512 (getNat r2.wiring.slotAge (base + k)) := by
    rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]; exact hR.slotAgeEq (base + k)
  change (if slotRewireEligible32 (Config.forWire w).proposer _ = true then _ else _) =
    (if slotRewireEligible32 (Config.forWire w).proposer _ = true then _ else _)
  rw [slotRewireEligible32_age_congr (Config.forWire w).proposer rfl _ _ hAge]

private theorem recSlotRewireBatch_equiv (w : Acorn.Wire.WireInterface)
    (n1 n2 : Nat) (r1 r2 : RecState) (prop : ProposerState)
    (hStep : satStepCount n1 = satStepCount n2) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv (recSlotRewireBatchCosted defaultProposerOps (Config.forWire w) n1 r1 prop).val
      (recSlotRewireBatchCosted defaultProposerOps (Config.forWire w) n2 r2 prop).val := by
  unfold recSlotRewireBatchCosted; dsimp only
  have hH : max 1 (Config.forWire w).memUnits = 16 := rfl
  have hBs : ((n1 / 128) * 4) % max 1 (Config.forWire w).memUnits =
      ((n2 / 128) * 4) % max 1 (Config.forWire w).memUnits := by
    rw [hH]; exact satStepCount_batchStart_eq hStep
  rw [hBs]
  refine foldNatCosted_rel CsluRecEquiv (min 4 (Config.forWire w).memUnits) r1 r2 _ _ hR
    fun x y bi hXY => by
      simp only [costedBind_val]
      rw [hXY.inIdxEq]
      cases (proposerTopMissingCosted prop y.wiring.inIdx _ _ _).val with
      | none => simp only [CostedWith.op_val]; exact hXY
      | some newCh =>
        simp only [costedBind_val]
        rw [findRewireSlot_eq w x y prop _ newCh hXY]
        cases (findRewireSlotCosted defaultProposerOps (Config.forWire w) y.wiring prop _ newCh).val with
        | none => simp only [CostedWith.op_val]; exact hXY
        | some k =>
          simp only [CostedWith.op_val]; unfold rewireOneSlot
          have hSa := setNat_sat_congr 512 csluMemSlots x.wiring.slotAge y.wiring.slotAge
            ((((n2 / 128) * 4 % max 1 (Config.forWire w).memUnits + bi) % max 1 (Config.forWire w).memUnits) *
              (Config.forWire w).sparseFanIn + k) 0
            hXY.slotAgeSize1 hXY.slotAgeSize2 hXY.slotAgeEq
          exact { hXY with
            paramsEq := by rw [hXY.paramsEq]
            tracesEq := by rw [hXY.tracesEq]
            inIdxEq := by rw [hXY.inIdxEq]
            slotUtilEq := by rw [hXY.slotUtilEq]
            slotAgeSize1 := hSa.1, slotAgeSize2 := hSa.2.1, slotAgeEq := hSa.2.2 }

private theorem recSlotAndCrossGtStep_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : CsluState w) (hEq : CsluStateEquiv w s1 s2) :
    CsluStateEquiv w (recSlotAndCrossGtStepCosted defaultProposerOps s1).val
      (recSlotAndCrossGtStepCosted defaultProposerOps s2).val := by
  have hC1 := hEq.cfg1; have hC2 := hEq.cfg2
  unfold recSlotAndCrossGtStepCosted; simp only [costedBind_val, CostedWith.ite_val]
  have hWr : CsluRecEquiv
      { s1.mem with wiring := (updateSlotUtilitiesCosted s1.cfg s1.mem s1.prop.traces.x2Ema).val }
      { s2.mem with wiring := (updateSlotUtilitiesCosted s2.cfg s2.mem s2.prop.traces.x2Ema).val } := by
    rw [hC1, hC2, hEq.propEq]
    exact updateSlotUtilities_equiv (Config.forWire w) s1.mem s2.mem s2.prop.traces.x2Ema hEq.memEq
  have hMod128 : decide (s1.stepCount % 128 = 0) = decide (s2.stepCount % 128 = 0) :=
    decide_eq_decide.mpr (by rw [satStepCount_mod_128_eq hEq.stepCountEq])
  rw [hMod128]
  split
  · simp only [CostedWith.op_val]
    have hProp1 :
        (proposerRefreshScoresCosted defaultProposerOps s1.cfg w.iface.maxActions.word.toNat
          s1.head.wLin s1.prop).val =
        (proposerRefreshScoresCosted defaultProposerOps s2.cfg w.iface.maxActions.word.toNat
          s2.head.wLin s2.prop).val := by
      rw [hC1, hC2, hEq.headEq, hEq.propEq]
    have hGe512 : decide (s1.cfg.proposer.minSlotAge ≤ s1.stepCount) =
        decide (s2.cfg.proposer.minSlotAge ≤ s2.stepCount) := by
      rw [hC1, hC2]
      have hMin : (Config.forWire w).proposer.minSlotAge = 512 := rfl
      rw [hMin]
      exact decide_eq_decide.mpr (satStepCount_ge_512_eq hEq.stepCountEq)
    have hCrossCond : decide (512 ≤ s1.stepCount ∧ s1.stepCount % 512 = 0) =
        decide (512 ≤ s2.stepCount ∧ s2.stepCount % 512 = 0) :=
      decide_eq_decide.mpr (by rw [satStepCount_ge_512_eq hEq.stepCountEq,
        satStepCount_mod_512_eq hEq.stepCountEq])
    have hRec2 : CsluRecEquiv
        (if decide (s1.cfg.proposer.minSlotAge ≤ s1.stepCount) = true then
          (recSlotRewireBatchCosted defaultProposerOps s1.cfg s1.stepCount
            { s1.mem with wiring := (updateSlotUtilitiesCosted s1.cfg s1.mem s1.prop.traces.x2Ema).val }
            (proposerRefreshScoresCosted defaultProposerOps s1.cfg w.iface.maxActions.word.toNat
              s1.head.wLin s1.prop).val).val
        else
          { s1.mem with wiring := (updateSlotUtilitiesCosted s1.cfg s1.mem s1.prop.traces.x2Ema).val })
        (if decide (s2.cfg.proposer.minSlotAge ≤ s2.stepCount) = true then
          (recSlotRewireBatchCosted defaultProposerOps s2.cfg s2.stepCount
            { s2.mem with wiring := (updateSlotUtilitiesCosted s2.cfg s2.mem s2.prop.traces.x2Ema).val }
            (proposerRefreshScoresCosted defaultProposerOps s2.cfg w.iface.maxActions.word.toNat
              s2.head.wLin s2.prop).val).val
        else
          { s2.mem with wiring := (updateSlotUtilitiesCosted s2.cfg s2.mem s2.prop.traces.x2Ema).val }) := by
      rw [hGe512]; split
      · rw [hProp1, hC1, hC2]
        have hWr' : CsluRecEquiv
            { s1.mem with wiring := (updateSlotUtilitiesCosted (Config.forWire w) s1.mem s1.prop.traces.x2Ema).val }
            { s2.mem with wiring := (updateSlotUtilitiesCosted (Config.forWire w) s2.mem s2.prop.traces.x2Ema).val } := by
          rw [hEq.propEq]
          exact updateSlotUtilities_equiv (Config.forWire w) s1.mem s2.mem s2.prop.traces.x2Ema hEq.memEq
        exact recSlotRewireBatch_equiv w s1.stepCount s2.stepCount _ _ _ hEq.stepCountEq hWr'
      · exact hWr
    have hSpCr :
        (if decide (512 ≤ s1.stepCount ∧ s1.stepCount % 512 = 0) = true then
          (crossBindPool1Costed s1.cfg s1.sparse s1.cross s1.stats.rankUtil
            (proposerRefreshScoresCosted defaultProposerOps s1.cfg w.iface.maxActions.word.toNat
              s1.head.wLin s1.prop).val).val
        else (s1.sparse, s1.cross)) =
        (if decide (512 ≤ s2.stepCount ∧ s2.stepCount % 512 = 0) = true then
          (crossBindPool1Costed s2.cfg s2.sparse s2.cross s2.stats.rankUtil
            (proposerRefreshScoresCosted defaultProposerOps s2.cfg w.iface.maxActions.word.toNat
              s2.head.wLin s2.prop).val).val
        else (s2.sparse, s2.cross)) := by
      rw [hCrossCond, hProp1, hC1, hC2, hEq.sparseEq, hEq.crossEq, hEq.statsEq.rankUtilEq]
    exact { hEq with
      sparseEq := congrArg Prod.fst hSpCr
      crossEq := congrArg Prod.snd hSpCr
      memEq := hRec2
      propEq := hProp1 }
  · simp only [CostedWith.op_val]; exact { hEq with memEq := hWr }

private theorem updateRecUnitStats_equiv (cfg : Config) (actCount : Nat)
    (r1 r2 : RecState) (wMem wNl gateWMem : Array Binary32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv { r1 with dyn := (updateRecUnitStatsCosted cfg actCount r1 wMem wNl gateWMem).val }
      { r2 with dyn := (updateRecUnitStatsCosted cfg actCount r2 wMem wNl gateWMem).val } := by
  unfold updateRecUnitStatsCosted; simp only [costedBind_val, CostedWith.op_val]
  let R : (Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) →
      (Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) → Prop :=
    fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧
      a.2.2.2.size = csluMemUnits ∧ b.2.2.2.size = csluMemUnits ∧
      ∀ (i : Nat), min 6000 (a.2.2.2[i]?.getD 0) = min 6000 (b.2.2.2[i]?.getD 0)
  suffices hF : R _ _ from
    { hR with
      hMeanEq := hF.1, hVarEq := hF.2.1, recUtilEq := hF.2.2.1,
      recAgeSize1 := hF.2.2.2.1, recAgeSize2 := hF.2.2.2.2.1, recAgeEq := hF.2.2.2.2.2 }
  refine foldNatCosted_rel_apply R cfg.memUnits
    (r1.dyn.hMean, r1.dyn.hVar, r1.dyn.recUtil, r1.dyn.recAge)
    (r2.dyn.hMean, r2.dyn.hVar, r2.dyn.recUtil, r2.dyn.recAge)
    ⟨hR.hMeanEq, hR.hVarEq, hR.recUtilEq, hR.recAgeSize1, hR.recAgeSize2, hR.recAgeEq⟩
    fun x y i ⟨h1, h2, h3, hs1, hs2, hAge⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      rw [h1, h2, h3, hR.hCurEq]
      have hInc := setNat_sat_inc_congr 6000 csluMemUnits x.2.2.2 y.2.2.2 i 1 hs1 hs2 hAge
      exact ⟨rfl, rfl, rfl, hInc.1, hInc.2.1, hInc.2.2⟩

private theorem findDeadRecVictim_eq (cfg : Config) (r1 r2 : RecState) (parity : Nat)
    (hR : CsluRecEquiv r1 r2) :
    (findDeadRecVictimCosted defaultCsluOps cfg r1.dyn parity).val =
    (findDeadRecVictimCosted defaultCsluOps cfg r2.dyn parity).val := by
  unfold findDeadRecVictimCosted; simp only [costedBind_val, CostedWith.op_val, CostedWith.arrayToList_val]
  rw [hR.recUtilEq]
  congr 1
  refine foldNatCosted_eq_congr cfg.memUnits none none _ _ rfl fun best? i => ?_
  simp only [CostedWith.op_val]
  rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]
  have hDec : decide (6000 ≤ r1.dyn.recAge[i]?.getD 0) =
      decide (6000 ≤ r2.dyn.recAge[i]?.getD 0) :=
    decide_eq_decide.mpr (min_le_iff 6000 _ _ (hR.recAgeEq i))
  rw [hDec]

private theorem resetRecUnitWeights_equiv (cfg : Config) (v : Nat)
    (r1 r2 : RecState) (rcnt : UInt32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv (resetRecUnitWeightsCosted cfg v r1 rcnt).val
      (resetRecUnitWeightsCosted cfg v r2 rcnt).val := by
  unfold resetRecUnitWeightsCosted; simp only [costedBind_val, CostedWith.op_val]
  let R : (Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 ×
      Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) →
      (Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 ×
      Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) → Prop :=
    fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.1 = b.2.2.2.1 ∧
      a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2.1 = b.2.2.2.2.2.1 ∧
      a.2.2.2.2.2.2.1 = b.2.2.2.2.2.2.1 ∧
      a.2.2.2.2.2.2.2.size = csluMemSlots ∧ b.2.2.2.2.2.2.2.size = csluMemSlots ∧
      ∀ (i : Nat), min 512 (a.2.2.2.2.2.2.2[i]?.getD 0) = min 512 (b.2.2.2.2.2.2.2[i]?.getD 0)
  have hRa := setNat_sat_congr 6000 csluMemUnits r1.dyn.recAge r2.dyn.recAge v 0
    hR.recAgeSize1 hR.recAgeSize2 hR.recAgeEq
  suffices hF : R _ _ from
    ⟨by rw [congrArg RecParams.bg hR.paramsEq, congrArg RecParams.bv hR.paramsEq, hF.1, hF.2.1],
      by rw [congrArg RecTraces.eBg hR.tracesEq, congrArg RecTraces.eBv hR.tracesEq,
        congrArg RecTraces.vBg hR.tracesEq, congrArg RecTraces.vBv hR.tracesEq,
        hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1],
      by rw [hR.hCurEq], by rw [hR.hPrevEq], by rw [hR.hMeanEq], by rw [hR.hVarEq], by rw [hR.recUtilEq],
      hRa.1, hRa.2.1, hRa.2.2,
      hR.inIdxEq, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2,
      by rw [hR.recResetCntEq]⟩
  refine foldNatCosted_rel_apply R cfg.sparseFanIn
    (r1.params.wg, r1.params.wv, r1.traces.eWg, r1.traces.eWv,
      r1.traces.vWg, r1.traces.vWv, r1.wiring.slotUtil, r1.wiring.slotAge)
    (r2.params.wg, r2.params.wv, r2.traces.eWg, r2.traces.eWv,
      r2.traces.vWg, r2.traces.vWv, r2.wiring.slotUtil, r2.wiring.slotAge)
    ⟨congrArg RecParams.wg hR.paramsEq, congrArg RecParams.wv hR.paramsEq,
      congrArg RecTraces.eWg hR.tracesEq, congrArg RecTraces.eWv hR.tracesEq,
      congrArg RecTraces.vWg hR.tracesEq, congrArg RecTraces.vWv hR.tracesEq,
      hR.slotUtilEq, hR.slotAgeSize1, hR.slotAgeSize2, hR.slotAgeEq⟩
    fun x y k h => by
      simp only [CostedWith.op_val]
      rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]
      have hSa := setNat_sat_congr 512 csluMemSlots x.2.2.2.2.2.2.2 y.2.2.2.2.2.2.2 (v * cfg.sparseFanIn + k) 0
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSa.1, hSa.2.1, hSa.2.2⟩

private theorem recUnitGtStep_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : CsluState w) (hEq : CsluStateEquiv w s1 s2) :
    CsluStateEquiv w (recUnitGtStepCosted defaultCsluOps s1).val
      (recUnitGtStepCosted defaultCsluOps s2).val := by
  have hC1 := hEq.cfg1; have hC2 := hEq.cfg2
  unfold recUnitGtStepCosted; simp only [costedBind_val, CostedWith.ite_val]
  have hRec1 : CsluRecEquiv
      { s1.mem with dyn := (updateRecUnitStatsCosted s1.cfg w.iface.maxActions.word.toNat
          s1.mem s1.memHead.wMem s1.head.wNl s1.cross.gateWMem).val }
      { s2.mem with dyn := (updateRecUnitStatsCosted s2.cfg w.iface.maxActions.word.toNat
          s2.mem s2.memHead.wMem s2.head.wNl s2.cross.gateWMem).val } := by
    rw [hC1, hC2, hEq.memHeadEq, hEq.headEq, hEq.crossEq]
    exact updateRecUnitStats_equiv (Config.forWire w) w.iface.maxActions.word.toNat
      s1.mem s2.mem s2.memHead.wMem s2.head.wNl s2.cross.gateWMem hEq.memEq
  have hCond : decide (6000 ≤ s1.stepCount ∧ s1.stepCount % 2500 = 0) =
      decide (6000 ≤ s2.stepCount ∧ s2.stepCount % 2500 = 0) :=
    decide_eq_decide.mpr (by rw [satStepCount_ge_6000_eq hEq.stepCountEq,
      satStepCount_mod_2500_eq hEq.stepCountEq])
  rw [hCond]
  split
  · simp only [CostedWith.op_val]
    let R : (Array Binary32 × MemReadout × RecState) →
        (Array Binary32 × MemReadout × RecState) → Prop :=
      fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ CsluRecEquiv a.2.2 b.2.2
    suffices hLoop : R _ _ from
      { hEq with
        headEq := by rw [hLoop.1, hEq.headEq]
        memHeadEq := hLoop.2.1
        memEq := hLoop.2.2 }
    refine foldNatCosted_rel_apply R 2
      (s1.head.wBias, s1.memHead, { s1.mem with dyn := (updateRecUnitStatsCosted s1.cfg w.iface.maxActions.word.toNat s1.mem s1.memHead.wMem s1.head.wNl s1.cross.gateWMem).val })
      (s2.head.wBias, s2.memHead, { s2.mem with dyn := (updateRecUnitStatsCosted s2.cfg w.iface.maxActions.word.toNat s2.mem s2.memHead.wMem s2.head.wNl s2.cross.gateWMem).val })
      ⟨congrArg ReadoutParams.wBias hEq.headEq, hEq.memHeadEq, hRec1⟩
      fun (wb1, mh1, r1) (wb2, mh2, r2) parity ⟨hWb, hMh, hR⟩ => by
        dsimp only at hWb hMh hR
        simp only [costedBind_val]
        have hV : (findDeadRecVictimCosted defaultCsluOps s1.cfg r1.dyn parity).val =
            (findDeadRecVictimCosted defaultCsluOps s2.cfg r2.dyn parity).val := by
          rw [hC1, hC2]; exact findDeadRecVictim_eq (Config.forWire w) r1 r2 parity hR
        rw [hV]
        cases (findDeadRecVictimCosted defaultCsluOps s2.cfg r2.dyn parity).val with
        | none => simp only [CostedWith.op_val]; exact ⟨hWb, hMh, hR⟩
        | some v =>
          unfold recResetUnitCosted; simp only [costedBind_val, CostedWith.op_val]
          have hRo :
              (resetRecUnitReadoutCosted defaultCsluOps s1.cfg w.iface.maxActions.word.toNat v
                (getB32 r1.dyn.hMean v)
                (Acorn.Rng.Xoshiro256.seed (s1.baseSeed ^^^ (0x5162738495a6b7c8 : UInt64) ^^^ (v.toUInt64 <<< 32) ^^^
                  (getU32 r1.wiring.recResetCnt v + 1).toUInt64)) wb1 mh1).val =
              (resetRecUnitReadoutCosted defaultCsluOps s2.cfg w.iface.maxActions.word.toNat v
                (getB32 r2.dyn.hMean v)
                (Acorn.Rng.Xoshiro256.seed (s2.baseSeed ^^^ (0x5162738495a6b7c8 : UInt64) ^^^ (v.toUInt64 <<< 32) ^^^
                  (getU32 r2.wiring.recResetCnt v + 1).toUInt64)) wb2 mh2).val := by
            rw [hC1, hC2, hR.hMeanEq, hEq.baseSeedEq, hR.recResetCntEq, hWb, hMh]
          have hWts : CsluRecEquiv
              (resetRecUnitWeightsCosted s1.cfg v r1 (getU32 r1.wiring.recResetCnt v + 1)).val
              (resetRecUnitWeightsCosted s2.cfg v r2 (getU32 r2.wiring.recResetCnt v + 1)).val := by
            rw [hC1, hC2, hR.recResetCntEq]
            exact resetRecUnitWeights_equiv (Config.forWire w) v r1 r2 _ hR
          have hRel : CsluRecEquiv
              (reloadRecAdaptSlotsCosted s1.cfg v
                (resetRecUnitWeightsCosted s1.cfg v r1 (getU32 r1.wiring.recResetCnt v + 1)).val s1.prop).val
              (reloadRecAdaptSlotsCosted s2.cfg v
                (resetRecUnitWeightsCosted s2.cfg v r2 (getU32 r2.wiring.recResetCnt v + 1)).val s2.prop).val := by
            unfold reloadRecAdaptSlotsCosted; simp only [costedBind_val, CostedWith.op_val]
            refine { hWts with inIdxEq := ?_ }
            rw [hWts.inIdxEq, hC1, hC2, hEq.propEq]
          dsimp only [R]; exact ⟨congrArg Prod.fst hRo, congrArg Prod.snd hRo, hRel⟩
  · simp only [CostedWith.op_val]; exact { hEq with memEq := hRec1 }

private theorem stepCoreUpdateCslu_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Acorn.Poly.PolyAction w.iface) (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hEq : CsluStateEquiv w s1 s2) :
    let r1 := (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w s1
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct rng1 rew).val
    let r2 := (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w s2
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct rng1 rew).val
    r1.1 = r2.1 ∧ CsluStateEquiv w r1.2 r2.2 := by
  have hC1 := hEq.cfg1; have hC2 := hEq.cfg2
  unfold stepCoreUpdateCsluCosted stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine ⟨trivial, ?_⟩
  let st2_1 := (match s1.prev with
    | none => CostedWith.pure (σ := CsluSite) { s1 with actRng := rng1 }
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp (applyRewNorm (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg s1.sigmaR rew))
        fun rn => learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
          { s1 with actRng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
  let st2_2 := (match s2.prev with
    | none => CostedWith.pure (σ := CsluSite) { s2 with actRng := rng1 }
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp (applyRewNorm (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg s2.sigmaR rew))
        fun rn => learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
          { s2 with actRng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
  have hSt2 : CsluStateEquiv w st2_1 st2_2 := by
    dsimp only [st2_1, st2_2]
    rw [hEq.prevEq]
    cases s2.prev with
    | none => simp only [CostedWith.pure_val]; exact { hEq with actRngEq := rfl, prevEq := rfl }
    | some pr =>
      simp only [costedBind_val, CostedWith.op_val]
      unfold learnFromPrevCsluCosted; simp only [costedBind_val, CostedWith.op_val]
      have hRn : applyRewNorm (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg s1.sigmaR rew =
          applyRewNorm (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg s2.sigmaR rew := by
        rw [hC1, hC2, hEq.sigmaREq]
      have hJ : (computeJPrevCosted defaultCsluOps s1.cfg s1.memHead.wMem s1.head.wNl
          s1.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val =
          (computeJPrevCosted defaultCsluOps s2.cfg s2.memHead.wMem s2.head.wNl
            s2.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val := by
        rw [hC1, hC2, hEq.memHeadEq, hEq.headEq, hEq.crossEq]
      rw [hRn, hJ]
      exact { hEq with
        actRngEq := rfl
        sigmaREq := rfl
        sparseEq := by rw [hC1, hC2, hEq.sparseEq, hEq.crossEq, hEq.headEq]
        crossEq := by rw [hC1, hC2, hEq.sparseEq, hEq.crossEq, hEq.headEq]
        headEq := by rw [hC1, hC2, hEq.headEq, hEq.memHeadEq]
        memHeadEq := by rw [hC1, hC2, hEq.headEq, hEq.memHeadEq]
        memEq := by rw [hC1, hC2]; exact recLearn_equiv (Config.forWire w) s1.mem s2.mem _ _ hEq.memEq
        propEq := by rw [hC1, hC2, hEq.propEq]
        prevEq := rfl }
  have hRec3 : CsluRecEquiv
      (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val
      (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val := by
    rw [hSt2.cfg1, hSt2.cfg2]
    exact recAdvanceTraces_equiv (Config.forWire w) st2_1.mem st2_2.mem obs fwdG fwdV fwdHNext hSt2.memEq
  have hGb :
      (pickGBcastCosted st2_1.cfg
        (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val.dyn.recUtil
        fwdG).val =
      (pickGBcastCosted st2_2.cfg
        (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val.dyn.recUtil
        fwdG).val := by
    rw [hRec3.recUtilEq, hSt2.cfg1, hSt2.cfg2]
  have hProp3 :
      (proposerAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.prop obs
        (pickGBcastCosted st2_1.cfg
          (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val.dyn.recUtil
          fwdG).val).val =
      (proposerAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.prop obs
        (pickGBcastCosted st2_2.cfg
          (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val.dyn.recUtil
          fwdG).val).val := by
    rw [hGb, hSt2.cfg1, hSt2.cfg2, hSt2.propEq]
  have hStats3 : CsluStatsEquiv
      (updateBankUtilitiesCsluCosted st2_1.cfg w.iface.maxActions.word.toNat st2_1.head.wNl feats
        (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val.dyn.hCur
        st2_1.stats).val
      (updateBankUtilitiesCsluCosted st2_2.cfg w.iface.maxActions.word.toNat st2_2.head.wNl feats
        (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val.dyn.hCur
        st2_2.stats).val := by
    rw [hRec3.hCurEq, hSt2.cfg1, hSt2.cfg2, hSt2.headEq]
    exact updateBankUtilitiesCslu_equiv (Config.forWire w) w.iface.maxActions.word.toNat
      st2_2.head.wNl feats _ st2_1.stats st2_2.stats hSt2.statsEq
  let st3_1 : CsluState w :=
    { st2_1 with
      mem := (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val
      prop := (proposerAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.prop obs
        (pickGBcastCosted st2_1.cfg
          (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val.dyn.recUtil
          fwdG).val).val
      stats := (updateBankUtilitiesCsluCosted st2_1.cfg w.iface.maxActions.word.toNat st2_1.head.wNl feats
        (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val.dyn.hCur
        st2_1.stats).val
      stepCount := st2_1.stepCount + 1 }
  let st3_2 : CsluState w :=
    { st2_2 with
      mem := (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val
      prop := (proposerAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.prop obs
        (pickGBcastCosted st2_2.cfg
          (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val.dyn.recUtil
          fwdG).val).val
      stats := (updateBankUtilitiesCsluCosted st2_2.cfg w.iface.maxActions.word.toNat st2_2.head.wNl feats
        (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val.dyn.hCur
        st2_2.stats).val
      stepCount := st2_2.stepCount + 1 }
  have hSt3 : CsluStateEquiv w st3_1 st3_2 :=
    { hSt2 with
      stepCountEq := satStepCount_succ_congr hSt2.stepCountEq
      statsEq := hStats3
      memEq := hRec3
      propEq := hProp3 }
  let rP0_1 := (runBankGtPoolCosted defaultCsluOps st3_1 0 (st3_1.cfg.baseCfg.bankSize / 2) st3_1.gtAccrualP0 false).val
  let rP0_2 := (runBankGtPoolCosted defaultCsluOps st3_2 0 (st3_2.cfg.baseCfg.bankSize / 2) st3_2.gtAccrualP0 false).val
  have hP0 : CsluStateEquiv w rP0_1.1 rP0_2.1 ∧ rP0_1.2.1 = rP0_2.2.1 ∧ rP0_1.2.2 = rP0_2.2.2 := by
    dsimp only [rP0_1, rP0_2]
    rw [hSt3.cfg1, hSt3.cfg2, hSt3.gtP0Eq]
    exact runBankGtPool_stateEquiv w st3_1 st3_2 0 ((Config.forWire w).baseCfg.bankSize / 2) st3_2.gtAccrualP0 false hSt3
  let st4_1 : CsluState w := { rP0_1.1 with gtAccrualP0 := rP0_1.2.1 }
  let st4_2 : CsluState w := { rP0_2.1 with gtAccrualP0 := rP0_2.2.1 }
  have hSt4 : CsluStateEquiv w st4_1 st4_2 := { hP0.1 with gtP0Eq := hP0.2.1 }
  let rP1_1 := (runBankGtPoolCosted defaultCsluOps st4_1 (st3_1.cfg.baseCfg.bankSize / 2)
    (st3_1.cfg.baseCfg.bankSize - st3_1.cfg.baseCfg.bankSize / 2) st4_1.gtAccrualP1 true).val
  let rP1_2 := (runBankGtPoolCosted defaultCsluOps st4_2 (st3_2.cfg.baseCfg.bankSize / 2)
    (st3_2.cfg.baseCfg.bankSize - st3_2.cfg.baseCfg.bankSize / 2) st4_2.gtAccrualP1 true).val
  have hP1 : CsluStateEquiv w rP1_1.1 rP1_2.1 ∧ rP1_1.2.1 = rP1_2.2.1 ∧ rP1_1.2.2 = rP1_2.2.2 := by
    dsimp only [rP1_1, rP1_2]
    rw [hSt3.cfg1, hSt3.cfg2, hSt4.gtP1Eq]
    exact runBankGtPool_stateEquiv w st4_1 st4_2 ((Config.forWire w).baseCfg.bankSize / 2)
      ((Config.forWire w).baseCfg.bankSize - (Config.forWire w).baseCfg.bankSize / 2) st4_2.gtAccrualP1 true hSt4
  have hSt5 : CsluStateEquiv w { rP1_1.1 with gtAccrualP1 := rP1_1.2.1 }
      { rP1_2.1 with gtAccrualP1 := rP1_2.2.1 } := { hP1.1 with gtP1Eq := hP1.2.1 }
  have hSt6 := recSlotAndCrossGtStep_stateEquiv w _ _ hSt5
  have hSt7 := recUnitGtStep_stateEquiv w _ _ hSt6
  change CsluStateEquiv w
    { (recUnitGtStepCosted defaultCsluOps (recSlotAndCrossGtStepCosted defaultProposerOps
        { rP1_1.1 with gtAccrualP1 := rP1_1.2.1 }).val).val with
      prev := some
        { base :=
            { obs := obs
              feats := (match rP1_1.2.2 with
                | none => (match rP0_1.2.2 with | none => (feats, pPre, qPre) | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero))
                | some u => let t := (match rP0_1.2.2 with | none => (feats, pPre, qPre) | some u0 => (setB32 feats u0 .zero, setB32 pPre u0 .zero, setB32 qPre u0 .zero)); (setB32 t.1 u .zero, setB32 t.2.1 u .zero, setB32 t.2.2 u .zero)).1
              pPre := (match rP1_1.2.2 with
                | none => (match rP0_1.2.2 with | none => (feats, pPre, qPre) | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero))
                | some u => let t := (match rP0_1.2.2 with | none => (feats, pPre, qPre) | some u0 => (setB32 feats u0 .zero, setB32 pPre u0 .zero, setB32 qPre u0 .zero)); (setB32 t.1 u .zero, setB32 t.2.1 u .zero, setB32 t.2.2 u .zero)).2.1
              qPre := (match rP1_1.2.2 with
                | none => (match rP0_1.2.2 with | none => (feats, pPre, qPre) | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero))
                | some u => let t := (match rP0_1.2.2 with | none => (feats, pPre, qPre) | some u0 => (setB32 feats u0 .zero, setB32 pPre u0 .zero, setB32 qPre u0 .zero)); (setB32 t.1 u .zero, setB32 t.2.1 u .zero, setB32 t.2.2 u .zero)).2.2
              action := act
              qVal := qAct }
          prevH := (recUnitGtStepCosted defaultCsluOps (recSlotAndCrossGtStepCosted defaultProposerOps
            { rP1_1.1 with gtAccrualP1 := rP1_1.2.1 }).val).val.mem.dyn.hCur } }
    { (recUnitGtStepCosted defaultCsluOps (recSlotAndCrossGtStepCosted defaultProposerOps
        { rP1_2.1 with gtAccrualP1 := rP1_2.2.1 }).val).val with
      prev := some
        { base :=
            { obs := obs
              feats := (match rP1_2.2.2 with
                | none => (match rP0_2.2.2 with | none => (feats, pPre, qPre) | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero))
                | some u => let t := (match rP0_2.2.2 with | none => (feats, pPre, qPre) | some u0 => (setB32 feats u0 .zero, setB32 pPre u0 .zero, setB32 qPre u0 .zero)); (setB32 t.1 u .zero, setB32 t.2.1 u .zero, setB32 t.2.2 u .zero)).1
              pPre := (match rP1_2.2.2 with
                | none => (match rP0_2.2.2 with | none => (feats, pPre, qPre) | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero))
                | some u => let t := (match rP0_2.2.2 with | none => (feats, pPre, qPre) | some u0 => (setB32 feats u0 .zero, setB32 pPre u0 .zero, setB32 qPre u0 .zero)); (setB32 t.1 u .zero, setB32 t.2.1 u .zero, setB32 t.2.2 u .zero)).2.1
              qPre := (match rP1_2.2.2 with
                | none => (match rP0_2.2.2 with | none => (feats, pPre, qPre) | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero))
                | some u => let t := (match rP0_2.2.2 with | none => (feats, pPre, qPre) | some u0 => (setB32 feats u0 .zero, setB32 pPre u0 .zero, setB32 qPre u0 .zero)); (setB32 t.1 u .zero, setB32 t.2.1 u .zero, setB32 t.2.2 u .zero)).2.2
              action := act
              qVal := qAct }
          prevH := (recUnitGtStepCosted defaultCsluOps (recSlotAndCrossGtStepCosted defaultProposerOps
            { rP1_2.1 with gtAccrualP1 := rP1_2.2.1 }).val).val.mem.dyn.hCur } }
  exact { hSt7 with prevEq := by rw [hP0.2.2, hP1.2.2, hSt7.memEq.hCurEq] }

private theorem stepCoreCslu_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) (rew : Binary32)
    (hEq : CsluStateEquiv w s1 s2) :
    let r1 := (stepCoreCsluCosted defaultCsluOps defaultProposerOps w s1 percept.obs percept.available rew).val
    let r2 := (stepCoreCsluCosted defaultCsluOps defaultProposerOps w s2 percept.obs percept.available rew).val
    r1.1 = r2.1 ∧ CsluStateEquiv w r1.2 r2.2 := by
  have hC1 := hEq.cfg1; have hC2 := hEq.cfg2
  unfold stepCoreCsluCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  have hObs : (encodeObsCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg percept.obs).val =
      (encodeObsCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg percept.obs).val := by
    rw [hC1, hC2]
  generalize (encodeObsCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg percept.obs).val = obs1 at hObs ⊢
  generalize (encodeObsCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg percept.obs).val = obs2 at hObs ⊢
  subst hObs
  have hRecFwd : (recForwardCosted defaultCsluOps s1.cfg s1.mem obs1).val =
      (recForwardCosted defaultCsluOps s2.cfg s2.mem obs1).val := by
    rw [hC1, hC2]; exact recForward_eq_of_recEquiv (Config.forWire w) s1.mem s2.mem obs1 hEq.memEq
  generalize (recForwardCosted defaultCsluOps s1.cfg s1.mem obs1).val = rec1 at hRecFwd ⊢
  generalize (recForwardCosted defaultCsluOps s2.cfg s2.mem obs1).val = rec2 at hRecFwd ⊢
  subst hRecFwd
  have hBankFwd : (forwardBankCsluCosted defaultCsluOps s1 obs1 rec1.2.2).val =
      (forwardBankCsluCosted defaultCsluOps s2 obs1 rec1.2.2).val := by
    unfold forwardBankCsluCosted; rw [hC1, hC2, hEq.sparseEq, hEq.crossEq]
  generalize (forwardBankCsluCosted defaultCsluOps s1 obs1 rec1.2.2).val = bk1 at hBankFwd ⊢
  generalize (forwardBankCsluCosted defaultCsluOps s2 obs1 rec1.2.2).val = bk2 at hBankFwd ⊢
  subst hBankFwd
  have hQVals : (evalQValuesCsluCosted defaultCsluOps s1 obs1 bk1.1 rec1.2.2).val =
      (evalQValuesCsluCosted defaultCsluOps s2 obs1 bk1.1 rec1.2.2).val := by
    unfold evalQValuesCsluCosted; rw [hC1, hC2, hEq.headEq, hEq.memHeadEq]
  generalize (evalQValuesCsluCosted defaultCsluOps s1 obs1 bk1.1 rec1.2.2).val = q1 at hQVals ⊢
  generalize (evalQValuesCsluCosted defaultCsluOps s2 obs1 bk1.1 rec1.2.2).val = q2 at hQVals ⊢
  subst hQVals
  have hSel : (selectActionRawCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg q1 percept.available s1.actRng).val =
      (selectActionRawCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg q1 percept.available s2.actRng).val := by
    rw [hC1, hC2, hEq.actRngEq]
  generalize (selectActionRawCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg q1 percept.available s1.actRng).val = sel1 at hSel ⊢
  generalize (selectActionRawCosted (r2a2OpsFor defaultCsluOps s2.cfg) s2.cfg.baseCfg q1 percept.available s2.actRng).val = sel2 at hSel ⊢
  subst hSel
  exact stepCoreUpdateCslu_stateEquiv w s1 s2 obs1 rec1.1 rec1.2.1 rec1.2.2 bk1.1 bk1.2.1 bk1.2.2
    (if percept.available.allowed[sel1.1] = true then sel1.1 else percept.available.firstLegal)
    (getB32 q1 (if percept.available.allowed[sel1.1] = true then sel1.1 else percept.available.firstLegal).val)
    sel1.2 rew hEq

theorem csluStep_respects_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hEq : CsluStateEquiv w s1 s2) :
    (csluStep w s1 percept).1 = (csluStep w s2 percept).1 ∧
    CsluStateEquiv w (csluStep w s1 percept).2 (csluStep w s2 percept).2 := by
  rw [← csluStepCosted_val, ← csluStepCosted_val, csluStepCosted_eq, csluStepCosted_eq,
    csluStepCostedWith_eq, csluStepCostedWith_eq]
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val, CostedWith.op_val]
  have hCore := stepCoreCslu_stateEquiv w s1 s2 percept (admitCsluOp defaultCsluOps percept.reward) hEq
  refine ⟨by simp only [hCore.1], { hCore.2 with cfg1 := hEq.cfg1, cfg2 := hEq.cfg2 }⟩

private theorem admitFinStrictRec?_of_all {k : Nat} (arr : Array Nat) (hAll : ArrayAll (· < k) arr) :
    ∀ (rem i : Nat) (acc : Array (Fin k))
      (hEnd : i + rem = arr.size) (hSz : acc.size = i),
      (∀ (j : Nat) (hj : j < i), (acc[j]'(by omega)).val = arr[j]'(by omega)) →
      ∃ out, admitFinStrictRec? k arr rem i acc = some out ∧
        ∃ hOut : out.size = arr.size,
          ∀ (j : Nat) (hj : j < arr.size), (out[j]'(hOut.symm ▸ hj)).val = arr[j]'hj
  | 0, i, acc, hEnd, hSz, hGet => by
    refine ⟨acc, rfl, by omega, fun j hj => hGet j (by omega)⟩
  | rem + 1, i, acc, hEnd, hSz, hGet => by
    have hi : i < arr.size := by omega
    have hv : arr[i]'hi < k := hAll i hi
    unfold admitFinStrictRec?; dsimp only
    simp only [hi, hv, ↓reduceDIte]
    refine admitFinStrictRec?_of_all arr hAll rem (i + 1) (acc.push ⟨arr[i]'hi, hv⟩)
      (by omega) (by rw [Array.size_push, hSz]) fun j hj => ?_
    by_cases hLt : j < i
    · rw [Array.getElem_push_lt (by omega)]; exact hGet j hLt
    · have hEq : j = i := by omega
      subst hEq
      have hPush : (acc.push (⟨arr[j]'hi, hv⟩ : Fin k))[j]'(by rw [Array.size_push]; omega) = ⟨arr[j]'hi, hv⟩ := by
        have hEqSz : j = acc.size := hSz.symm
        subst hEqSz
        exact Array.getElem_push_eq
      rw [hPush]

@[expose] def mkStrictFinVec {k : Nat} (n : Nat) (arr : Array Nat)
    (hSz : arr.size = n) (hAll : ArrayAll (· < k) arr) : Vector (Fin k) n :=
  Vector.ofFn fun i : Fin n => ⟨arr[i.val]'(hSz.symm ▸ i.isLt), hAll i.val (hSz.symm ▸ i.isLt)⟩

private theorem mkStrictFinVec_admit {k n : Nat} (arr : Array Nat)
    (hSz : arr.size = n) (hAll : ArrayAll (· < k) arr) :
    admitFinStrictVec? k n arr = some (mkStrictFinVec n arr hSz hAll) := by
  unfold admitFinStrictVec?
  simp only [hSz, ↓reduceDIte]
  obtain ⟨out, hRec, hOutSz, hGet⟩ := admitFinStrictRec?_of_all arr hAll n 0 (Array.mkEmpty n)
    (by omega) rfl (fun j hj => by omega)
  rw [hRec]
  have hOutN : out.size = n := hOutSz.trans hSz
  simp only [hOutN, ↓reduceDIte]
  congr 1
  apply Vector.ext
  intro i hi
  apply Fin.ext
  unfold mkStrictFinVec
  rw [Vector.getElem_ofFn]
  exact hGet i (hSz.symm ▸ hi)

private theorem mapVectorToArray_size {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) :
    (mapVectorToArray f v).size = n := by
  unfold mapVectorToArray; rw [Array.size_map, Vector.size_toArray]

private theorem mapVectorToArray_getElem {α β : Type} {n : Nat} (f : α → β) (v : Vector α n)
    (i : Nat) (hi : i < (mapVectorToArray f v).size) :
    (mapVectorToArray f v)[i]'hi = f (v[i]'(by rwa [mapVectorToArray_size] at hi)) := by
  unfold mapVectorToArray at hi ⊢
  rw [Array.getElem_map]
  rfl

private theorem strictFinVec_toArray_eq {k n : Nat} (arr : Array Nat)
    (hSz : arr.size = n) (hAll : ArrayAll (· < k) arr) :
    mapVectorToArray Fin.val (mkStrictFinVec n arr hSz hAll) = arr := by
  apply Array.ext
  · rw [mapVectorToArray_size, hSz]
  · intro i hi1 hi2
    rw [mapVectorToArray_getElem]
    unfold mkStrictFinVec
    rw [Vector.getElem_ofFn]

private theorem mapVectorToArray_all {α β : Type} {n : Nat} (f : α → β) (P : β → Prop)
    (v : Vector α n) (hP : ∀ x, P (f x)) : ArrayAll P (mapVectorToArray f v) := by
  intro i hi
  rw [mapVectorToArray_getElem]
  exact hP _

@[expose] def mkNonnegFinite32 (x : Binary32) (h : NonnegFinite x) : NonnegFinite32 :=
  ⟨x, h.1, h.2⟩

private theorem mkFiniteVec_admit (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hFin : ArrayAll Binary32.Finite arr) :
    admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n arr = some (mkFiniteVec n arr hSz hFin) :=
  finiteArrayToVector?_of_all n arr hSz fun i hi => hFin i (hSz.symm ▸ hi)

private theorem mkNonnegFiniteVec_admit (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hNn : ArrayAll NonnegFinite arr) :
    admitArrayToVector? NonnegFinite32.admit n arr = some (mkNonnegFiniteVec n arr hSz hNn) :=
  nonnegFiniteArrayToVector?_of_all n arr hSz fun i hi => hNn i (hSz.symm ▸ hi)

private theorem mkBoundedVec_admit (range : Interval32) (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n) (hBnd : ArrayAll range.Contains arr) :
    admitArrayToVector? (Bounded32.admit range) n arr = some (mkBoundedVec range n arr hSz hBnd) :=
  boundedArrayToVector?_of_all range n arr hSz fun i hi => hBnd i (hSz.symm ▸ hi)

private theorem mkFiniteVec_toArray (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hFin : ArrayAll Binary32.Finite arr) :
    mapVectorToArray Acorn.DiagonalRtu.Finite32.value (mkFiniteVec n arr hSz hFin) = arr :=
  finiteVectorToArray_ofFn n arr hSz fun i hi => hFin i (hSz.symm ▸ hi)

private theorem mkNonnegFiniteVec_toArray (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hNn : ArrayAll NonnegFinite arr) :
    mapVectorToArray NonnegFinite32.value (mkNonnegFiniteVec n arr hSz hNn) = arr :=
  nonnegFiniteVectorToArray_ofFn n arr hSz fun i hi => hNn i (hSz.symm ▸ hi)

private theorem mkBoundedVec_toArray (range : Interval32) (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n) (hBnd : ArrayAll range.Contains arr) :
    mapVectorToArray Bounded32.value (mkBoundedVec range n arr hSz hBnd) = arr :=
  boundedVectorToArray_ofFn range n arr hSz fun i hi => hBnd i (hSz.symm ▸ hi)

private theorem admitExactVec?_self {α : Type} {n : Nat} (arr : Array α) (hSz : arr.size = n) :
    admitExactVec? n arr = some ⟨arr, hSz⟩ := by
  unfold admitExactVec?; simp only [hSz, ↓reduceDIte]

private theorem admitSatFinVec?_self {k n : Nat} (f : Nat → Fin k) (arr : Array Nat)
    (hSz : arr.size = n) :
    admitSatFinVec? f n arr = some (Vector.ofFn fun i : Fin n => f (arr[i.val]'(hSz.symm ▸ i.isLt))) := by
  unfold admitSatFinVec?; simp only [hSz, ↓reduceDIte]

private theorem satActSeen_of_lt {n : Nat} (h : n < csluActSeenCap) : (satActSeen n).val = n := by
  unfold satActSeen csluActSeenCap at *; dsimp only; omega

private theorem satVarSeen_of_lt {n : Nat} (h : n < csluVarSeenCap) : (satVarSeen n).val = n := by
  unfold satVarSeen csluVarSeenCap at *; dsimp only; omega

private theorem satTopVarCount_of_lt {n : Nat} (h : n < csluTopVarCountCap) :
    (satTopVarCount n).val = n := by
  unfold satTopVarCount csluTopVarCountCap at *; dsimp only; omega

private theorem satActSeen_vec_toArray {n : Nat} (arr : Array Nat)
    (hSz : arr.size = n) (hAll : ArrayAll (· < csluActSeenCap) arr) :
    mapVectorToArray Fin.val (Vector.ofFn fun i : Fin n => satActSeen (arr[i.val]'(hSz.symm ▸ i.isLt))) = arr := by
  apply Array.ext
  · rw [mapVectorToArray_size, hSz]
  · intro i hi1 hi2
    rw [mapVectorToArray_getElem, Vector.getElem_ofFn]
    exact satActSeen_of_lt (hAll i hi2)

private theorem finite32_admit_of_finite (x : Binary32) (hx : x.Finite) :
    Acorn.DiagonalRtu.Finite32.admit x = some ⟨x, hx⟩ := by
  unfold Acorn.DiagonalRtu.Finite32.admit
  simp only [hx, ↓reduceDIte]

private theorem nonnegFinite32_admit_of_nonneg (x : Binary32) (hx : NonnegFinite x) :
    NonnegFinite32.admit x = some (mkNonnegFinite32 x hx) :=
  NonnegFinite32.admit_of_nonnegFinite x hx

private theorem admitNonZeroXoshiro_of_ne (rng : Acorn.Rng.Xoshiro256)
    (hNe : rng ≠ Acorn.Rng.Xoshiro256.zero) :
    Acorn.CompactTrunk.admitNonZeroXoshiro rng = some ⟨rng, hNe⟩ := by
  unfold Acorn.CompactTrunk.admitNonZeroXoshiro
  have hB : Acorn.CompactTrunk.xoshiroNonZero rng = true :=
    (Acorn.CompactTrunk.xoshiroNonZero_iff rng).mpr hNe
  simp only [hB, ↓reduceDIte]

@[expose] def csluPrevOfWellFormed {actCount : Nat} (pr : Option (CsluPrevRecord actCount))
    (hPr : WellFormedPrev actCount pr) :
    Option (CsluPrevSnapshot actCount) :=
  match pr with
  | none => none
  | some p =>
    let hObs : p.base.obs.size = r2a2CapObsDim := hPr.1
    let hF : p.base.feats.size = r2a2CapBankSize := hPr.2.2.1
    let hP : p.base.pPre.size = r2a2CapBankSize := hPr.2.2.2.2.1
    let hQ : p.base.qPre.size = r2a2CapBankSize := hPr.2.2.2.2.2.2.1
    some ({ obs := mkFiniteVec r2a2CapObsDim p.base.obs hObs hPr.2.1
            feats := mkFiniteVec r2a2CapBankSize p.base.feats hF hPr.2.2.2.1
            pPre := mkFiniteVec r2a2CapBankSize p.base.pPre hP hPr.2.2.2.2.2.1
            qPre := mkFiniteVec r2a2CapBankSize p.base.qPre hQ hPr.2.2.2.2.2.2.2.1
            action := p.base.action
            qVal := ⟨p.base.qVal, hPr.2.2.2.2.2.2.2.2.1⟩ },
      mkFiniteVec csluMemUnits p.prevH hPr.2.2.2.2.2.2.2.2.2.1 hPr.2.2.2.2.2.2.2.2.2.2)

private theorem csluPrevOfRecord?_ofWellFormed {actCount : Nat}
    (pr : Option (CsluPrevRecord actCount)) (hPr : WellFormedPrev actCount pr) :
    (match (generalizing := false) pr with
      | none => some none
      | some p => (csluPrevOfRecord? p).map some) =
    some (csluPrevOfWellFormed pr hPr) := by
  cases pr with
  | none => rfl
  | some p =>
    have hObs : p.base.obs.size = r2a2CapObsDim := hPr.1
    have hF : p.base.feats.size = r2a2CapBankSize := hPr.2.2.1
    have hP : p.base.pPre.size = r2a2CapBankSize := hPr.2.2.2.2.1
    have hQ : p.base.qPre.size = r2a2CapBankSize := hPr.2.2.2.2.2.2.1
    unfold csluPrevOfRecord? prevOfRecord? csluPrevOfWellFormed
    dsimp only
    rw [mkFiniteVec_admit r2a2CapObsDim p.base.obs hObs hPr.2.1,
      mkFiniteVec_admit r2a2CapBankSize p.base.feats hF hPr.2.2.2.1,
      mkFiniteVec_admit r2a2CapBankSize p.base.pPre hP hPr.2.2.2.2.2.1,
      mkFiniteVec_admit r2a2CapBankSize p.base.qPre hQ hPr.2.2.2.2.2.2.2.1,
      finite32_admit_of_finite p.base.qVal hPr.2.2.2.2.2.2.2.2.1,
      mkFiniteVec_admit csluMemUnits p.prevH hPr.2.2.2.2.2.2.2.2.2.1 hPr.2.2.2.2.2.2.2.2.2.2]
    rfl

private theorem csluPrevToRecord_ofWellFormed {actCount : Nat}
    (pr : Option (CsluPrevRecord actCount)) (hPr : WellFormedPrev actCount pr) :
    (csluPrevOfWellFormed pr hPr).map csluPrevToRecord = pr := by
  cases pr with
  | none => rfl
  | some p =>
    unfold csluPrevOfWellFormed csluPrevToRecord prevToRecord
    simp only [Option.map_some]
    congr 1
    rcases p with ⟨⟨obs, feats, pPre, qPre, act, qVal⟩, prevH⟩
    congr 1
    · congr 1
      · exact mkFiniteVec_toArray r2a2CapObsDim obs hPr.1 hPr.2.1
      · exact mkFiniteVec_toArray r2a2CapBankSize feats hPr.2.2.1 hPr.2.2.2.1
      · exact mkFiniteVec_toArray r2a2CapBankSize pPre hPr.2.2.2.2.1 hPr.2.2.2.2.2.1
      · exact mkFiniteVec_toArray r2a2CapBankSize qPre hPr.2.2.2.2.2.2.1 hPr.2.2.2.2.2.2.2.1
    · exact mkFiniteVec_toArray csluMemUnits prevH hPr.2.2.2.2.2.2.2.2.2.1 hPr.2.2.2.2.2.2.2.2.2.2

@[expose, noinline] def CsluSnapshot.ofWellFormed (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) : CsluSnapshot w :=
  let actCount := w.iface.maxActions.word.toNat
  let sp := hWf.sparseWf
  let cr := hWf.crossWf
  let hd := hWf.headWf
  let mh := hWf.memHeadWf
  let st := hWf.statsWf
  let rm := hWf.recWf
  let pr := hWf.propWf
  { coreMeta :=
      (s.baseSeed,
        (⟨s.actRng, hWf.rngNonzero⟩,
          (satStepCount s.stepCount,
            (⟨s.gtAccrualP0, hWf.gtP0Finite⟩,
              (⟨s.gtAccrualP1, hWf.gtP1Finite⟩, mkNonnegFinite32 s.sigmaR hWf.sigmaRNonneg)))))
    sparse :=
      { valW := mkFiniteVec r2a2CapSparseCount s.sparse.valW sp.valWSize sp.valWFinite
        valB := mkFiniteVec r2a2CapBankSize s.sparse.valB sp.valBSize sp.valBFinite
        gateW := mkFiniteVec r2a2CapSparseCount s.sparse.gateW sp.gateWSize sp.gateWFinite
        gateB := mkFiniteVec r2a2CapBankSize s.sparse.gateB sp.gateBSize sp.gateBFinite
        vSp := mkNonnegFiniteVec r2a2CapBankSize s.sparse.vSp sp.vSpSize sp.vSpNonneg }
    cross :=
      (mkStrictFinVec csluHalfBank s.cross.pool1ValIdx cr.pool1ValIdxSize cr.pool1ValIdxLt,
        (mkFiniteVec r2a2CapSparseCount s.cross.gateWMem cr.gateWMemSize cr.gateWMemFinite,
          (⟨s.cross.crossBound, cr.crossBoundSize⟩, ⟨s.cross.bankResetCnt, cr.bankResetCntSize⟩)))
    head :=
      { wLin := mkFiniteVec (actCount * r2a2CapObsDim) s.head.wLin hd.wLinSize hd.wLinFinite
        betaLin := mkBoundedVec r2a2CapBetaLinRange (actCount * r2a2CapObsDim) s.head.betaLin hd.betaLinSize hd.betaLinBounded
        hLin := mkFiniteVec (actCount * r2a2CapObsDim) s.head.hLin hd.hLinSize hd.hLinFinite
        vLin := mkNonnegFiniteVec (actCount * r2a2CapObsDim) s.head.vLin hd.vLinSize hd.vLinNonneg
        wNl := mkFiniteVec (actCount * r2a2CapBankSize) s.head.wNl hd.wNlSize hd.wNlFinite
        betaNl := mkBoundedVec r2a2CapBetaNlRange (actCount * r2a2CapBankSize) s.head.betaNl hd.betaNlSize hd.betaNlBounded
        hNl := mkFiniteVec (actCount * r2a2CapBankSize) s.head.hNl hd.hNlSize hd.hNlFinite
        vNl := mkNonnegFiniteVec (actCount * r2a2CapBankSize) s.head.vNl hd.vNlSize hd.vNlNonneg
        wBias := mkFiniteVec actCount s.head.wBias hd.wBiasSize hd.wBiasFinite
        betaBias := mkBoundedVec r2a2CapBetaBiasRange actCount s.head.betaBias hd.betaBiasSize hd.betaBiasBounded
        hBias := mkFiniteVec actCount s.head.hBias hd.hBiasSize hd.hBiasFinite
        vBias := mkNonnegFiniteVec actCount s.head.vBias hd.vBiasSize hd.vBiasNonneg }
    memHead :=
      (mkFiniteVec (actCount * csluMemUnits) s.memHead.wMem mh.wMemSize mh.wMemFinite,
        (mkBoundedVec r2a2CapBetaLinRange (actCount * csluMemUnits) s.memHead.betaMem mh.betaMemSize mh.betaMemBounded,
          (mkFiniteVec (actCount * csluMemUnits) s.memHead.hMem mh.hMemSize mh.hMemFinite,
            mkNonnegFiniteVec (actCount * csluMemUnits) s.memHead.vMem mh.vMemSize mh.vMemNonneg)))
    stats :=
      { fMean := mkFiniteVec r2a2CapBankSize s.stats.fMean st.fMeanSize st.fMeanFinite
        fVar := mkFiniteVec r2a2CapBankSize s.stats.fVar st.fVarSize st.fVarFinite
        rankUtil := mkFiniteVec r2a2CapBankSize s.stats.rankUtil st.rankUtilSize st.rankUtilFinite
        unitAge := Vector.ofFn fun i : Fin r2a2CapBankSize =>
          satMaturity (s.stats.unitAge[i.val]'(st.unitAgeSize.symm ▸ i.isLt)) }
    mem :=
      (((mkBoundedVec csluBgRange csluMemUnits s.mem.params.bg rm.bgSize rm.bgBounded,
          (mkBoundedVec csluBvRange csluMemUnits s.mem.params.bv rm.bvSize rm.bvBounded,
            (mkFiniteVec csluMemSlots s.mem.params.wg rm.wgSize rm.wgFinite,
              mkFiniteVec csluMemSlots s.mem.params.wv rm.wvSize rm.wvFinite))),
        ((mkFiniteVec csluMemUnits s.mem.traces.eBg rm.eBgSize rm.eBgFinite,
            (mkFiniteVec csluMemUnits s.mem.traces.eBv rm.eBvSize rm.eBvFinite,
              (mkFiniteVec csluMemSlots s.mem.traces.eWg rm.eWgSize rm.eWgFinite,
                mkFiniteVec csluMemSlots s.mem.traces.eWv rm.eWvSize rm.eWvFinite))),
          (mkNonnegFiniteVec csluMemUnits s.mem.traces.vBg rm.vBgSize rm.vBgNonneg,
            (mkNonnegFiniteVec csluMemUnits s.mem.traces.vBv rm.vBvSize rm.vBvNonneg,
              (mkNonnegFiniteVec csluMemSlots s.mem.traces.vWg rm.vWgSize rm.vWgNonneg,
                mkNonnegFiniteVec csluMemSlots s.mem.traces.vWv rm.vWvSize rm.vWvNonneg))))),
       (((mkFiniteVec csluMemUnits s.mem.dyn.hCur rm.hCurSize rm.hCurFinite,
            (mkFiniteVec csluMemUnits s.mem.dyn.hPrev rm.hPrevSize rm.hPrevFinite,
              mkFiniteVec csluMemUnits s.mem.dyn.hMean rm.hMeanSize rm.hMeanFinite)),
          (mkNonnegFiniteVec csluMemUnits s.mem.dyn.hVar rm.hVarSize rm.hVarNonneg,
            (mkNonnegFiniteVec csluMemUnits s.mem.dyn.recUtil rm.recUtilSize rm.recUtilNonneg,
              Vector.ofFn fun i : Fin csluMemUnits =>
                satRecAge (s.mem.dyn.recAge[i.val]'(rm.recAgeSize.symm ▸ i.isLt))))),
        (mkStrictFinVec csluMemSlots s.mem.wiring.inIdx rm.inIdxSize rm.inIdxLt,
          (mkNonnegFiniteVec csluMemSlots s.mem.wiring.slotUtil rm.slotUtilSize rm.slotUtilNonneg,
            (Vector.ofFn fun i : Fin csluMemSlots =>
                satSlotAge (s.mem.wiring.slotAge[i.val]'(rm.slotAgeSize.symm ▸ i.isLt)),
              ⟨s.mem.wiring.recResetCnt, rm.recResetCntSize⟩)))))
    prop :=
      ((((mkFiniteVec csluObsDim s.prop.traces.z0 pr.z0Size pr.z0Finite,
            (mkFiniteVec csluObsDim s.prop.traces.z1 pr.z1Size pr.z1Finite,
              mkNonnegFiniteVec csluObsDim s.prop.traces.x2Ema pr.x2EmaSize pr.x2EmaNonneg)),
          ((mkFiniteVec (actCount * csluObsDim) s.prop.traces.trM0 pr.trM0Size pr.trM0Finite,
              mkNonnegFiniteVec (actCount * csluObsDim) s.prop.traces.trV0 pr.trV0Size pr.trV0Nonneg),
            (mkFiniteVec (actCount * csluObsDim) s.prop.traces.trM1 pr.trM1Size pr.trM1Finite,
              mkNonnegFiniteVec (actCount * csluObsDim) s.prop.traces.trV1 pr.trV1Size pr.trV1Nonneg))),
        (mkFiniteVec csluObsDim s.prop.varStats.varM pr.varMSize pr.varMFinite,
          (mkNonnegFiniteVec csluObsDim s.prop.varStats.varS2 pr.varS2Size pr.varS2Nonneg,
            (mkNonnegFiniteVec csluObsDim s.prop.varStats.varE2 pr.varE2Size pr.varE2Nonneg,
              (mkNonnegFiniteVec csluObsDim s.prop.varStats.varS1 pr.varS1Size pr.varS1Nonneg,
                mkNonnegFiniteVec csluObsDim s.prop.varStats.varW2 pr.varW2Size pr.varW2Nonneg))))),
       (((mkNonnegFinite32 s.prop.tdStats.tdEma pr.tdEmaNonneg,
            (mkNonnegFinite32 s.prop.tdStats.tdExcS2 pr.tdExcS2Nonneg,
              (mkNonnegFinite32 s.prop.tdStats.s1Td pr.s1TdNonneg, satVarSeen s.prop.tdStats.varSeen))),
          (mkFiniteVec actCount s.prop.tdStats.tdMean pr.tdMeanSize pr.tdMeanFinite,
            (mkNonnegFiniteVec actCount s.prop.tdStats.actDecay pr.actDecaySize pr.actDecayNonneg,
              Vector.ofFn fun i : Fin actCount =>
                satActSeen (s.prop.tdStats.actSeen[i.val]'(pr.actSeenSize.symm ▸ i.isLt))))),
        ((mkNonnegFiniteVec csluObsDim s.prop.scores.chanScore pr.chanScoreSize pr.chanScoreNonneg,
            (mkNonnegFiniteVec csluObsDim s.prop.scores.chanPeak pr.chanPeakSize pr.chanPeakNonneg,
              mkNonnegFiniteVec csluObsDim s.prop.scores.varScore pr.varScoreSize pr.varScoreNonneg)),
          (mkStrictFinVec csluTopChans s.prop.scores.topChans pr.topChansSize pr.topChansLt,
            (mkStrictFinVec csluTopVar s.prop.scores.topVarChans pr.topVarChansSize pr.topVarChansLt,
              satTopVarCount s.prop.scores.topVarCount)))))
    prev := csluPrevOfWellFormed s.prev hWf.prevWf }

theorem CsluSnapshot.toState_wellFormed (w : Acorn.Wire.WireInterface) (snap : CsluSnapshot w) :
    WellFormedState w (snap.toState w) := by
  unfold CsluSnapshot.toState
  refine ⟨rfl, snap.coreMeta.2.1.property, snap.coreMeta.2.2.2.1.finite,
    snap.coreMeta.2.2.2.2.1.finite, ⟨snap.coreMeta.2.2.2.2.2.finite, snap.coreMeta.2.2.2.2.2.nonneg⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sparseToParams
    exact ⟨finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩)⟩
  · unfold crossToState
    exact ⟨mapVectorToArray_size _ _, mapVectorToArray_all _ _ _ (fun x => x.isLt),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      Vector.size_toArray _, Vector.size_toArray _⟩
  · unfold readoutToParams
    exact ⟨finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      boundedVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.legal),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      boundedVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.legal),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      boundedVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.legal),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩)⟩
  · unfold memHeadToState
    exact ⟨finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      boundedVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.legal),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩)⟩
  · unfold statsToUnitStats
    exact ⟨finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      mapVectorToArray_size _ _⟩
  · unfold recToState recParamsToState recTracesToState recDynToState recWiringToState
    exact ⟨boundedVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.legal),
      boundedVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.legal),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      mapVectorToArray_size _ _,
      mapVectorToArray_size _ _, mapVectorToArray_all _ _ _ (fun x => x.isLt),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      mapVectorToArray_size _ _, Vector.size_toArray _⟩
  · unfold propToState propTracesToState propVarToState propTdToState propScoresToState
    exact ⟨finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      ⟨snap.prop.2.1.1.1.finite, snap.prop.2.1.1.1.nonneg⟩, ⟨snap.prop.2.1.1.2.1.finite, snap.prop.2.1.1.2.1.nonneg⟩,
      ⟨snap.prop.2.1.1.2.2.1.finite, snap.prop.2.1.1.2.2.1.nonneg⟩, snap.prop.2.1.1.2.2.2.isLt,
      finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      mapVectorToArray_size _ _, mapVectorToArray_all _ _ _ (fun x => x.isLt),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      nonnegFiniteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => ⟨x.finite, x.nonneg⟩),
      mapVectorToArray_size _ _, mapVectorToArray_all _ _ _ (fun x => x.isLt),
      mapVectorToArray_size _ _, mapVectorToArray_all _ _ _ (fun x => x.isLt),
      snap.prop.2.2.2.2.2.isLt⟩
  · cases snap.prev with
    | none => trivial
    | some p =>
      unfold WellFormedPrev csluPrevToRecord prevToRecord
      exact ⟨finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
        finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
        finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
        finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite),
        p.1.qVal.finite,
        finiteVectorToArray_size _, mapVectorToArray_all _ _ _ (fun x => x.finite)⟩

theorem CsluSnapshot.ofState_ofWellFormed (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) :
    CsluSnapshot.ofState w s = some (CsluSnapshot.ofWellFormed w s hWf) := by
  rcases s with ⟨cfg, baseSeed, actRng, stepCount, gtAccrualP0, gtAccrualP1, sigmaR,
    sparse, cross, head, memHead, stats, mem, prop, prev⟩
  unfold CsluSnapshot.ofState CsluSnapshot.ofWellFormed
  dsimp only
  have hRng := admitNonZeroXoshiro_of_ne actRng hWf.rngNonzero
  have hGt0 := finite32_admit_of_finite gtAccrualP0 hWf.gtP0Finite
  have hGt1 := finite32_admit_of_finite gtAccrualP1 hWf.gtP1Finite
  have hSig := nonnegFinite32_admit_of_nonneg sigmaR hWf.sigmaRNonneg
  have hSp : sparseOfParams? sparse = some
      { valW := mkFiniteVec r2a2CapSparseCount sparse.valW hWf.sparseWf.valWSize hWf.sparseWf.valWFinite
        valB := mkFiniteVec r2a2CapBankSize sparse.valB hWf.sparseWf.valBSize hWf.sparseWf.valBFinite
        gateW := mkFiniteVec r2a2CapSparseCount sparse.gateW hWf.sparseWf.gateWSize hWf.sparseWf.gateWFinite
        gateB := mkFiniteVec r2a2CapBankSize sparse.gateB hWf.sparseWf.gateBSize hWf.sparseWf.gateBFinite
        vSp := mkNonnegFiniteVec r2a2CapBankSize sparse.vSp hWf.sparseWf.vSpSize hWf.sparseWf.vSpNonneg } := by
    unfold sparseOfParams?
    rw [mkFiniteVec_admit _ _ hWf.sparseWf.valWSize hWf.sparseWf.valWFinite,
      mkFiniteVec_admit _ _ hWf.sparseWf.valBSize hWf.sparseWf.valBFinite,
      mkFiniteVec_admit _ _ hWf.sparseWf.gateWSize hWf.sparseWf.gateWFinite,
      mkFiniteVec_admit _ _ hWf.sparseWf.gateBSize hWf.sparseWf.gateBFinite,
      mkNonnegFiniteVec_admit _ _ hWf.sparseWf.vSpSize hWf.sparseWf.vSpNonneg]
    rfl
  have hCr : crossOfState? cross = some
      (mkStrictFinVec csluHalfBank cross.pool1ValIdx hWf.crossWf.pool1ValIdxSize hWf.crossWf.pool1ValIdxLt,
        (mkFiniteVec r2a2CapSparseCount cross.gateWMem hWf.crossWf.gateWMemSize hWf.crossWf.gateWMemFinite,
          (⟨cross.crossBound, hWf.crossWf.crossBoundSize⟩,
            ⟨cross.bankResetCnt, hWf.crossWf.bankResetCntSize⟩))) := by
    unfold crossOfState?
    rw [mkStrictFinVec_admit _ hWf.crossWf.pool1ValIdxSize hWf.crossWf.pool1ValIdxLt,
      mkFiniteVec_admit _ _ hWf.crossWf.gateWMemSize hWf.crossWf.gateWMemFinite,
      admitExactVec?_self _ hWf.crossWf.crossBoundSize,
      admitExactVec?_self _ hWf.crossWf.bankResetCntSize]
    rfl
  have hHd : readoutOfParams? w.iface.maxActions.word.toNat head = some
      { wLin := mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) head.wLin hWf.headWf.wLinSize hWf.headWf.wLinFinite
        betaLin := mkBoundedVec r2a2CapBetaLinRange (w.iface.maxActions.word.toNat * r2a2CapObsDim) head.betaLin hWf.headWf.betaLinSize hWf.headWf.betaLinBounded
        hLin := mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) head.hLin hWf.headWf.hLinSize hWf.headWf.hLinFinite
        vLin := mkNonnegFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) head.vLin hWf.headWf.vLinSize hWf.headWf.vLinNonneg
        wNl := mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) head.wNl hWf.headWf.wNlSize hWf.headWf.wNlFinite
        betaNl := mkBoundedVec r2a2CapBetaNlRange (w.iface.maxActions.word.toNat * r2a2CapBankSize) head.betaNl hWf.headWf.betaNlSize hWf.headWf.betaNlBounded
        hNl := mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) head.hNl hWf.headWf.hNlSize hWf.headWf.hNlFinite
        vNl := mkNonnegFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) head.vNl hWf.headWf.vNlSize hWf.headWf.vNlNonneg
        wBias := mkFiniteVec w.iface.maxActions.word.toNat head.wBias hWf.headWf.wBiasSize hWf.headWf.wBiasFinite
        betaBias := mkBoundedVec r2a2CapBetaBiasRange w.iface.maxActions.word.toNat head.betaBias hWf.headWf.betaBiasSize hWf.headWf.betaBiasBounded
        hBias := mkFiniteVec w.iface.maxActions.word.toNat head.hBias hWf.headWf.hBiasSize hWf.headWf.hBiasFinite
        vBias := mkNonnegFiniteVec w.iface.maxActions.word.toNat head.vBias hWf.headWf.vBiasSize hWf.headWf.vBiasNonneg } := by
    have hWNl : head.wNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.headWf.wNlSize
    have hBNl : head.betaNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.headWf.betaNlSize
    have hHNl : head.hNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.headWf.hNlSize
    have hVNl : head.vNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.headWf.vNlSize
    unfold readoutOfParams?; dsimp only
    rw [mkFiniteVec_admit _ _ hWf.headWf.wLinSize hWf.headWf.wLinFinite,
      mkBoundedVec_admit _ _ _ hWf.headWf.betaLinSize hWf.headWf.betaLinBounded,
      mkFiniteVec_admit _ _ hWf.headWf.hLinSize hWf.headWf.hLinFinite,
      mkNonnegFiniteVec_admit _ _ hWf.headWf.vLinSize hWf.headWf.vLinNonneg,
      mkFiniteVec_admit _ _ hWNl hWf.headWf.wNlFinite,
      mkBoundedVec_admit _ _ _ hBNl hWf.headWf.betaNlBounded,
      mkFiniteVec_admit _ _ hHNl hWf.headWf.hNlFinite,
      mkNonnegFiniteVec_admit _ _ hVNl hWf.headWf.vNlNonneg,
      mkFiniteVec_admit _ _ hWf.headWf.wBiasSize hWf.headWf.wBiasFinite,
      mkBoundedVec_admit _ _ _ hWf.headWf.betaBiasSize hWf.headWf.betaBiasBounded,
      mkFiniteVec_admit _ _ hWf.headWf.hBiasSize hWf.headWf.hBiasFinite,
      mkNonnegFiniteVec_admit _ _ hWf.headWf.vBiasSize hWf.headWf.vBiasNonneg]
    rfl
  have hMh : memHeadOfState? w.iface.maxActions.word.toNat memHead = some
      (mkFiniteVec (w.iface.maxActions.word.toNat * csluMemUnits) memHead.wMem hWf.memHeadWf.wMemSize hWf.memHeadWf.wMemFinite,
        (mkBoundedVec r2a2CapBetaLinRange (w.iface.maxActions.word.toNat * csluMemUnits) memHead.betaMem hWf.memHeadWf.betaMemSize hWf.memHeadWf.betaMemBounded,
          (mkFiniteVec (w.iface.maxActions.word.toNat * csluMemUnits) memHead.hMem hWf.memHeadWf.hMemSize hWf.memHeadWf.hMemFinite,
            mkNonnegFiniteVec (w.iface.maxActions.word.toNat * csluMemUnits) memHead.vMem hWf.memHeadWf.vMemSize hWf.memHeadWf.vMemNonneg))) := by
    unfold memHeadOfState?; dsimp only
    rw [mkFiniteVec_admit _ _ hWf.memHeadWf.wMemSize hWf.memHeadWf.wMemFinite,
      mkBoundedVec_admit _ _ _ hWf.memHeadWf.betaMemSize hWf.memHeadWf.betaMemBounded,
      mkFiniteVec_admit _ _ hWf.memHeadWf.hMemSize hWf.memHeadWf.hMemFinite,
      mkNonnegFiniteVec_admit _ _ hWf.memHeadWf.vMemSize hWf.memHeadWf.vMemNonneg]
    rfl
  have hSt : statsOfUnitStats? stats = some
      { fMean := mkFiniteVec r2a2CapBankSize stats.fMean hWf.statsWf.fMeanSize hWf.statsWf.fMeanFinite
        fVar := mkFiniteVec r2a2CapBankSize stats.fVar hWf.statsWf.fVarSize hWf.statsWf.fVarFinite
        rankUtil := mkFiniteVec r2a2CapBankSize stats.rankUtil hWf.statsWf.rankUtilSize hWf.statsWf.rankUtilFinite
        unitAge := Vector.ofFn fun i : Fin r2a2CapBankSize =>
          satMaturity (stats.unitAge[i.val]'(hWf.statsWf.unitAgeSize.symm ▸ i.isLt)) } := by
    unfold statsOfUnitStats? agesToVector?
    rw [mkFiniteVec_admit _ _ hWf.statsWf.fMeanSize hWf.statsWf.fMeanFinite,
      mkFiniteVec_admit _ _ hWf.statsWf.fVarSize hWf.statsWf.fVarFinite,
      mkFiniteVec_admit _ _ hWf.statsWf.rankUtilSize hWf.statsWf.rankUtilFinite,
      dite_eq_left hWf.statsWf.unitAgeSize]
    rfl
  have hMem : recOfState? mem = some
      (((mkBoundedVec csluBgRange csluMemUnits mem.params.bg hWf.recWf.bgSize hWf.recWf.bgBounded,
          (mkBoundedVec csluBvRange csluMemUnits mem.params.bv hWf.recWf.bvSize hWf.recWf.bvBounded,
            (mkFiniteVec csluMemSlots mem.params.wg hWf.recWf.wgSize hWf.recWf.wgFinite,
              mkFiniteVec csluMemSlots mem.params.wv hWf.recWf.wvSize hWf.recWf.wvFinite))),
        ((mkFiniteVec csluMemUnits mem.traces.eBg hWf.recWf.eBgSize hWf.recWf.eBgFinite,
            (mkFiniteVec csluMemUnits mem.traces.eBv hWf.recWf.eBvSize hWf.recWf.eBvFinite,
              (mkFiniteVec csluMemSlots mem.traces.eWg hWf.recWf.eWgSize hWf.recWf.eWgFinite,
                mkFiniteVec csluMemSlots mem.traces.eWv hWf.recWf.eWvSize hWf.recWf.eWvFinite))),
          (mkNonnegFiniteVec csluMemUnits mem.traces.vBg hWf.recWf.vBgSize hWf.recWf.vBgNonneg,
            (mkNonnegFiniteVec csluMemUnits mem.traces.vBv hWf.recWf.vBvSize hWf.recWf.vBvNonneg,
              (mkNonnegFiniteVec csluMemSlots mem.traces.vWg hWf.recWf.vWgSize hWf.recWf.vWgNonneg,
                mkNonnegFiniteVec csluMemSlots mem.traces.vWv hWf.recWf.vWvSize hWf.recWf.vWvNonneg))))),
       (((mkFiniteVec csluMemUnits mem.dyn.hCur hWf.recWf.hCurSize hWf.recWf.hCurFinite,
            (mkFiniteVec csluMemUnits mem.dyn.hPrev hWf.recWf.hPrevSize hWf.recWf.hPrevFinite,
              mkFiniteVec csluMemUnits mem.dyn.hMean hWf.recWf.hMeanSize hWf.recWf.hMeanFinite)),
          (mkNonnegFiniteVec csluMemUnits mem.dyn.hVar hWf.recWf.hVarSize hWf.recWf.hVarNonneg,
            (mkNonnegFiniteVec csluMemUnits mem.dyn.recUtil hWf.recWf.recUtilSize hWf.recWf.recUtilNonneg,
              Vector.ofFn fun i : Fin csluMemUnits =>
                satRecAge (mem.dyn.recAge[i.val]'(hWf.recWf.recAgeSize.symm ▸ i.isLt))))),
        (mkStrictFinVec csluMemSlots mem.wiring.inIdx hWf.recWf.inIdxSize hWf.recWf.inIdxLt,
          (mkNonnegFiniteVec csluMemSlots mem.wiring.slotUtil hWf.recWf.slotUtilSize hWf.recWf.slotUtilNonneg,
            (Vector.ofFn fun i : Fin csluMemSlots =>
                satSlotAge (mem.wiring.slotAge[i.val]'(hWf.recWf.slotAgeSize.symm ▸ i.isLt)),
              ⟨mem.wiring.recResetCnt, hWf.recWf.recResetCntSize⟩))))) := by
    unfold recOfState? recParamsOfState? recTracesOfState? recDynOfState? recWiringOfState?
    rw [mkBoundedVec_admit _ _ _ hWf.recWf.bgSize hWf.recWf.bgBounded,
      mkBoundedVec_admit _ _ _ hWf.recWf.bvSize hWf.recWf.bvBounded,
      mkFiniteVec_admit _ _ hWf.recWf.wgSize hWf.recWf.wgFinite,
      mkFiniteVec_admit _ _ hWf.recWf.wvSize hWf.recWf.wvFinite,
      mkFiniteVec_admit _ _ hWf.recWf.eBgSize hWf.recWf.eBgFinite,
      mkFiniteVec_admit _ _ hWf.recWf.eBvSize hWf.recWf.eBvFinite,
      mkFiniteVec_admit _ _ hWf.recWf.eWgSize hWf.recWf.eWgFinite,
      mkFiniteVec_admit _ _ hWf.recWf.eWvSize hWf.recWf.eWvFinite,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.vBgSize hWf.recWf.vBgNonneg,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.vBvSize hWf.recWf.vBvNonneg,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.vWgSize hWf.recWf.vWgNonneg,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.vWvSize hWf.recWf.vWvNonneg,
      mkFiniteVec_admit _ _ hWf.recWf.hCurSize hWf.recWf.hCurFinite,
      mkFiniteVec_admit _ _ hWf.recWf.hPrevSize hWf.recWf.hPrevFinite,
      mkFiniteVec_admit _ _ hWf.recWf.hMeanSize hWf.recWf.hMeanFinite,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.hVarSize hWf.recWf.hVarNonneg,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.recUtilSize hWf.recWf.recUtilNonneg,
      admitSatFinVec?_self satRecAge _ hWf.recWf.recAgeSize,
      mkStrictFinVec_admit _ hWf.recWf.inIdxSize hWf.recWf.inIdxLt,
      mkNonnegFiniteVec_admit _ _ hWf.recWf.slotUtilSize hWf.recWf.slotUtilNonneg,
      admitSatFinVec?_self satSlotAge _ hWf.recWf.slotAgeSize,
      admitExactVec?_self _ hWf.recWf.recResetCntSize]
    rfl
  have hProp : propOfState? w.iface.maxActions.word.toNat prop = some
      ((((mkFiniteVec csluObsDim prop.traces.z0 hWf.propWf.z0Size hWf.propWf.z0Finite,
            (mkFiniteVec csluObsDim prop.traces.z1 hWf.propWf.z1Size hWf.propWf.z1Finite,
              mkNonnegFiniteVec csluObsDim prop.traces.x2Ema hWf.propWf.x2EmaSize hWf.propWf.x2EmaNonneg)),
          ((mkFiniteVec (w.iface.maxActions.word.toNat * csluObsDim) prop.traces.trM0 hWf.propWf.trM0Size hWf.propWf.trM0Finite,
              mkNonnegFiniteVec (w.iface.maxActions.word.toNat * csluObsDim) prop.traces.trV0 hWf.propWf.trV0Size hWf.propWf.trV0Nonneg),
            (mkFiniteVec (w.iface.maxActions.word.toNat * csluObsDim) prop.traces.trM1 hWf.propWf.trM1Size hWf.propWf.trM1Finite,
              mkNonnegFiniteVec (w.iface.maxActions.word.toNat * csluObsDim) prop.traces.trV1 hWf.propWf.trV1Size hWf.propWf.trV1Nonneg))),
        (mkFiniteVec csluObsDim prop.varStats.varM hWf.propWf.varMSize hWf.propWf.varMFinite,
          (mkNonnegFiniteVec csluObsDim prop.varStats.varS2 hWf.propWf.varS2Size hWf.propWf.varS2Nonneg,
            (mkNonnegFiniteVec csluObsDim prop.varStats.varE2 hWf.propWf.varE2Size hWf.propWf.varE2Nonneg,
              (mkNonnegFiniteVec csluObsDim prop.varStats.varS1 hWf.propWf.varS1Size hWf.propWf.varS1Nonneg,
                mkNonnegFiniteVec csluObsDim prop.varStats.varW2 hWf.propWf.varW2Size hWf.propWf.varW2Nonneg))))),
       (((mkNonnegFinite32 prop.tdStats.tdEma hWf.propWf.tdEmaNonneg,
            (mkNonnegFinite32 prop.tdStats.tdExcS2 hWf.propWf.tdExcS2Nonneg,
              (mkNonnegFinite32 prop.tdStats.s1Td hWf.propWf.s1TdNonneg, satVarSeen prop.tdStats.varSeen))),
          (mkFiniteVec w.iface.maxActions.word.toNat prop.tdStats.tdMean hWf.propWf.tdMeanSize hWf.propWf.tdMeanFinite,
            (mkNonnegFiniteVec w.iface.maxActions.word.toNat prop.tdStats.actDecay hWf.propWf.actDecaySize hWf.propWf.actDecayNonneg,
              Vector.ofFn fun i : Fin w.iface.maxActions.word.toNat =>
                satActSeen (prop.tdStats.actSeen[i.val]'(hWf.propWf.actSeenSize.symm ▸ i.isLt))))),
        ((mkNonnegFiniteVec csluObsDim prop.scores.chanScore hWf.propWf.chanScoreSize hWf.propWf.chanScoreNonneg,
            (mkNonnegFiniteVec csluObsDim prop.scores.chanPeak hWf.propWf.chanPeakSize hWf.propWf.chanPeakNonneg,
              mkNonnegFiniteVec csluObsDim prop.scores.varScore hWf.propWf.varScoreSize hWf.propWf.varScoreNonneg)),
          (mkStrictFinVec csluTopChans prop.scores.topChans hWf.propWf.topChansSize hWf.propWf.topChansLt,
            (mkStrictFinVec csluTopVar prop.scores.topVarChans hWf.propWf.topVarChansSize hWf.propWf.topVarChansLt,
              satTopVarCount prop.scores.topVarCount))))) := by
    unfold propOfState? propTracesOfState? propVarOfState? propTdOfState? propScoresOfState?; dsimp only
    rw [mkFiniteVec_admit _ _ hWf.propWf.z0Size hWf.propWf.z0Finite,
      mkFiniteVec_admit _ _ hWf.propWf.z1Size hWf.propWf.z1Finite,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.x2EmaSize hWf.propWf.x2EmaNonneg,
      mkFiniteVec_admit _ _ hWf.propWf.trM0Size hWf.propWf.trM0Finite,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.trV0Size hWf.propWf.trV0Nonneg,
      mkFiniteVec_admit _ _ hWf.propWf.trM1Size hWf.propWf.trM1Finite,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.trV1Size hWf.propWf.trV1Nonneg,
      mkFiniteVec_admit _ _ hWf.propWf.varMSize hWf.propWf.varMFinite,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.varS2Size hWf.propWf.varS2Nonneg,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.varE2Size hWf.propWf.varE2Nonneg,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.varS1Size hWf.propWf.varS1Nonneg,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.varW2Size hWf.propWf.varW2Nonneg,
      nonnegFinite32_admit_of_nonneg _ hWf.propWf.tdEmaNonneg,
      nonnegFinite32_admit_of_nonneg _ hWf.propWf.tdExcS2Nonneg,
      nonnegFinite32_admit_of_nonneg _ hWf.propWf.s1TdNonneg,
      mkFiniteVec_admit _ _ hWf.propWf.tdMeanSize hWf.propWf.tdMeanFinite,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.actDecaySize hWf.propWf.actDecayNonneg,
      admitSatFinVec?_self satActSeen _ hWf.propWf.actSeenSize,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.chanScoreSize hWf.propWf.chanScoreNonneg,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.chanPeakSize hWf.propWf.chanPeakNonneg,
      mkNonnegFiniteVec_admit _ _ hWf.propWf.varScoreSize hWf.propWf.varScoreNonneg,
      mkStrictFinVec_admit _ hWf.propWf.topChansSize hWf.propWf.topChansLt,
      mkStrictFinVec_admit _ hWf.propWf.topVarChansSize hWf.propWf.topVarChansLt]
    rfl
  rw [hRng, hGt0, hGt1, hSig, hSp, hCr, hHd, hMh, hSt, hMem, hProp]
  simp only [bind, Option.bind_some]
  have hPrevWf := hWf.prevWf
  cases prev with
  | none => rfl
  | some p =>
    have hP := csluPrevOfRecord?_ofWellFormed (some p) hPrevWf
    dsimp only at hP ⊢
    rw [hP]
    rfl

private theorem satFinVec_min_eq {k m n : Nat} (f : Nat → Fin k)
    (hf : ∀ x, min m (f x).val = min m x)
    (arr : Array Nat) (hSz : arr.size = n) (i : Nat) :
    min m ((mapVectorToArray Fin.val (Vector.ofFn fun j : Fin n => f (arr[j.val]'(hSz.symm ▸ j.isLt))))[i]?.getD 0) =
      min m (arr[i]?.getD 0) := by
  by_cases hi : i < n
  · have hiMap : i < (mapVectorToArray Fin.val (Vector.ofFn fun j : Fin n =>
        f (arr[j.val]'(hSz.symm ▸ j.isLt)))).size := by
      rw [mapVectorToArray_size]; exact hi
    rw [Array.getElem?_eq_getElem hiMap, Array.getElem?_eq_getElem (hSz.symm ▸ hi)]
    dsimp only [Option.getD]
    rw [mapVectorToArray_getElem, Vector.getElem_ofFn]
    exact hf _
  · have hGe1 : (mapVectorToArray Fin.val (Vector.ofFn fun j : Fin n =>
        f (arr[j.val]'(hSz.symm ▸ j.isLt)))).size ≤ i := by
      rw [mapVectorToArray_size]; omega
    rw [Array.getElem?_eq_none hGe1, Array.getElem?_eq_none (by omega)]

theorem CsluSnapshot.toState_ofWellFormed_equiv (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) :
    CsluStateEquiv w ((CsluSnapshot.ofWellFormed w s hWf).toState w) s := by
  unfold CsluSnapshot.toState CsluSnapshot.ofWellFormed
  dsimp only
  refine ⟨rfl, hWf.cfgEq, rfl, rfl, satStepCount_idemp s.stepCount, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sparseToParams; dsimp only
    rw [mkFiniteVec_toArray _ _ hWf.sparseWf.valWSize hWf.sparseWf.valWFinite,
      mkFiniteVec_toArray _ _ hWf.sparseWf.valBSize hWf.sparseWf.valBFinite,
      mkFiniteVec_toArray _ _ hWf.sparseWf.gateWSize hWf.sparseWf.gateWFinite,
      mkFiniteVec_toArray _ _ hWf.sparseWf.gateBSize hWf.sparseWf.gateBFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.sparseWf.vSpSize hWf.sparseWf.vSpNonneg]
  · unfold crossToState; dsimp only
    rw [strictFinVec_toArray_eq _ hWf.crossWf.pool1ValIdxSize hWf.crossWf.pool1ValIdxLt,
      mkFiniteVec_toArray _ _ hWf.crossWf.gateWMemSize hWf.crossWf.gateWMemFinite]
  · unfold readoutToParams; dsimp only
    rw [mkFiniteVec_toArray _ _ hWf.headWf.wLinSize hWf.headWf.wLinFinite,
      mkBoundedVec_toArray _ _ _ hWf.headWf.betaLinSize hWf.headWf.betaLinBounded,
      mkFiniteVec_toArray _ _ hWf.headWf.hLinSize hWf.headWf.hLinFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.headWf.vLinSize hWf.headWf.vLinNonneg,
      mkFiniteVec_toArray _ _ hWf.headWf.wNlSize hWf.headWf.wNlFinite,
      mkBoundedVec_toArray _ _ _ hWf.headWf.betaNlSize hWf.headWf.betaNlBounded,
      mkFiniteVec_toArray _ _ hWf.headWf.hNlSize hWf.headWf.hNlFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.headWf.vNlSize hWf.headWf.vNlNonneg,
      mkFiniteVec_toArray _ _ hWf.headWf.wBiasSize hWf.headWf.wBiasFinite,
      mkBoundedVec_toArray _ _ _ hWf.headWf.betaBiasSize hWf.headWf.betaBiasBounded,
      mkFiniteVec_toArray _ _ hWf.headWf.hBiasSize hWf.headWf.hBiasFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.headWf.vBiasSize hWf.headWf.vBiasNonneg]
  · unfold memHeadToState; dsimp only
    rw [mkFiniteVec_toArray _ _ hWf.memHeadWf.wMemSize hWf.memHeadWf.wMemFinite,
      mkBoundedVec_toArray _ _ _ hWf.memHeadWf.betaMemSize hWf.memHeadWf.betaMemBounded,
      mkFiniteVec_toArray _ _ hWf.memHeadWf.hMemSize hWf.memHeadWf.hMemFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.memHeadWf.vMemSize hWf.memHeadWf.vMemNonneg]
  · unfold statsToUnitStats; dsimp only
    exact ⟨mkFiniteVec_toArray _ _ hWf.statsWf.fMeanSize hWf.statsWf.fMeanFinite,
      mkFiniteVec_toArray _ _ hWf.statsWf.fVarSize hWf.statsWf.fVarFinite,
      mkFiniteVec_toArray _ _ hWf.statsWf.rankUtilSize hWf.statsWf.rankUtilFinite,
      mapVectorToArray_size _ _, hWf.statsWf.unitAgeSize,
      fun i => satFinVec_min_eq satMaturity min_400_satMaturity s.stats.unitAge hWf.statsWf.unitAgeSize i⟩
  · unfold recToState recParamsToState recTracesToState recDynToState recWiringToState; dsimp only
    refine ⟨?_, ?_,
      mkFiniteVec_toArray _ _ hWf.recWf.hCurSize hWf.recWf.hCurFinite,
      mkFiniteVec_toArray _ _ hWf.recWf.hPrevSize hWf.recWf.hPrevFinite,
      mkFiniteVec_toArray _ _ hWf.recWf.hMeanSize hWf.recWf.hMeanFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.recWf.hVarSize hWf.recWf.hVarNonneg,
      mkNonnegFiniteVec_toArray _ _ hWf.recWf.recUtilSize hWf.recWf.recUtilNonneg,
      mapVectorToArray_size _ _, hWf.recWf.recAgeSize,
      fun i => satFinVec_min_eq satRecAge (fun x => by unfold satRecAge; dsimp only; omega)
        s.mem.dyn.recAge hWf.recWf.recAgeSize i,
      strictFinVec_toArray_eq _ hWf.recWf.inIdxSize hWf.recWf.inIdxLt,
      mkNonnegFiniteVec_toArray _ _ hWf.recWf.slotUtilSize hWf.recWf.slotUtilNonneg,
      mapVectorToArray_size _ _, hWf.recWf.slotAgeSize,
      fun i => satFinVec_min_eq satSlotAge (fun x => by unfold satSlotAge; dsimp only; omega)
        s.mem.wiring.slotAge hWf.recWf.slotAgeSize i,
      rfl⟩
    · rw [mkBoundedVec_toArray _ _ _ hWf.recWf.bgSize hWf.recWf.bgBounded,
        mkBoundedVec_toArray _ _ _ hWf.recWf.bvSize hWf.recWf.bvBounded,
        mkFiniteVec_toArray _ _ hWf.recWf.wgSize hWf.recWf.wgFinite,
        mkFiniteVec_toArray _ _ hWf.recWf.wvSize hWf.recWf.wvFinite]
    · rw [mkFiniteVec_toArray _ _ hWf.recWf.eBgSize hWf.recWf.eBgFinite,
        mkFiniteVec_toArray _ _ hWf.recWf.eBvSize hWf.recWf.eBvFinite,
        mkFiniteVec_toArray _ _ hWf.recWf.eWgSize hWf.recWf.eWgFinite,
        mkFiniteVec_toArray _ _ hWf.recWf.eWvSize hWf.recWf.eWvFinite,
        mkNonnegFiniteVec_toArray _ _ hWf.recWf.vBgSize hWf.recWf.vBgNonneg,
        mkNonnegFiniteVec_toArray _ _ hWf.recWf.vBvSize hWf.recWf.vBvNonneg,
        mkNonnegFiniteVec_toArray _ _ hWf.recWf.vWgSize hWf.recWf.vWgNonneg,
        mkNonnegFiniteVec_toArray _ _ hWf.recWf.vWvSize hWf.recWf.vWvNonneg]
  · unfold propToState propTracesToState propVarToState propTdToState propScoresToState; dsimp only
    rw [mkFiniteVec_toArray _ _ hWf.propWf.z0Size hWf.propWf.z0Finite,
      mkFiniteVec_toArray _ _ hWf.propWf.z1Size hWf.propWf.z1Finite,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.x2EmaSize hWf.propWf.x2EmaNonneg,
      mkFiniteVec_toArray _ _ hWf.propWf.trM0Size hWf.propWf.trM0Finite,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.trV0Size hWf.propWf.trV0Nonneg,
      mkFiniteVec_toArray _ _ hWf.propWf.trM1Size hWf.propWf.trM1Finite,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.trV1Size hWf.propWf.trV1Nonneg,
      mkFiniteVec_toArray _ _ hWf.propWf.varMSize hWf.propWf.varMFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.varS2Size hWf.propWf.varS2Nonneg,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.varE2Size hWf.propWf.varE2Nonneg,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.varS1Size hWf.propWf.varS1Nonneg,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.varW2Size hWf.propWf.varW2Nonneg,
      satVarSeen_of_lt hWf.propWf.varSeenLt,
      mkFiniteVec_toArray _ _ hWf.propWf.tdMeanSize hWf.propWf.tdMeanFinite,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.actDecaySize hWf.propWf.actDecayNonneg,
      satActSeen_vec_toArray _ hWf.propWf.actSeenSize hWf.propWf.actSeenLt,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.chanScoreSize hWf.propWf.chanScoreNonneg,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.chanPeakSize hWf.propWf.chanPeakNonneg,
      mkNonnegFiniteVec_toArray _ _ hWf.propWf.varScoreSize hWf.propWf.varScoreNonneg,
      strictFinVec_toArray_eq _ hWf.propWf.topChansSize hWf.propWf.topChansLt,
      strictFinVec_toArray_eq _ hWf.propWf.topVarChansSize hWf.propWf.topVarChansLt,
      satTopVarCount_of_lt hWf.propWf.topVarCountLt]
    rfl
  · exact csluPrevToRecord_ofWellFormed s.prev hWf.prevWf

theorem CsluSnapshot.ofState_wellFormed_some (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) :
    ∃ snap, CsluSnapshot.ofState w s = some snap ∧ CsluStateEquiv w (snap.toState w) s :=
  ⟨CsluSnapshot.ofWellFormed w s hWf,
    CsluSnapshot.ofState_ofWellFormed w s hWf,
    CsluSnapshot.toState_ofWellFormed_equiv w s hWf⟩

private theorem satFinVec_eq_of_min {k m n : Nat} (f : Nat → Fin k)
    (hf : ∀ x y, min m x = min m y → f x = f y)
    (a1 a2 : Array Nat) (h1 : a1.size = n) (h2 : a2.size = n)
    (hEq : ∀ (i : Nat), min m (a1[i]?.getD 0) = min m (a2[i]?.getD 0)) :
    (Vector.ofFn fun i : Fin n => f (a1[i.val]'(h1.symm ▸ i.isLt))) =
    (Vector.ofFn fun i : Fin n => f (a2[i.val]'(h2.symm ▸ i.isLt))) := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have hAi := hEq i
  rw [Array.getElem?_eq_getElem (h1.symm ▸ hi), Array.getElem?_eq_getElem (h2.symm ▸ hi)] at hAi
  exact hf _ _ hAi

theorem CsluSnapshot.ofWellFormed_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (hWf1 : WellFormedState w s1) (hWf2 : WellFormedState w s2)
    (hEq : CsluStateEquiv w s1 s2) :
    CsluSnapshot.ofWellFormed w s1 hWf1 = CsluSnapshot.ofWellFormed w s2 hWf2 := by
  have hOf1 := CsluSnapshot.ofState_ofWellFormed w s1 hWf1
  have hOf2 := CsluSnapshot.ofState_ofWellFormed w s2 hWf2
  apply Option.some.inj
  rw [← hOf1, ← hOf2]
  unfold CsluSnapshot.ofState
  rw [hEq.baseSeedEq, hEq.actRngEq, hEq.stepCountEq, hEq.gtP0Eq, hEq.gtP1Eq, hEq.sigmaREq,
    hEq.sparseEq, hEq.crossEq, hEq.headEq, hEq.memHeadEq, hEq.propEq, hEq.prevEq]
  have hStEq : statsOfUnitStats? s1.stats = statsOfUnitStats? s2.stats := by
    unfold statsOfUnitStats? agesToVector?
    rw [hEq.statsEq.fMeanEq, hEq.statsEq.fVarEq, hEq.statsEq.rankUtilEq,
      dite_eq_left hWf1.statsWf.unitAgeSize, dite_eq_left hWf2.statsWf.unitAgeSize]
    have hV := satFinVec_eq_of_min satMaturity (fun _ _ h => Fin.ext h)
      s1.stats.unitAge s2.stats.unitAge hWf1.statsWf.unitAgeSize hWf2.statsWf.unitAgeSize
      hEq.statsEq.unitAgeEq
    rw [hV]
  have hMemEq : recOfState? s1.mem = recOfState? s2.mem := by
    unfold recOfState? recDynOfState? recWiringOfState?
    rw [hEq.memEq.paramsEq, hEq.memEq.tracesEq, hEq.memEq.hCurEq, hEq.memEq.hPrevEq,
      hEq.memEq.hMeanEq, hEq.memEq.hVarEq, hEq.memEq.recUtilEq,
      hEq.memEq.inIdxEq, hEq.memEq.slotUtilEq, hEq.memEq.recResetCntEq,
      admitSatFinVec?_self satRecAge _ hWf1.recWf.recAgeSize,
      admitSatFinVec?_self satRecAge _ hWf2.recWf.recAgeSize,
      admitSatFinVec?_self satSlotAge _ hWf1.recWf.slotAgeSize,
      admitSatFinVec?_self satSlotAge _ hWf2.recWf.slotAgeSize]
    have hV1 := satFinVec_eq_of_min satRecAge (fun _ _ h => Fin.ext h)
      s1.mem.dyn.recAge s2.mem.dyn.recAge hWf1.recWf.recAgeSize hWf2.recWf.recAgeSize
      hEq.memEq.recAgeEq
    have hV2 := satFinVec_eq_of_min satSlotAge (fun _ _ h => Fin.ext h)
      s1.mem.wiring.slotAge s2.mem.wiring.slotAge hWf1.recWf.slotAgeSize hWf2.recWf.slotAgeSize
      hEq.memEq.slotAgeEq
    rw [hV1, hV2]
  rw [hStEq, hMemEq]

@[expose, noinline] def csluSnapshotInit (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    CsluSnapshot w :=
  CsluSnapshot.ofWellFormed w (csluWireFactory.init w seed) (csluWireInit_wellFormed w seed)

@[expose, noinline] def csluSnapshotStep (w : Acorn.Wire.WireInterface)
    (snap : CsluSnapshot w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × CsluSnapshot w :=
  let st := snap.toState w
  let res := csluStep w st percept
  (res.1, CsluSnapshot.ofWellFormed w res.2
    (csluStep_preserves_wellFormed w st percept (snap.toState_wellFormed w)))

theorem csluSnapshotInit_equiv (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    CsluStateEquiv w ((csluSnapshotInit w seed).toState w) (csluWireFactory.init w seed) :=
  CsluSnapshot.toState_ofWellFormed_equiv w (csluWireFactory.init w seed)
    (csluWireInit_wellFormed w seed)

private theorem csluPrevOfWellFormed_eq_none {actCount : Nat}
    (pr : Option (CsluPrevRecord actCount)) (hPr : WellFormedPrev actCount pr) (hN : pr = none) :
    csluPrevOfWellFormed pr hPr = none := by
  cases pr with
  | none => rfl
  | some _ => cases hN

private theorem csluPrevOfWellFormed_isSome {actCount : Nat}
    (pr : Option (CsluPrevRecord actCount)) (hPr : WellFormedPrev actCount pr) (hS : pr.isSome = true) :
    (csluPrevOfWellFormed pr hPr).isSome = true := by
  cases pr with
  | none => cases hS
  | some _ => rfl

theorem csluSnapshotInit_prev_none (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (csluSnapshotInit w seed).prev = none := by
  unfold csluSnapshotInit CsluSnapshot.ofWellFormed
  dsimp only
  refine csluPrevOfWellFormed_eq_none _ _ ?_
  rw [csluWireFactory_init_eq, CsluState.initial]
  exact (CsluState.initialWith_sizes defaultCsluOps w (Config.forWire w) seed).2.1

theorem csluSnapshotInit_stepCount (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (csluSnapshotInit w seed).coreMeta.2.2.1 = ⟨0, by decide⟩ := by
  apply Fin.ext
  unfold csluSnapshotInit CsluSnapshot.ofWellFormed
  dsimp only
  have hS : (csluWireFactory.init w seed).stepCount = 0 := by
    rw [csluWireFactory_init_eq, CsluState.initial]
    exact (CsluState.initialWith_sizes defaultCsluOps w (Config.forWire w) seed).1
  rw [hS]; rfl

theorem csluSnapshotStep_legal (w : Acorn.Wire.WireInterface) (snap : CsluSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (csluSnapshotStep w snap percept).1 :=
  csluStep_legal w (snap.toState w) percept

theorem csluSnapshotStep_prev_isSome (w : Acorn.Wire.WireInterface) (snap : CsluSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluSnapshotStep w snap percept).2.prev.isSome = true := by
  unfold csluSnapshotStep CsluSnapshot.ofWellFormed
  dsimp only
  exact csluPrevOfWellFormed_isSome _ _ (csluStep_prev_isSome w (snap.toState w) percept)

theorem csluSnapshotStep_stepCount (w : Acorn.Wire.WireInterface) (snap : CsluSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluSnapshotStep w snap percept).2.coreMeta.2.2.1 =
      satStepCount (snap.coreMeta.2.2.1.val + 1) := by
  apply Fin.ext
  unfold csluSnapshotStep CsluSnapshot.ofWellFormed
  dsimp only
  have hS := csluStep_stepCount w (snap.toState w) percept
  change (satStepCount (csluStep w (snap.toState w) percept).2.stepCount).val = _
  rw [hS]; rfl

theorem csluSnapshotStep_equiv (w : Acorn.Wire.WireInterface) (snap : CsluSnapshot w)
    (s : WireState w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hEq : CsluStateEquiv w (snap.toState w) s) :
    (csluSnapshotStep w snap percept).1 = (csluWireFactory.step w s percept).1 ∧
    CsluStateEquiv w ((csluSnapshotStep w snap percept).2.toState w)
      (csluWireFactory.step w s percept).2 := by
  rw [csluWireFactory_step_eq]
  have hStep := csluStep_respects_stateEquiv w (snap.toState w) s percept hEq
  have hSnapEq := CsluSnapshot.toState_ofWellFormed_equiv w
    (csluStep w (snap.toState w) percept).2
    (csluStep_preserves_wellFormed w (snap.toState w) percept (snap.toState_wellFormed w))
  exact ⟨hStep.1, hSnapEq.trans hStep.2⟩

end Acorn.Cslu
