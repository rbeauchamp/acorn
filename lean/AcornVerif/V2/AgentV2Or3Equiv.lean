module

public import AcornVerif.CsluOr2Or3Bisim
public import AcornAgentV2.Step

@[expose] public section

namespace AcornVerif.V2.AgentV2Or3Equiv

open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent

private theorem costedBind_val {σ α β : Type} (first : CostedWith σ α)
    (next : α → CostedWith σ β) :
    (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_val first next

section CsluEquivSection

open Acorn.R2A2Cap Acorn.Cslu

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

private theorem foldNatCosted_eq_congr {α : Type} (n : Nat) (a1 a2 : α)
    (f1 f2 : α → Nat → CostedWith CsluSite α)
    (h0 : a1 = a2) (hS : ∀ x k, (f1 x k).val = (f2 x k).val) :
    (foldNatCosted n a1 f1).val = (foldNatCosted n a2 f2).val :=
  foldNatCosted_rel Eq n a1 a2 f1 f2 h0 fun x _ k hxy => hxy ▸ hS x k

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

private theorem recForward_eq_of_recEquiv (cfg : Acorn.Cslu.Config) (r1 r2 : RecState)
    (obs : Array Binary32) (hR : CsluRecEquiv r1 r2) :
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

private theorem recLearn_equiv (cfg : Acorn.Cslu.Config) (r1 r2 : RecState)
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

private theorem recAdvanceTraces_equiv (cfg : Acorn.Cslu.Config) (r1 r2 : RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv (recAdvanceTracesCosted defaultCsluOps cfg r1 obs fwdG fwdV fwdHNext).val
      (recAdvanceTracesCosted defaultCsluOps cfg r2 obs fwdG fwdV fwdHNext).val := by
  unfold recAdvanceTracesCosted; simp only [costedBind_val, CostedWith.op_val]
  exact { hR with
    tracesEq := by rw [hR.tracesEq, hR.hCurEq, hR.inIdxEq]
    hCurEq := rfl
    hPrevEq := hR.hCurEq }

private theorem updateBankUtilitiesCslu_equiv (cfg : Acorn.Cslu.Config) (actCount : Nat)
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

private theorem findBankPoolVictim_eq (w : WireInterface) (uStart count : Nat)
    (betaNl : Array Binary32) (st1 st2 : UnitStats) (hS : CsluStatsEquiv st1 st2) :
    (findBankPoolVictimCosted defaultCsluOps (Acorn.Cslu.Config.forWire w)
      w.iface.maxActions.word.toNat uStart count betaNl st1).val =
    (findBankPoolVictimCosted defaultCsluOps (Acorn.Cslu.Config.forWire w)
      w.iface.maxActions.word.toNat uStart count betaNl st2).val := by
  unfold findBankPoolVictimCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.arrayToList_val]
  rw [hS.rankUtilEq]
  congr 1
  refine foldNatCosted_eq_congr count none none _ _ rfl fun best? idx => ?_
  simp only [CostedWith.op_val]
  have hAge : min 400 (getNat st1.unitAge (uStart + idx)) =
      min 400 (getNat st2.unitAge (uStart + idx)) := by
    rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]; exact hS.unitAgeEq (uStart + idx)
  rw [gtEligible32_age_congr (Acorn.Cslu.Config.forWire w).baseCfg rfl _ _ hAge]

private theorem runBankGtPool_stateEquiv (w : WireInterface)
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
    have hMat : (Acorn.Cslu.Config.forWire w).baseCfg.maturity = 400 := rfl
    rw [hMat]
    by_cases h1 : 400 ≤ s1.stepCount
    · have h2 : 400 ≤ s2.stepCount := (satStepCount_ge_400_eq hEq.stepCountEq).mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (400 ≤ s2.stepCount) := fun hc =>
        h1 ((satStepCount_ge_400_eq hEq.stepCountEq).mpr hc)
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
    have hVic : (findBankPoolVictimCosted defaultCsluOps s1.cfg w.iface.maxActions.word.toNat
        uStart count s1.head.betaNl s1.stats).val =
        (findBankPoolVictimCosted defaultCsluOps s2.cfg w.iface.maxActions.word.toNat
          uStart count s2.head.betaNl s2.stats).val := by
      rw [hC1, hC2, hEq.headEq]
      exact findBankPoolVictim_eq w uStart count s2.head.betaNl s1.stats s2.stats hEq.statsEq
    rw [hVic]
    cases (findBankPoolVictimCosted defaultCsluOps s2.cfg w.iface.maxActions.word.toNat
      uStart count s2.head.betaNl s2.stats).val with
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

private theorem updateSlotUtilities_equiv (cfg : Acorn.Cslu.Config) (r1 r2 : RecState)
    (x2Ema : Array Binary32) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv { r1 with wiring := (updateSlotUtilitiesCosted cfg r1 x2Ema).val }
      { r2 with wiring := (updateSlotUtilitiesCosted cfg r2 x2Ema).val } := by
  unfold updateSlotUtilitiesCosted; simp only [costedBind_val, CostedWith.op_val]
  let R : (Array Binary32 × Array Nat) → (Array Binary32 × Array Nat) → Prop :=
    fun a b => a.1 = b.1 ∧ a.2.size = csluMemSlots ∧ b.2.size = csluMemSlots ∧
      ∀ (i : Nat), min 512 (a.2[i]?.getD 0) = min 512 (b.2[i]?.getD 0)
  suffices hF : R _ _ from
    { hR with
      slotUtilEq := hF.1
      slotAgeSize1 := hF.2.1
      slotAgeSize2 := hF.2.2.1
      slotAgeEq := hF.2.2.2 }
  refine foldNatCosted_rel_apply R (cfg.memUnits * cfg.sparseFanIn)
    (r1.wiring.slotUtil, r1.wiring.slotAge) (r2.wiring.slotUtil, r2.wiring.slotAge)
    ⟨hR.slotUtilEq, hR.slotAgeSize1, hR.slotAgeSize2, hR.slotAgeEq⟩
    fun x y idx ⟨hu, hs1, hs2, hAge⟩ => by
      simp only [CostedWith.op_val]
      rw [hu, hR.inIdxEq, hR.paramsEq]
      have hInc := setNat_sat_inc_congr 512 csluMemSlots x.2 y.2 idx 1 hs1 hs2 hAge
      exact ⟨rfl, hInc.1, hInc.2.1, hInc.2.2⟩

private theorem findRewireSlot_eq (w : WireInterface) (r1 r2 : RecState)
    (prop : ProposerState) (base candCh : Nat) (hR : CsluRecEquiv r1 r2) :
    (findRewireSlotCosted defaultProposerOps (Acorn.Cslu.Config.forWire w) r1.wiring prop base candCh).val =
    (findRewireSlotCosted defaultProposerOps (Acorn.Cslu.Config.forWire w) r2.wiring prop base candCh).val := by
  unfold findRewireSlotCosted; simp only [costedBind_val, CostedWith.op_val]
  congr 1
  refine foldNatCosted_eq_congr
    (min (Acorn.Cslu.Config.forWire w).sparseFanIn (Acorn.Cslu.Config.forWire w).adaptSlots)
    none none _ _ rfl fun best? k => ?_
  simp only [CostedWith.op_val]
  rw [hR.slotUtilEq, hR.inIdxEq]
  have hAge : min 512 (getNat r1.wiring.slotAge (base + k)) =
      min 512 (getNat r2.wiring.slotAge (base + k)) := by
    rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]; exact hR.slotAgeEq (base + k)
  change (if slotRewireEligible32 (Acorn.Cslu.Config.forWire w).proposer _ = true then _ else _) =
    (if slotRewireEligible32 (Acorn.Cslu.Config.forWire w).proposer _ = true then _ else _)
  rw [slotRewireEligible32_age_congr (Acorn.Cslu.Config.forWire w).proposer rfl _ _ hAge]

private theorem recSlotRewireBatch_equiv (w : WireInterface)
    (n1 n2 : Nat) (r1 r2 : RecState) (prop : ProposerState)
    (hStep : satStepCount n1 = satStepCount n2) (hR : CsluRecEquiv r1 r2) :
    CsluRecEquiv (recSlotRewireBatchCosted defaultProposerOps (Acorn.Cslu.Config.forWire w) n1 r1 prop).val
      (recSlotRewireBatchCosted defaultProposerOps (Acorn.Cslu.Config.forWire w) n2 r2 prop).val := by
  unfold recSlotRewireBatchCosted; dsimp only
  have hH : max 1 (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  have hBs : ((n1 / 128) * 4) % max 1 (Acorn.Cslu.Config.forWire w).memUnits =
      ((n2 / 128) * 4) % max 1 (Acorn.Cslu.Config.forWire w).memUnits := by
    rw [hH]; exact satStepCount_batchStart_eq hStep
  rw [hBs]
  refine foldNatCosted_rel CsluRecEquiv (min 4 (Acorn.Cslu.Config.forWire w).memUnits) r1 r2 _ _ hR
    fun x y bi hXY => by
      simp only [costedBind_val]
      rw [hXY.inIdxEq]
      cases (proposerTopMissingCosted prop y.wiring.inIdx _ _ _).val with
      | none => simp only [CostedWith.op_val]; exact hXY
      | some newCh =>
        simp only [costedBind_val]
        rw [findRewireSlot_eq w x y prop _ newCh hXY]
        cases (findRewireSlotCosted defaultProposerOps (Acorn.Cslu.Config.forWire w) y.wiring prop _ newCh).val with
        | none => simp only [CostedWith.op_val]; exact hXY
        | some k =>
          simp only [CostedWith.op_val]; unfold rewireOneSlot
          have hSa := setNat_sat_congr 512 csluMemSlots x.wiring.slotAge y.wiring.slotAge
            ((((n2 / 128) * 4 % max 1 (Acorn.Cslu.Config.forWire w).memUnits + bi) %
              max 1 (Acorn.Cslu.Config.forWire w).memUnits) *
              (Acorn.Cslu.Config.forWire w).sparseFanIn + k) 0
            hXY.slotAgeSize1 hXY.slotAgeSize2 hXY.slotAgeEq
          exact { hXY with
            paramsEq := by rw [hXY.paramsEq]
            tracesEq := by rw [hXY.tracesEq]
            inIdxEq := by rw [hXY.inIdxEq]
            slotUtilEq := by rw [hXY.slotUtilEq]
            slotAgeSize1 := hSa.1
            slotAgeSize2 := hSa.2.1
            slotAgeEq := hSa.2.2 }

private theorem recSlotAndCrossGtStep_stateEquiv (w : WireInterface)
    (s1 s2 : CsluState w) (hEq : CsluStateEquiv w s1 s2) :
    CsluStateEquiv w (recSlotAndCrossGtStepCosted defaultProposerOps s1).val
      (recSlotAndCrossGtStepCosted defaultProposerOps s2).val := by
  have hC1 := hEq.cfg1; have hC2 := hEq.cfg2
  unfold recSlotAndCrossGtStepCosted; simp only [costedBind_val, CostedWith.ite_val]
  have hWr : CsluRecEquiv
      { s1.mem with wiring := (updateSlotUtilitiesCosted s1.cfg s1.mem s1.prop.traces.x2Ema).val }
      { s2.mem with wiring := (updateSlotUtilitiesCosted s2.cfg s2.mem s2.prop.traces.x2Ema).val } := by
    rw [hC1, hC2, hEq.propEq]
    exact updateSlotUtilities_equiv (Acorn.Cslu.Config.forWire w) s1.mem s2.mem
      s2.prop.traces.x2Ema hEq.memEq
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
      have hMin : (Acorn.Cslu.Config.forWire w).proposer.minSlotAge = 512 := rfl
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
            { s1.mem with wiring := (updateSlotUtilitiesCosted (Acorn.Cslu.Config.forWire w) s1.mem s1.prop.traces.x2Ema).val }
            { s2.mem with wiring := (updateSlotUtilitiesCosted (Acorn.Cslu.Config.forWire w) s2.mem s2.prop.traces.x2Ema).val } := by
          rw [hEq.propEq]
          exact updateSlotUtilities_equiv (Acorn.Cslu.Config.forWire w) s1.mem s2.mem
            s2.prop.traces.x2Ema hEq.memEq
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

private theorem updateRecUnitStats_equiv (cfg : Acorn.Cslu.Config) (actCount : Nat)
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

private theorem findDeadRecVictim_eq (cfg : Acorn.Cslu.Config) (r1 r2 : RecState) (parity : Nat)
    (hR : CsluRecEquiv r1 r2) :
    (findDeadRecVictimCosted defaultCsluOps cfg r1.dyn parity).val =
    (findDeadRecVictimCosted defaultCsluOps cfg r2.dyn parity).val := by
  unfold findDeadRecVictimCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.arrayToList_val]
  rw [hR.recUtilEq]
  congr 1
  refine foldNatCosted_eq_congr cfg.memUnits none none _ _ rfl fun best? i => ?_
  simp only [CostedWith.op_val]
  rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]
  have hDec : decide (6000 ≤ r1.dyn.recAge[i]?.getD 0) =
      decide (6000 ≤ r2.dyn.recAge[i]?.getD 0) :=
    decide_eq_decide.mpr (min_le_iff 6000 _ _ (hR.recAgeEq i))
  rw [hDec]

private theorem resetRecUnitWeights_equiv (cfg : Acorn.Cslu.Config) (v : Nat)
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
      have hSa := setNat_sat_congr 512 csluMemSlots x.2.2.2.2.2.2.2 y.2.2.2.2.2.2.2
        (v * cfg.sparseFanIn + k) 0
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSa.1, hSa.2.1, hSa.2.2⟩

private theorem recUnitGtStep_stateEquiv (w : WireInterface)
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
    exact updateRecUnitStats_equiv (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat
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
          rw [hC1, hC2]; exact findDeadRecVictim_eq (Acorn.Cslu.Config.forWire w) r1 r2 parity hR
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
            exact resetRecUnitWeights_equiv (Acorn.Cslu.Config.forWire w) v r1 r2 _ hR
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

private theorem stepCorePostLearn_stateEquiv (w : WireInterface)
    (st2_1 st2_2 : Acorn.Cslu.WireState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : PolyAction w.iface) (qAct : Binary32)
    (hSt2 : CsluStateEquiv w st2_1 st2_2) :
    let r1 := (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w st2_1
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val
    let r2 := (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w st2_2
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val
    r1.1 = r2.1 ∧ CsluStateEquiv w r1.2 r2.2 := by
  unfold stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine ⟨trivial, ?_⟩
  have hRec3 : CsluRecEquiv
      (recAdvanceTracesCosted defaultCsluOps st2_1.cfg st2_1.mem obs fwdG fwdV fwdHNext).val
      (recAdvanceTracesCosted defaultCsluOps st2_2.cfg st2_2.mem obs fwdG fwdV fwdHNext).val := by
    rw [hSt2.cfg1, hSt2.cfg2]
    exact recAdvanceTraces_equiv (Acorn.Cslu.Config.forWire w) st2_1.mem st2_2.mem
      obs fwdG fwdV fwdHNext hSt2.memEq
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
    exact updateBankUtilitiesCslu_equiv (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat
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
  let rP0_1 := (runBankGtPoolCosted defaultCsluOps st3_1 0 (st3_1.cfg.baseCfg.bankSize / 2)
    st3_1.gtAccrualP0 false).val
  let rP0_2 := (runBankGtPoolCosted defaultCsluOps st3_2 0 (st3_2.cfg.baseCfg.bankSize / 2)
    st3_2.gtAccrualP0 false).val
  have hP0 : CsluStateEquiv w rP0_1.1 rP0_2.1 ∧ rP0_1.2.1 = rP0_2.2.1 ∧ rP0_1.2.2 = rP0_2.2.2 := by
    dsimp only [rP0_1, rP0_2]
    rw [hSt3.cfg1, hSt3.cfg2, hSt3.gtP0Eq]
    exact runBankGtPool_stateEquiv w st3_1 st3_2 0
      ((Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) st3_2.gtAccrualP0 false hSt3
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
    exact runBankGtPool_stateEquiv w st4_1 st4_2
      ((Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2)
      ((Acorn.Cslu.Config.forWire w).baseCfg.bankSize -
        (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) st4_2.gtAccrualP1 true hSt4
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

theorem csluOr2Or3Step_respects_stateEquiv (w : WireInterface)
    (s1 s2 : Acorn.Or3.CsluOr2Or3State w) (percept : PolyPercept w.iface)
    (hCslu : CsluStateEquiv w s1.cslu s2.cslu)
    (hOr2 : s1.or2 = s2.or2) (hOr3 : s1.or3 = s2.or3) :
    (Acorn.Or3.csluOr2Or3Step w s1 percept).1 = (Acorn.Or3.csluOr2Or3Step w s2 percept).1 ∧
    CsluStateEquiv w (Acorn.Or3.csluOr2Or3Step w s1 percept).2.cslu
      (Acorn.Or3.csluOr2Or3Step w s2 percept).2.cslu ∧
    (Acorn.Or3.csluOr2Or3Step w s1 percept).2.or2 =
      (Acorn.Or3.csluOr2Or3Step w s2 percept).2.or2 ∧
    (Acorn.Or3.csluOr2Or3Step w s1 percept).2.or3 =
      (Acorn.Or3.csluOr2Or3Step w s2 percept).2.or3 := by
  have hC1 := hCslu.cfg1; have hC2 := hCslu.cfg2
  have hFwd : (Acorn.Or3.csluForwardStageCosted w s1.cslu percept.obs).val =
      (Acorn.Or3.csluForwardStageCosted w s2.cslu percept.obs).val := by
    unfold Acorn.Or3.csluForwardStageCosted
    simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    have hObs : (encodeObsCosted (r2a2OpsFor defaultCsluOps s1.cslu.cfg) s1.cslu.cfg.baseCfg
        percept.obs).val =
        (encodeObsCosted (r2a2OpsFor defaultCsluOps s2.cslu.cfg) s2.cslu.cfg.baseCfg
          percept.obs).val := by
      rw [hC1, hC2]
    generalize (encodeObsCosted (r2a2OpsFor defaultCsluOps s1.cslu.cfg) s1.cslu.cfg.baseCfg
      percept.obs).val = obs1 at hObs ⊢
    generalize (encodeObsCosted (r2a2OpsFor defaultCsluOps s2.cslu.cfg) s2.cslu.cfg.baseCfg
      percept.obs).val = obs2 at hObs ⊢
    subst hObs
    have hRec : (recForwardCosted defaultCsluOps s1.cslu.cfg s1.cslu.mem obs1).val =
        (recForwardCosted defaultCsluOps s2.cslu.cfg s2.cslu.mem obs1).val := by
      rw [hC1, hC2]
      exact recForward_eq_of_recEquiv (Acorn.Cslu.Config.forWire w) s1.cslu.mem s2.cslu.mem
        obs1 hCslu.memEq
    generalize (recForwardCosted defaultCsluOps s1.cslu.cfg s1.cslu.mem obs1).val = rec1 at hRec ⊢
    generalize (recForwardCosted defaultCsluOps s2.cslu.cfg s2.cslu.mem obs1).val = rec2 at hRec ⊢
    subst hRec
    have hBank : (forwardBankCsluCosted defaultCsluOps s1.cslu obs1 rec1.2.2).val =
        (forwardBankCsluCosted defaultCsluOps s2.cslu obs1 rec1.2.2).val := by
      unfold forwardBankCsluCosted; rw [hC1, hC2, hCslu.sparseEq, hCslu.crossEq]
    generalize (forwardBankCsluCosted defaultCsluOps s1.cslu obs1 rec1.2.2).val = bk1 at hBank ⊢
    generalize (forwardBankCsluCosted defaultCsluOps s2.cslu obs1 rec1.2.2).val = bk2 at hBank ⊢
    subst hBank
    have hQ : (evalQValuesCsluCosted defaultCsluOps s1.cslu obs1 bk1.1 rec1.2.2).val =
        (evalQValuesCsluCosted defaultCsluOps s2.cslu obs1 bk1.1 rec1.2.2).val := by
      unfold evalQValuesCsluCosted; rw [hC1, hC2, hCslu.headEq, hCslu.memHeadEq]
    rw [hQ]
  have hRew : Acorn.Or3.csluOr2Or3ComputeRewCtx w s1.cslu (admitCsluOp defaultCsluOps percept.reward) =
      Acorn.Or3.csluOr2Or3ComputeRewCtx w s2.cslu (admitCsluOp defaultCsluOps percept.reward) := by
    unfold Acorn.Or3.csluOr2Or3ComputeRewCtx
    rw [hC1, hC2, hCslu.prevEq, hCslu.sigmaREq]
  unfold Acorn.Or3.csluOr2Or3Step Acorn.Or3.csluOr2Or3StepCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val,
    CostedWith.ite_val, CostedWith.pure_val]
  rw [hRew, hFwd, hOr2, hOr3]
  generalize Acorn.Or3.csluOr2Or3ComputeRewCtx w s2.cslu
    (admitCsluOp defaultCsluOps percept.reward) = rew
  generalize (Acorn.Or3.csluForwardStageCosted w s2.cslu percept.obs).val = fwd
  generalize (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) s2.or2 percept.obs).val =
    or2Pre
  generalize (Acorn.Or2.addAllocQCosted (Acorn.Or2.Or2Config.forWire w) or2Pre.1
    or2Pre.2.curFeats fwd.qBase).val = qMf
  generalize (Acorn.Or3.or3PrePlanCosted (Acorn.Or3.Or3Config.forWire w) s2.or3 or2Pre.1.chan
    or2Pre.1.prev.prevToks or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf).val = pre
  have hSel : (Acorn.Or3.csluOr2Or3SelectStageCosted w s1.cslu pre.qVals qMf percept.available).val =
      (Acorn.Or3.csluOr2Or3SelectStageCosted w s2.cslu pre.qVals qMf percept.available).val := by
    unfold Acorn.Or3.csluOr2Or3SelectStageCosted
    simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.ite_val,
      CostedWith.pure_val, CostedWith.op_val]
    rw [hC1, hC2, hCslu.actRngEq]
  rw [hSel]
  generalize (Acorn.Or3.csluOr2Or3SelectStageCosted w s2.cslu pre.qVals qMf
    percept.available).val = sel
  have hLearn :
      CsluStateEquiv w
        (Acorn.Or3.csluOr2Or3LearnStageCosted w s1.cslu or2Pre.1 or2Pre.2 rew sel).val.1
        (Acorn.Or3.csluOr2Or3LearnStageCosted w s2.cslu or2Pre.1 or2Pre.2 rew sel).val.1 ∧
      (Acorn.Or3.csluOr2Or3LearnStageCosted w s1.cslu or2Pre.1 or2Pre.2 rew sel).val.2 =
        (Acorn.Or3.csluOr2Or3LearnStageCosted w s2.cslu or2Pre.1 or2Pre.2 rew sel).val.2 := by
    unfold Acorn.Or3.csluOr2Or3LearnStageCosted
    rw [hCslu.prevEq]
    cases s2.cslu.prev with
    | none =>
      simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
      exact ⟨{ hCslu with actRngEq := rfl, prevEq := rfl }, trivial⟩
    | some pr =>
      simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
      refine ⟨?_, ?_⟩
      · unfold learnFromPrevCsluCosted
        simp only [costedBind_val, CostedWith.op_val]
        have hJ : (computeJPrevCosted defaultCsluOps s1.cslu.cfg s1.cslu.memHead.wMem
            s1.cslu.head.wNl s1.cslu.cross.gateWMem pr.base.pPre pr.base.qPre
            pr.base.action.val).val =
            (computeJPrevCosted defaultCsluOps s2.cslu.cfg s2.cslu.memHead.wMem
              s2.cslu.head.wNl s2.cslu.cross.gateWMem pr.base.pPre pr.base.qPre
              pr.base.action.val).val := by
          rw [hC1, hC2, hCslu.memHeadEq, hCslu.headEq, hCslu.crossEq]
        rw [hJ]
        exact { hCslu with
          actRngEq := rfl
          sigmaREq := rfl
          sparseEq := by rw [hC1, hC2, hCslu.sparseEq, hCslu.crossEq, hCslu.headEq]
          crossEq := by rw [hC1, hC2, hCslu.sparseEq, hCslu.crossEq, hCslu.headEq]
          headEq := by rw [hC1, hC2, hCslu.headEq, hCslu.memHeadEq]
          memHeadEq := by rw [hC1, hC2, hCslu.headEq, hCslu.memHeadEq]
          memEq := by
            rw [hC1, hC2]
            exact recLearn_equiv (Acorn.Cslu.Config.forWire w) s1.cslu.mem s2.cslu.mem _ _
              hCslu.memEq
          propEq := by rw [hC1, hC2, hCslu.propEq]
          prevEq := rfl }
      · rw [hC1, hC2]
  have hPost := stepCorePostLearn_stateEquiv w
    (Acorn.Or3.csluOr2Or3LearnStageCosted w s1.cslu or2Pre.1 or2Pre.2 rew sel).val.1
    (Acorn.Or3.csluOr2Or3LearnStageCosted w s2.cslu or2Pre.1 or2Pre.2 rew sel).val.1
    fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action sel.qMfAct
    hLearn.1
  dsimp only at hPost
  have hActPost :
      (if percept.available.allowed[(stepCorePostLearnCosted defaultCsluOps defaultProposerOps w
          (Acorn.Or3.csluOr2Or3LearnStageCosted w s1.cslu or2Pre.1 or2Pre.2 rew sel).val.1
          fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action
          sel.qMfAct).val.1] = true then
        (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w
          (Acorn.Or3.csluOr2Or3LearnStageCosted w s1.cslu or2Pre.1 or2Pre.2 rew sel).val.1
          fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action
          sel.qMfAct).val.1
      else (firstLegalCosted percept.available).val) =
      (if percept.available.allowed[(stepCorePostLearnCosted defaultCsluOps defaultProposerOps w
          (Acorn.Or3.csluOr2Or3LearnStageCosted w s2.cslu or2Pre.1 or2Pre.2 rew sel).val.1
          fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action
          sel.qMfAct).val.1] = true then
        (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w
          (Acorn.Or3.csluOr2Or3LearnStageCosted w s2.cslu or2Pre.1 or2Pre.2 rew sel).val.1
          fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre sel.action
          sel.qMfAct).val.1
      else (firstLegalCosted percept.available).val) :=
    congrArg (fun a => if percept.available.allowed[a] = true then a else
      (firstLegalCosted percept.available).val) hPost.1
  refine ⟨hActPost, { hPost.2 with cfg1 := hC1, cfg2 := hC2 }, hLearn.2, rfl⟩

theorem csluOr2Or3Step_prev_obs (w : WireInterface)
    (state : Acorn.Or3.CsluOr2Or3State w) (percept : PolyPercept w.iface) :
    (Acorn.Or3.csluOr2Or3Step w state percept).2.cslu.prev.map (·.base.obs) =
      some (encodeObsCosted (r2a2OpsFor defaultCsluOps state.cslu.cfg)
        state.cslu.cfg.baseCfg percept.obs).val := by
  unfold Acorn.Or3.csluOr2Or3Step Acorn.Or3.csluOr2Or3StepCosted
    Acorn.Or3.csluForwardStageCosted stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val, Option.map_some]

theorem csluOr2Or3Step_prev_isSome (w : WireInterface)
    (state : Acorn.Or3.CsluOr2Or3State w) (percept : PolyPercept w.iface) :
    (Acorn.Or3.csluOr2Or3Step w state percept).2.cslu.prev.isSome = true := by
  unfold Acorn.Or3.csluOr2Or3Step Acorn.Or3.csluOr2Or3StepCosted stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val, Option.isSome_some]

end CsluEquivSection

section InjectedOr3WiringWitnessSection

open Acorn.Or2 Acorn.Or3

private theorem getB32_map_replicate_zero (n j : Nat) :
    Acorn.R2A2Cap.getB32
      ((Vector.replicate n
        (⟨Binary32.zero, by decide⟩ : Acorn.DiagonalRtu.Finite32)).toArray.map (·.value)) j =
      Binary32.zero := by
  unfold Acorn.R2A2Cap.getB32
  split
  · rename_i hLt
    simp only [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_replicate]
  · rfl

private theorem foldNatRecCosted_zero_weights (ws xs : Array Binary32) (base : Nat)
    (hZero : ∀ i, Acorn.R2A2Cap.getB32 ws (base + i) = Binary32.zero) :
    ∀ (rem i : Nat) (acc : Binary64),
      (Acorn.R2A2Cap.foldNatRecCosted rem i acc fun s k =>
        let wi := Acorn.R2A2Cap.getB32 ws (base + k)
        let xi := Acorn.R2A2Cap.getB32 xs k
        let next :=
          if wi == .zero || xi == .zero then s
          else s.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op Acorn.R2A2Cap.R2A2CapSite.readoutDot next).val = acc
  | 0, _, acc => by unfold Acorn.R2A2Cap.foldNatRecCosted; exact CostedWith.op_val _ _
  | rem + 1, i, acc => by
    unfold Acorn.R2A2Cap.foldNatRecCosted
    rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
    have hWi : (Acorn.R2A2Cap.getB32 ws (base + i) == Binary32.zero) = true := by
      rw [hZero i]; decide
    simp only [hWi, Bool.true_or, ↓reduceIte]
    exact foldNatRecCosted_zero_weights ws xs base hZero rem (i + 1) acc

private theorem dotWideCosted_zero_weights (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (hZero : ∀ i, Acorn.R2A2Cap.getB32 ws (base + i) = Binary32.zero) :
    (Acorn.Cslu.dotWideCosted ws xs count base init64).val = init64 :=
  foldNatRecCosted_zero_weights ws xs base hZero count 0 init64

private theorem evalQValues_fallback_or3Witness (seed : UInt64)
    (obs feats hNext : Array Binary32) :
    (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps
      ((fallbackCsluSnapshot or3WitnessWire seed).toState or3WitnessWire)
      obs feats hNext).val = or3WitnessQMf := by
  let st := (fallbackCsluSnapshot or3WitnessWire seed).toState or3WitnessWire
  have hBiasZero : ∀ j, Acorn.R2A2Cap.getB32 st.head.wBias j = Binary32.zero := fun j =>
    getB32_map_replicate_zero _ j
  have hLinZero : ∀ j, Acorn.R2A2Cap.getB32 st.head.wLin j = Binary32.zero := fun j =>
    getB32_map_replicate_zero _ j
  have hNlZero : ∀ j, Acorn.R2A2Cap.getB32 st.head.wNl j = Binary32.zero := fun j =>
    getB32_map_replicate_zero _ j
  have hMemZero : ∀ j, Acorn.R2A2Cap.getB32 st.memHead.wMem j = Binary32.zero := fun j =>
    getB32_map_replicate_zero _ j
  have hQ0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Conversion.narrow (Conversion.widen
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero))) = Binary32.zero := by
    decide
  change (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps st obs feats hNext).val =
    #[Binary32.zero, Binary32.zero]
  unfold Acorn.Cslu.evalQValuesCsluCosted Acorn.R2A2Cap.foldNatCosted
  change (Acorn.R2A2Cap.foldNatRecCosted 2 0 (Array.mkEmpty 2) _).val =
    #[Binary32.zero, Binary32.zero]
  simp only [Acorn.R2A2Cap.foldNatRecCosted, CostedWith.charge_val, costedBind_val,
    CostedWith.op_val, hBiasZero,
    dotWideCosted_zero_weights _ _ _ _ _ (fun i => hLinZero _),
    dotWideCosted_zero_weights _ _ _ _ _ (fun i => hNlZero _),
    dotWideCosted_zero_weights _ _ _ _ _ (fun i => hMemZero _),
    hQ0]
  rfl

private def activeWitnessSeed : UInt64 := 0

private theorem or3WitnessMask_firstLegal :
    or3WitnessMask.firstLegal = ⟨0, by decide⟩ := by
  rw [← Acorn.R2A2Cap.firstLegalCosted_val]
  unfold Acorn.R2A2Cap.firstLegalCosted
  rw [costedBind_val]
  have hFind : (Acorn.R2A2Cap.findLegalRecCosted or3WitnessMask.allowed
      or3WitnessWire.iface.maxActions.word.toNat 0).val = some ⟨0, by decide⟩ := by
    change (Acorn.R2A2Cap.findLegalRecCosted or3WitnessMask.allowed 2 0).val = some ⟨0, by decide⟩
    unfold Acorn.R2A2Cap.findLegalRecCosted
    have h0 : or3WitnessMask.allowed[0] = true := rfl
    have hLt : 0 < or3WitnessWire.iface.maxActions.word.toNat := by decide
    simp only [CostedWith.charge_val, h0, ↓reduceIte]
    rw [dite_eq_left hLt, CostedWith.op_val]
  rw [hFind, CostedWith.op_val]

private theorem select_or3Witness_zero_eq_0 :
    (Acorn.R2A2Cap.selectActionRawCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire or3WitnessWire))
      (Acorn.Cslu.Config.forWire or3WitnessWire).baseCfg
      #[Binary32.zero, Binary32.zero] or3WitnessMask
      (Acorn.Rng.Xoshiro256.seed activeWitnessSeed)).val.1 = ⟨0, by decide⟩ := by
  unfold Acorn.R2A2Cap.selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val, Acorn.R2A2Cap.firstLegalCosted_val,
    Acorn.R2A2Cap.foldNatCosted_val, or3WitnessMask_firstLegal]
  decide

private theorem select_or3Witness_one_eq_1 :
    (Acorn.R2A2Cap.selectActionRawCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire or3WitnessWire))
      (Acorn.Cslu.Config.forWire or3WitnessWire).baseCfg
      #[Binary32.zero, Binary32.one] or3WitnessMask
      (Acorn.Rng.Xoshiro256.seed activeWitnessSeed)).val.1 = ⟨1, by decide⟩ := by
  unfold Acorn.R2A2Cap.selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val, Acorn.R2A2Cap.firstLegalCosted_val,
    Acorn.R2A2Cap.foldNatCosted_val, or3WitnessMask_firstLegal]
  decide

private def activeWitnessZKey : UInt64 :=
  Acorn.Rng.mix64 0x517cc1b727220a95

private def activeWitnessNodeIdx : Nat :=
  ((activeWitnessZKey &&& (max 1 (Or3Config.forWire or3WitnessWire).nSets - 1).toUInt64).toNat %
    max 1 (Or3Config.forWire or3WitnessWire).nSets) * nWays

private theorem activeWitnessNodeIdx_lt :
    activeWitnessNodeIdx < (Or3Config.forWire or3WitnessWire).nStates := by
  decide

private theorem activeWitnessEdge1_lt :
    activeWitnessNodeIdx * (Or3Config.forWire or3WitnessWire).actCount + 1 <
      nEdgesFor or3WitnessWire.iface.maxActions.word.toNat := by
  decide

private def activeWitnessOr3 : Or3State :=
  let base := or3Init or3WitnessWire
  let e1 := activeWitnessNodeIdx * (Or3Config.forWire or3WitnessWire).actCount + 1
  { disc := { base.disc with ctrlChans := #[0] }
    nodes :=
      { base.nodes with
        compositeControllable := true
        nodeKey := setU64 base.nodes.nodeKey activeWitnessNodeIdx activeWitnessZKey
        nodeGen := setU32 base.nodes.nodeGen activeWitnessNodeIdx 1 }
    edges :=
      { base.edges with
        edgeHasNext := setU8 base.edges.edgeHasNext e1 2
        edgeDetProb := Acorn.R2A2Cap.setB32 base.edges.edgeDetProb e1 Binary32.one
        edgeVisits := setU8 base.edges.edgeVisits e1 1
        edgeQ0 := Acorn.R2A2Cap.setB32 base.edges.edgeQ0 e1 Binary32.one }
    fifo := { base.fifo with stepIdx := (or3MinEvalSeen + 1).toUInt64 } }

private theorem or3Init_stepIdx_eq (w : WireInterface) :
    (or3Init w).fifo.stepIdx = 0 := by
  unfold or3Init or3InitCosted or3InitFifoCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem activeWitnessOr3_wf : Or3WellFormed or3WitnessWire activeWitnessOr3 := by
  have hBase := or3Init_wellFormed or3WitnessWire
  have hStep : ((or3MinEvalSeen + 1).toUInt64).toNat = 17 := by decide
  have hStepMono : (or3Init or3WitnessWire).fifo.stepIdx.toNat ≤
      activeWitnessOr3.fifo.stepIdx.toNat := by
    change (or3Init or3WitnessWire).fifo.stepIdx.toNat ≤ ((or3MinEvalSeen + 1).toUInt64).toNat
    rw [or3Init_stepIdx_eq, hStep]
    exact Nat.zero_le _
  have hDiscMono := discover_wf_mono hStepMono hBase.discWf
  have hNodesMono := nodes_wf_mono hStepMono hBase.nodesWf
  have hNotLe : ¬ (activeWitnessOr3.fifo.stepIdx.toNat ≤ or3MinEvalSeen) := by
    change ¬ (((or3MinEvalSeen + 1).toUInt64).toNat ≤ or3MinEvalSeen)
    rw [hStep]
    unfold or3MinEvalSeen minEvalSeen
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { hDiscMono with
        ctrlChansLe := by decide
        ctrlChansValid := by
          intro i hi
          have hi0 : i = 0 := by simp [activeWitnessOr3] at hi; omega
          subst hi0
          change (0 : UInt16).toNat < cMax
          decide
        ctrlChansIdle := fun hLe => absurd hLe hNotLe
        activeHashIdle := fun hLe => absurd hLe hNotLe }
  · exact
      { hNodesMono with
        compositeIdle := fun hLe => absurd hLe hNotLe
        nodeKeySize := (setU64_size _ _ _).trans hNodesMono.nodeKeySize
        nodeGenSize := (setU32_size _ _ _).trans hNodesMono.nodeGenSize }
  · exact
      { hBase.edgesWf with
        edgeHasNextSize := (setU8_size _ _ _).trans hBase.edgesWf.edgeHasNextSize
        edgeHasNextValid := or3ArrayAll_setU8 hBase.edgesWf.edgeHasNextValid _ (by decide)
        edgeDetProbSize := (Acorn.R2A2Cap.setB32_size _ _ _).trans hBase.edgesWf.edgeDetProbSize
        edgeDetProbNonneg := or2ArrayAll_setB32 hBase.edgesWf.edgeDetProbNonneg _ or3One32_nonneg
        edgeVisitsSize := (setU8_size _ _ _).trans hBase.edgesWf.edgeVisitsSize
        edgeVisitsValid := or3ArrayAll_setU8 hBase.edgesWf.edgeVisitsValid _ (by decide)
        edgeQ0Size := (Acorn.R2A2Cap.setB32_size _ _ _).trans hBase.edgesWf.edgeQ0Size
        edgeQ0Finite := or2ArrayAll_setB32 hBase.edgesWf.edgeQ0Finite _ (by decide) }
  · exact
      { hBase.fifoWf with
        hasPrevIdle := fun hLe => absurd hLe hNotLe }

private def injectedOr3WiringWitnessState : Acorn.V2.Agent.WireState or3WitnessWire :=
  let initSt := v2WireFactory.init or3WitnessWire activeWitnessSeed
  { initSt with
    cslu := fallbackCsluSnapshot or3WitnessWire activeWitnessSeed
    or2 := ⟨or2Init or3WitnessWire 0, or2Init_wellFormed or3WitnessWire 0⟩
    or3 := ⟨activeWitnessOr3, activeWitnessOr3_wf⟩ }

private def activeWitnessPercept : PolyPercept or3WitnessWire.iface where
  obs :=
    { tokens := []
      tokensBounded := by decide
      scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
      scalarMask := Vector.replicate 0 false }
  available := or3WitnessMask
  reward := Binary32.zero
  signals := Vector.replicate 0 Binary32.zero

private theorem or2FoldNatCosted_zero {α : Type} (init : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatCosted 0 init f).val = init := by
  unfold or2FoldNatCosted or2FoldNatRecCosted; exact CostedWith.op_val _ _

private theorem activeWitness_or2_curFeats_empty :
    (or2PreLearnCosted (Or2Config.forWire or3WitnessWire)
      (or2Init or3WitnessWire 0) activeWitnessPercept.obs).val.2.curFeats = #[] ∧
    (or2PreLearnCosted (Or2Config.forWire or3WitnessWire)
      (or2Init or3WitnessWire 0) activeWitnessPercept.obs).val.2.curScal = #[] := by
  have hAdmC : (or2Init or3WitnessWire 0).chan.admittedChans = #[] := by
    unfold or2Init or2InitCosted or2InitChanBankCosted
    simp only [costedBind_val, CostedWith.op_val]
    rfl
  have hAdmP : (or2Init or3WitnessWire 0).pair.admittedPairs = #[] := by
    unfold or2Init or2InitCosted or2InitPairBankCosted
    simp only [costedBind_val, CostedWith.op_val]
    rfl
  unfold or2PreLearnCosted extractScalarsCosted registerTokensCosted extractActiveFeatsCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.foldl_val]
  have hToks : activeWitnessPercept.obs.tokens = [] := rfl
  have hSc : (Or2Config.forWire or3WitnessWire).scalCount = 0 := rfl
  rw [hToks, hSc, or2FoldNatCosted_zero]
  simp only [List.foldl_nil]
  refine ⟨?_, rfl⟩
  unfold extractSingleFeatsCosted extractPairFeatsCosted
  simp only [hAdmC, hAdmP, Array.size_empty, Nat.min_zero, or2FoldNatCosted_zero]
  rfl

private theorem getU32_setU32_self (arr : Array UInt32) (idx : Nat) (v : UInt32)
    (hLt : idx < arr.size) : getU32 (setU32 arr idx v) idx = v := by
  unfold getU32 setU32
  rw [dite_eq_left hLt, dite_eq_left (by rw [Array.size_set]; exact hLt), Array.getElem_set_self]

private theorem getU64_setU64_self (arr : Array UInt64) (idx : Nat) (v : UInt64)
    (hLt : idx < arr.size) : getU64 (setU64 arr idx v) idx = v := by
  unfold getU64 setU64
  rw [dite_eq_left hLt, dite_eq_left (by rw [Array.size_set]; exact hLt), Array.getElem_set_self]

private theorem getB32_setB32_self (arr : Array Binary32) (idx : Nat) (v : Binary32)
    (hLt : idx < arr.size) : Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.setB32 arr idx v) idx = v := by
  unfold Acorn.R2A2Cap.getB32 Acorn.R2A2Cap.setB32
  rw [dite_eq_left hLt, dite_eq_left (by rw [Array.size_set]; exact hLt), Array.getElem_set_self]

private theorem getB32_setB32_ne (arr : Array Binary32) (idx j : Nat) (v : Binary32)
    (hNe : j ≠ idx) :
    Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.setB32 arr idx v) j = Acorn.R2A2Cap.getB32 arr j := by
  unfold Acorn.R2A2Cap.getB32 Acorn.R2A2Cap.setB32
  split
  · rename_i hIdx
    by_cases hJ : j < arr.size
    · rw [dite_eq_left (by rw [Array.size_set]; exact hJ), dite_eq_left hJ,
        Array.getElem_set_ne hIdx hJ (Ne.symm hNe)]
    · rw [dite_eq_right (by rw [Array.size_set]; exact hJ), dite_eq_right hJ]
  · rfl

private theorem getB32_replicate_zero (n j : Nat) :
    Acorn.R2A2Cap.getB32 (Array.replicate n Binary32.zero) j = Binary32.zero := by
  unfold Acorn.R2A2Cap.getB32
  split
  · exact Array.getElem_replicate _
  · rfl

private theorem getCtrlChan_replicate_empty (n j : Nat) :
    getCtrlChan (Array.replicate n Or3CtrlChan.empty) j = Or3CtrlChan.empty := by
  unfold getCtrlChan
  split
  · exact Array.getElem_replicate _
  · rfl

private theorem or3FoldNatCosted_zero_gen {α : Type} (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted 0 init f).val = init := by
  unfold or3FoldNatCosted or3FoldNatRecCosted; exact CostedWith.op_val _ _

private theorem activeWitness_or3PrePlan_qVals
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hCurScal : cur.curScal = #[]) :
    (or3PrePlanCosted (Or3Config.forWire or3WitnessWire) activeWitnessOr3
      chan prevToks cur false 0 Binary32.zero #[Binary32.zero, Binary32.zero]).val.qVals =
      #[Binary32.zero, Binary32.one] := by
  have hBase := or3Init_wellFormed or3WitnessWire
  have hKey : (computeStateKeyCosted chan.chans activeWitnessOr3.disc.ctrl
      cur.curPresent cur.curSlotVal activeWitnessOr3.disc.ctrlChans
      activeWitnessOr3.disc.activeSetHash).val = activeWitnessZKey := by
    have hCtrl : activeWitnessOr3.disc.ctrl = Array.replicate cMax Or3CtrlChan.empty := by
      unfold activeWitnessOr3 or3Init or3InitCosted or3InitDiscoverCosted
      simp only [costedBind_val, CostedWith.op_val, or3ReplicateArrayCosted_val]
    have hAsh : activeWitnessOr3.disc.activeSetHash = 0 := by
      unfold activeWitnessOr3 or3Init or3InitCosted or3InitDiscoverCosted
      simp only [costedBind_val, CostedWith.op_val]
    have hCC : activeWitnessOr3.disc.ctrlChans = #[0] := rfl
    unfold computeStateKeyCosted
    rw [hCtrl, hAsh, hCC]
    simp only [costedBind_val, CostedWith.op_val]
    change Acorn.Rng.mix64 (or3FoldNatCosted 1 (0x517cc1b727220a95 ^^^ 0) _).val = activeWitnessZKey
    unfold or3FoldNatCosted
    have hGet0 : (getU16 #[0] 0).toNat = 0 := by decide
    have hInF : Or3CtrlChan.empty.inState = false := rfl
    simp only [or3FoldNatRecCosted, CostedWith.charge_val, costedBind_val, CostedWith.op_val,
      hGet0, getCtrlChan_replicate_empty, hInF, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    decide
  have hGraphGen : activeWitnessOr3.nodes.graphGen = 1 := by
    unfold activeWitnessOr3 or3Init or3InitCosted or3InitNodesCosted
    simp only [costedBind_val, CostedWith.op_val]
  have hNodeGen : getU32 activeWitnessOr3.nodes.nodeGen activeWitnessNodeIdx = 1 :=
    getU32_setU32_self _ _ _ (hBase.nodesWf.nodeGenSize.symm ▸ activeWitnessNodeIdx_lt)
  have hNodeKey : getU64 activeWitnessOr3.nodes.nodeKey activeWitnessNodeIdx = activeWitnessZKey :=
    getU64_setU64_self _ _ _ (hBase.nodesWf.nodeKeySize.symm ▸ activeWitnessNodeIdx_lt)
  have hNodeRVar : Acorn.R2A2Cap.getB32 activeWitnessOr3.nodes.nodeRVar activeWitnessNodeIdx =
      Binary32.zero := by
    have hRV : activeWitnessOr3.nodes.nodeRVar =
        Array.replicate (Or3Config.forWire or3WitnessWire).nStates Binary32.zero := by
      unfold activeWitnessOr3 or3Init or3InitCosted or3InitNodesCosted
      simp only [costedBind_val, CostedWith.op_val, or3ReplicateArrayCosted_val]
    rw [hRV]
    exact getB32_replicate_zero _ _
  have hScan : (scanNodeWays activeWitnessOr3.nodes activeWitnessNodeIdx activeWitnessZKey).hit = true ∧
      (scanNodeWays activeWitnessOr3.nodes activeWitnessNodeIdx activeWitnessZKey).hitWay = 0 := by
    unfold scanNodeWays
    have hOneLe : ((1 : UInt32) ≤ 1) := by decide
    simp only [Nat.add_zero, hGraphGen, hNodeGen, hNodeKey, hOneLe, ↓reduceIte, beq_self_eq_true]
    exact ⟨rfl, rfl⟩
  have hNode :
      let na := (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
        activeWitnessOr3.nodes activeWitnessOr3.edges activeWitnessOr3.fifo.stepIdx
        activeWitnessZKey).val
      na.node.toNat = activeWitnessNodeIdx ∧
      na.nodes.compositeControllable = true ∧
      Acorn.R2A2Cap.getB32 na.nodes.nodeRVar activeWitnessNodeIdx = Binary32.zero ∧
      na.edges = activeWitnessOr3.edges := by
    dsimp only
    unfold findOrAllocNodeCosted
    have hBaseEq : ((activeWitnessZKey &&&
        (max 1 (Or3Config.forWire or3WitnessWire).nSets - 1).toUInt64).toNat %
        max 1 (Or3Config.forWire or3WitnessWire).nSets) * nWays = activeWitnessNodeIdx := rfl
    dsimp only
    rw [hBaseEq, CostedWith.ite_val, ite_eq_left hScan.1, CostedWith.op_val, hScan.2, Nat.add_zero]
    exact ⟨by decide, rfl, hNodeRVar, rfl⟩
  have hQ00 : Acorn.R2A2Cap.getB32 activeWitnessOr3.edges.edgeQ0
      (activeWitnessNodeIdx * 2) = Binary32.zero := by
    have hRep : (or3Init or3WitnessWire).edges.edgeQ0 =
        Array.replicate ((Or3Config.forWire or3WitnessWire).nStates *
          (Or3Config.forWire or3WitnessWire).actCount) Binary32.zero := by
      unfold or3Init or3InitCosted or3InitEdgesCosted
      simp only [costedBind_val, CostedWith.op_val, or3ReplicateArrayCosted_val]
    change Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.setB32 (or3Init or3WitnessWire).edges.edgeQ0
      (activeWitnessNodeIdx * 2 + 1) Binary32.one) (activeWitnessNodeIdx * 2) = Binary32.zero
    rw [getB32_setB32_ne _ _ _ _ (by omega), hRep]
    exact getB32_replicate_zero _ _
  have hQ01 : Acorn.R2A2Cap.getB32 activeWitnessOr3.edges.edgeQ0
      (activeWitnessNodeIdx * 2 + 1) = Binary32.one :=
    getB32_setB32_self _ _ _ (hBase.edgesWf.edgeQ0Size.symm ▸ activeWitnessEdge1_lt)
  have hEval0 : (evalEdgeQCosted 0 activeWitnessOr3.edges (activeWitnessNodeIdx * 2) #[]).val =
      Binary32.zero := by
    unfold evalEdgeQCosted
    simp only [costedBind_val, CostedWith.op_val, hQ00, or3FoldNatCosted_zero_gen]
    decide
  have hEval1 : (evalEdgeQCosted 0 activeWitnessOr3.edges (activeWitnessNodeIdx * 2 + 1) #[]).val =
      Binary32.one := by
    unfold evalEdgeQCosted
    simp only [costedBind_val, CostedWith.op_val, hQ01, or3FoldNatCosted_zero_gen]
    decide
  have hVMax : (computeVPlanMaxCosted (Or3Config.forWire or3WitnessWire)
      activeWitnessOr3.edges (activeWitnessNodeIdx * 2) #[]).val = Binary32.one := by
    unfold computeVPlanMaxCosted
    have hA : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
    have hS : (Or3Config.forWire or3WitnessWire).scalCount = 0 := rfl
    rw [hA, hS]
    simp only [costedBind_val, or3FoldNatCosted, or3FoldNatRecCosted, CostedWith.charge_val,
      CostedWith.op_val, Nat.add_zero, hEval0, hEval1]
    decide
  unfold or3PrePlanCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hKey]
  have hNotEmp : activeWitnessOr3.disc.ctrlChans.isEmpty = false := by decide
  rw [hNotEmp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold overlayPlanAndExpCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val,
    hNode.1, hNode.2.1, hNode.2.2.1, hNode.2.2.2, hCurScal]
  have hNotGe : decide ((Or3Config.forWire or3WitnessWire).nStates ≤ activeWitnessNodeIdx) = false :=
    decide_eq_false (Nat.not_le.mpr activeWitnessNodeIdx_lt)
  rw [hNotGe]
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hActCount : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  have hScalCount : (Or3Config.forWire or3WitnessWire).scalCount = 0 := rfl
  rw [hActCount, hVMax]
  have hNoExp : (!or3EvtEps.less Binary32.one) = false := by decide
  have hMark : (!or3EvtEps.less (or2AdmitNonneg32 Binary32.zero)) = true := by decide
  rw [hNoExp, hMark]
  simp only [Bool.false_eq_true, ↓reduceIte, hScalCount]
  unfold or3FoldNatCosted
  simp only [or3FoldNatRecCosted, CostedWith.charge_val, costedBind_val, CostedWith.ite_val,
    CostedWith.op_val, Nat.add_zero, hEval0, hEval1]
  decide

private theorem csluForwardStage_fallback_qBase (seed : UInt64)
    (obs : StructuredObs or3WitnessWire.iface.maxTokens or3WitnessWire.iface.maxScalars) :
    (csluForwardStageCosted or3WitnessWire
      ((fallbackCsluSnapshot or3WitnessWire seed).toState or3WitnessWire) obs).val.qBase =
      or3WitnessQMf := by
  unfold csluForwardStageCosted
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
  exact evalQValues_fallback_or3Witness seed _ _ _

private theorem stepCorePostLearnCosted_fst (w : WireInterface)
    (cslu : Acorn.Cslu.WireState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : PolyAction w.iface) (qAct : Binary32) :
    (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
      w cslu obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val.1 = act := by
  unfold Acorn.Cslu.stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem stepCoreUpdateCsluCosted_fst (w : WireInterface)
    (cslu : Acorn.Cslu.WireState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : PolyAction w.iface) (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32) :
    (Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
      w cslu obs fwdG fwdV fwdHNext feats pPre qPre act qAct rng1 rew).val.1 = act := by
  unfold Acorn.Cslu.stepCoreUpdateCsluCosted
  simp only [costedBind_val, stepCorePostLearnCosted_fst]

private theorem double_mask_ite {n : Word.Count} (m : ActionMask n)
    (x y fl : Fin n.word.toNat) (hEq : x = y) (hLeg : m.allowed[y] = true) :
    (if m.allowed[if m.allowed[x] = true then x else fl] = true then
      (if m.allowed[x] = true then x else fl)
    else fl) = y := by
  subst hEq
  simp only [hLeg, ↓reduceIte]

private theorem csluOr2Or3Step_active_act_eq_1
    (cslu0 : Acorn.Cslu.WireState or3WitnessWire)
    (hPrev : cslu0.prev = none)
    (hCfg : cslu0.cfg = Acorn.Cslu.Config.forWire or3WitnessWire)
    (hRng : cslu0.actRng = Acorn.Rng.Xoshiro256.seed activeWitnessSeed)
    (hQBase : (csluForwardStageCosted or3WitnessWire cslu0 activeWitnessPercept.obs).val.qBase =
      or3WitnessQMf) :
    (csluOr2Or3Step or3WitnessWire
      { cslu := cslu0, or2 := or2Init or3WitnessWire 0, or3 := activeWitnessOr3 }
      activeWitnessPercept).1 = ⟨1, by decide⟩ := by
  unfold csluOr2Or3Step csluOr2Or3StepCosted csluOr2Or3SelectStageCosted
    csluOr2Or3ComputeRewCtx
  simp only [costedBind_val, CostedWith.mapSite_val, CostedWith.op_val,
    CostedWith.ite_val, CostedWith.pure_val, stepCorePostLearnCosted_fst]
  rw [hPrev, hQBase]
  have hOr2Empty := activeWitness_or2_curFeats_empty
  generalize (or2PreLearnCosted (Or2Config.forWire or3WitnessWire) (or2Init or3WitnessWire 0)
    activeWitnessPercept.obs).val = or2Pre at hOr2Empty ⊢
  have hAddQ : (addAllocQCosted (Or2Config.forWire or3WitnessWire) or2Pre.1
      or2Pre.2.curFeats or3WitnessQMf).val = or3WitnessQMf := by
    unfold addAllocQCosted
    rw [CostedWith.ite_val]
    have hEmp : or2Pre.2.curFeats.isEmpty = true := by
      rw [hOr2Empty.1]; rfl
    rw [ite_eq_left hEmp, CostedWith.op_val]
  rw [hAddQ]
  have hAct : (Acorn.R2A2Cap.selectActionRawCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu0.cfg) cslu0.cfg.baseCfg
      (or3PrePlanCosted (Or3Config.forWire or3WitnessWire) activeWitnessOr3
        or2Pre.1.chan or2Pre.1.prev.prevToks or2Pre.2 false 0 Binary32.zero or3WitnessQMf).val.qVals
      activeWitnessPercept.available cslu0.actRng).val.1 = ⟨1, by decide⟩ := by
    have hPreQ := activeWitness_or3PrePlan_qVals or2Pre.1.chan or2Pre.1.prev.prevToks
      or2Pre.2 hOr2Empty.2
    have hMask : activeWitnessPercept.available = or3WitnessMask := rfl
    rw [show or3WitnessQMf = #[Binary32.zero, Binary32.zero] from rfl, hPreQ, hCfg, hRng, hMask]
    exact select_or3Witness_one_eq_1
  exact double_mask_ite activeWitnessPercept.available _ ⟨1, by decide⟩ _ hAct rfl

private theorem csluStep_active_act_eq_0
    (cslu0 : Acorn.Cslu.WireState or3WitnessWire)
    (hCfg : cslu0.cfg = Acorn.Cslu.Config.forWire or3WitnessWire)
    (hRng : cslu0.actRng = Acorn.Rng.Xoshiro256.seed activeWitnessSeed)
    (hQ : ∀ obs feats hNext,
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps cslu0 obs feats hNext).val =
        or3WitnessQMf) :
    (Acorn.Cslu.csluStep or3WitnessWire cslu0 activeWitnessPercept).1 = ⟨0, by decide⟩ := by
  rw [← Acorn.Cslu.csluStepCosted_val, Acorn.Cslu.csluStepCosted_eq,
    Acorn.Cslu.csluStepCostedWith_eq]
  unfold Acorn.Cslu.stepCoreCsluCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    stepCoreUpdateCsluCosted_fst]
  have hAct : (Acorn.R2A2Cap.selectActionRawCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu0.cfg) cslu0.cfg.baseCfg
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps cslu0
        (Acorn.R2A2Cap.encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu0.cfg)
          cslu0.cfg.baseCfg activeWitnessPercept.obs).val
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps cslu0
          (Acorn.R2A2Cap.encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu0.cfg)
            cslu0.cfg.baseCfg activeWitnessPercept.obs).val
          (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cslu0.cfg cslu0.mem
            (Acorn.R2A2Cap.encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu0.cfg)
              cslu0.cfg.baseCfg activeWitnessPercept.obs).val).val.2.2).val.1
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cslu0.cfg cslu0.mem
          (Acorn.R2A2Cap.encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu0.cfg)
            cslu0.cfg.baseCfg activeWitnessPercept.obs).val).val.2.2).val
      activeWitnessPercept.available cslu0.actRng).val.1 = ⟨0, by decide⟩ := by
    have hMask : activeWitnessPercept.available = or3WitnessMask := rfl
    rw [hQ, hCfg, hRng, hMask, show or3WitnessQMf = #[Binary32.zero, Binary32.zero] from rfl]
    exact select_or3Witness_zero_eq_0
  exact double_mask_ite activeWitnessPercept.available _ ⟨0, by decide⟩ _ hAct rfl

theorem v2WireFactory_or3_injected_wiring_responsiveness_witness :
    ∃ (st : Acorn.V2.Agent.WireState or3WitnessWire) (p : PolyPercept or3WitnessWire.iface),
      (st.cslu.toState or3WitnessWire).stepCount = 0 ∧
      st.or2.val.base.stepIdx.toNat = 0 ∧
      st.or3.val.fifo.stepIdx.toNat = 17 ∧
      or3MinEvalSeen ≤ st.or3.val.fifo.stepIdx.toNat ∧
      (v2WireFactory.step or3WitnessWire st p).1 = ⟨1, by decide⟩ ∧
      (Acorn.Cslu.csluStep or3WitnessWire (st.cslu.toState or3WitnessWire) p).1 = ⟨0, by decide⟩ ∧
      (v2WireFactory.step or3WitnessWire st p).1 ≠
        (Acorn.Cslu.csluStep or3WitnessWire (st.cslu.toState or3WitnessWire) p).1 := by
  have hCslu0 : (injectedOr3WiringWitnessState.cslu.toState or3WitnessWire).stepCount = 0 := rfl
  have hOr2_0 : injectedOr3WiringWitnessState.or2.val.base.stepIdx.toNat = 0 := by
    change (or2Init or3WitnessWire 0).base.stepIdx.toNat = 0
    unfold or2Init or2InitCosted or2InitBaseCosted
    simp only [costedBind_val, CostedWith.op_val]
    rfl
  have hOr3_17 : injectedOr3WiringWitnessState.or3.val.fifo.stepIdx.toNat = 17 := by
    change ((or3MinEvalSeen + 1).toUInt64).toNat = 17
    decide
  have hGe : or3MinEvalSeen ≤ injectedOr3WiringWitnessState.or3.val.fifo.stepIdx.toNat := by
    rw [hOr3_17]; unfold or3MinEvalSeen minEvalSeen; omega
  have hV2 :
      (v2WireFactory.step or3WitnessWire injectedOr3WiringWitnessState activeWitnessPercept).1 =
        ⟨1, by decide⟩ := by
    have hStep :
        (v2WireFactory.step or3WitnessWire injectedOr3WiringWitnessState activeWitnessPercept).1 =
        (csluOr2Or3Step or3WitnessWire
          { cslu := injectedOr3WiringWitnessState.cslu.toState or3WitnessWire
            or2 := injectedOr3WiringWitnessState.or2.val
            or3 := injectedOr3WiringWitnessState.or3.val }
          activeWitnessPercept).1 := by
      rw [v2WireFactory_step_eq, v2WireStep_eq_step]
      exact (step_csluOr2Or3_eq (AgentConfig.forWire or3WitnessWire) injectedOr3WiringWitnessState
        activeWitnessPercept.obs activeWitnessPercept.reward activeWitnessPercept.available
        activeWitnessPercept.signals).1
    rw [hStep]
    exact csluOr2Or3Step_active_act_eq_1
      ((fallbackCsluSnapshot or3WitnessWire activeWitnessSeed).toState or3WitnessWire)
      rfl rfl rfl (csluForwardStage_fallback_qBase activeWitnessSeed activeWitnessPercept.obs)
  have hCslu : (Acorn.Cslu.csluStep or3WitnessWire
      (injectedOr3WiringWitnessState.cslu.toState or3WitnessWire) activeWitnessPercept).1 =
      ⟨0, by decide⟩ :=
    csluStep_active_act_eq_0
      ((fallbackCsluSnapshot or3WitnessWire activeWitnessSeed).toState or3WitnessWire)
      rfl rfl (evalQValues_fallback_or3Witness activeWitnessSeed)
  refine ⟨injectedOr3WiringWitnessState, activeWitnessPercept,
    hCslu0, hOr2_0, hOr3_17, hGe, hV2, hCslu, ?_⟩
  rw [hV2, hCslu]
  decide

end InjectedOr3WiringWitnessSection

end AcornVerif.V2.AgentV2Or3Equiv
