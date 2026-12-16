module

public import AcornVerif.V2.CsluPerceivingInv

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluZeroObs

theorem cslu_step_noGt_perc_inIdx
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeWireInterface.iface)
    (hCfg : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hStepLt : s.stepCount < 127)
    (hAcc0 : s.gtAccrualP0 = .zero) (hAcc1 : s.gtAccrualP1 = .zero) :
    (Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p).2.mem.wiring.inIdx =
      s.mem.wiring.inIdx := by
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg
  let obs := (encodeObsCosted rOps s.cfg.baseCfg p.obs).val
  let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  let fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdBank.1
    fwdRec.2.2).val
  let sel := (@selectActionRawCosted perceivingProbeWireInterface rOps s.cfg.baseCfg qVals
    p.available s.actRng).val
  let act := if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal
  let qAct := getB32 qVals act.val
  let rew := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward
  let st2 : Acorn.Cslu.CsluState perceivingProbeWireInterface := match s.prev with
    | none => { s with actRng := sel.2 }
    | some pr =>
      let rn := applyRewNorm rOps s.cfg.baseCfg s.sigmaR rew
      (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        { s with actRng := sel.2, sigmaR := rn.1 } pr rn.2 qAct).val
  have hActLeg : p.available.allowed[act] = true := by
    dsimp only [act]; split
    · assumption
    · exact p.available.firstLegal_allowed
  have hSt2 : st2.cfg = s.cfg ∧ st2.stepCount = s.stepCount ∧ st2.gtAccrualP0 = .zero ∧
      st2.gtAccrualP1 = .zero ∧ st2.mem.wiring.inIdx = s.mem.wiring.inIdx := by
    dsimp only [st2]
    cases s.prev with
    | none => exact ⟨rfl, rfl, hAcc0, hAcc1, rfl⟩
    | some pr =>
      unfold Acorn.Cslu.learnFromPrevCsluCosted
      simp only [costedBind_val, CostedWith.op_val]
      refine ⟨trivial, trivial, hAcc0, hAcc1, ?_⟩
      unfold Acorn.Cslu.recLearnCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]
      · rw [costedBind_val, CostedWith.ite_val]
        split
        · unfold Acorn.Cslu.recLearnCoreCosted; simp only [costedBind_val, CostedWith.op_val]
        · rw [CostedWith.op_val]
  have hRec3W : (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val.wiring.inIdx = st2.mem.wiring.inIdx := by
    unfold Acorn.Cslu.recAdvanceTracesCosted; simp only [costedBind_val, CostedWith.op_val]
  have hGtZero : ∀ (st : Acorn.Cslu.CsluState perceivingProbeWireInterface)
      (uStart count : Nat) (isCross : Bool),
      st.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface →
      st.stepCount < 128 →
      (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st uStart count .zero isCross).val =
        (st, .zero, none) := by
    intro st uStart count isCross hC hLt
    unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
    have hMat : ¬ (st.cfg.baseCfg.maturity ≤ st.stepCount) := by
      rw [hC, cslu_perc_cfg_base, cfgForWire_maturity]; omega
    rw [ite_eq_right hMat]
    have hAd0 : Acorn.Cslu.admitNonneg32 Binary32.zero = .zero := by decide
    have hLt1 : Binary32.zero.less Binary32.one = true := by decide
    rw [hAd0, CostedWith.ite_val, ite_eq_left hLt1, CostedWith.op_val]
  have hSlotNo : ∀ (st : Acorn.Cslu.CsluState perceivingProbeWireInterface),
      0 < st.stepCount → st.stepCount < 128 →
      let out := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st).val
      out.stepCount = st.stepCount ∧ out.mem.wiring.inIdx = st.mem.wiring.inIdx := by
    intro st hPos hLt; dsimp only
    unfold Acorn.Cslu.recSlotAndCrossGtStepCosted; dsimp only
    rw [costedBind_val, CostedWith.ite_val]
    have hNo : decide (st.stepCount % 128 = 0) = false := decide_eq_false (by omega)
    rw [ite_eq_right (by rw [hNo]; exact Bool.false_ne_true), CostedWith.op_val]
    refine ⟨rfl, ?_⟩
    unfold Acorn.Cslu.updateSlotUtilitiesCosted; simp only [costedBind_val, CostedWith.op_val]
  have hUnitNo : ∀ (st : Acorn.Cslu.CsluState perceivingProbeWireInterface),
      st.stepCount < 128 →
      (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st).val.mem.wiring.inIdx =
        st.mem.wiring.inIdx := by
    intro st hLt
    unfold Acorn.Cslu.recUnitGtStepCosted; dsimp only
    rw [costedBind_val, CostedWith.ite_val]
    have hNo : decide (6000 ≤ st.stepCount ∧ st.stepCount % 2500 = 0) = false :=
      decide_eq_false (by omega)
    rw [ite_eq_right (by rw [hNo]; exact Bool.false_ne_true), CostedWith.op_val]
  have hPostW : (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
      fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val.2.mem.wiring.inIdx =
      st2.mem.wiring.inIdx := by
    unfold Acorn.Cslu.stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
    let rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    let st3 : Acorn.Cslu.CsluState perceivingProbeWireInterface :=
      { st2 with
        mem := rec3
        prop := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop
          obs (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdRec.1).val).val
        stats := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg 2 st2.head.wNl fwdBank.1
          rec3.dyn.hCur st2.stats).val
        stepCount := st2.stepCount + 1 }
    have hG1 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
        (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val = (st3, .zero, none) := by
      have hA0 : st3.gtAccrualP0 = .zero := hSt2.2.2.1
      rw [hA0]
      exact hGtZero st3 0 (st3.cfg.baseCfg.bankSize / 2) false (hSt2.1.trans hCfg)
        (by change st2.stepCount + 1 < 128; rw [hSt2.2.1]; omega)
    have hG2 := hGtZero { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
        (st3.cfg.baseCfg.bankSize / 2)
        (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) true (hSt2.1.trans hCfg)
        (by change st2.stepCount + 1 < 128; rw [hSt2.2.1]; omega)
    have hA1 : st3.gtAccrualP1 = .zero := hSt2.2.2.2.1
    change (match (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
        (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val with
      | (st4, acc0', rep0?) =>
        match (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
            { st4 with gtAccrualP0 := acc0' } (st3.cfg.baseCfg.bankSize / 2)
            (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val with
        | (st5, acc1', rep1?) =>
          let st6 := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps
            { st5 with gtAccrualP1 := acc1' }).val
          let st7 := (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st6).val
          st7.mem.wiring.inIdx) = st2.mem.wiring.inIdx
    rw [hG1]
    change (match (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
        { st3 with gtAccrualP0 := .zero } (st3.cfg.baseCfg.bankSize / 2)
        (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP1 true).val with
      | (st5, acc1', rep1?) =>
        let st6 := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps
          { st5 with gtAccrualP1 := acc1' }).val
        let st7 := (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st6).val
        st7.mem.wiring.inIdx) = st2.mem.wiring.inIdx
    rw [hA1, hG2]; dsimp only
    have hS6 := hSlotNo { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
      (by change 0 < st2.stepCount + 1; omega)
      (by change st2.stepCount + 1 < 128; rw [hSt2.2.1]; omega)
    have hS7 := hUnitNo _ (by rw [hS6.1]; change st2.stepCount + 1 < 128; rw [hSt2.2.1]; omega)
    exact hS7.trans (hS6.2.trans hRec3W)
  have hCore : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available rew).val =
      (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val := by
    unfold Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.stepCoreUpdateCsluCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    cases hPrev : s.prev with
    | none => dsimp only [st2]; simp only [hPrev, CostedWith.pure_val]; rfl
    | some pr => dsimp only [st2]; simp only [hPrev, costedBind_val, CostedWith.op_val]; rfl
  rw [Acorn.Cslu.csluWireFactory_step_eq, ← Acorn.Cslu.csluStepCosted_val,
    Acorn.Cslu.csluStepCosted_eq, Acorn.Cslu.csluStepCostedWith_eq]
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  cases hSC : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available rew).val with
  | mk aOut sOut =>
    have hEqP : (aOut, sOut) =
        (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
          Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
          fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val := hSC.symm.trans hCore
    have hPostA : (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val.1 = act := by
      unfold Acorn.Cslu.stepCorePostLearnCosted; simp only [costedBind_val, CostedWith.op_val]
    have hAOut : aOut = act := (congrArg Prod.fst hEqP).trans hPostA
    have hSOut : sOut = (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val.2 := congrArg Prod.snd hEqP
    subst hAOut; subst hSOut; dsimp only
    exact hPostW.trans hSt2.2.2.2.2


theorem applyParamSlice_slot_eq (k : Acorn.Cslu.ParamKind) (sc : Binary32) (count : Nat)
    (th rs : Array Binary32) (hThSz : th.size = count) (idx : Nat) (hIdx : idx < count) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg k sc count th rs).val
    out.size = count ∧
    getB32 out idx =
      let r := getB32 rs idx
      if r == .zero then getB32 th idx
      else
        let sc64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc)
        let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 th idx))
        let upd := Conversion.narrow (cur.add (sc64.mul
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
        Acorn.Cslu.defaultCsluOps.clampParam cfg k upd := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let sc64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc)
  unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted; dsimp only
  have hRec : ∀ (rem start : Nat) (arr : Array Binary32),
      start + rem = count → arr.size = count →
      (start ≤ idx → getB32 arr idx = getB32 th idx) →
      (idx < start → getB32 arr idx =
        let r := getB32 rs idx
        if r == .zero then getB32 th idx
        else
          let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 th idx))
          let upd := Conversion.narrow (cur.add (sc64.mul
            (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
          Acorn.Cslu.defaultCsluOps.clampParam cfg k upd) →
      let out := (foldNatRecCosted rem start arr fun a j =>
        let r := getB32 rs j
        let next :=
          if r == .zero then a
          else
            let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 a j))
            let upd := Conversion.narrow (cur.add (sc64.mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
            setB32 a j (Acorn.Cslu.defaultCsluOps.clampParam cfg k upd)
        CostedWith.op .sparseBackprop next).val
      out.size = count ∧
      getB32 out idx =
        let r := getB32 rs idx
        if r == .zero then getB32 th idx
        else
          let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 th idx))
          let upd := Conversion.narrow (cur.add (sc64.mul
            (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
          Acorn.Cslu.defaultCsluOps.clampParam cfg k upd := by
    intro rem; induction rem with
    | zero =>
      intro start arr hS hSz _ hDone
      unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨hSz, hDone (by omega)⟩
    | succ rem ih =>
      intro start arr hS hSz hRem hDone
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      dsimp only
      by_cases hZ : (getB32 rs start == .zero) = true
      · rw [ite_eq_left hZ]
        refine ih (start + 1) arr (by omega) hSz (fun h => hRem (by omega)) (fun h => ?_)
        by_cases hE : idx = start
        · subst hE; rw [ite_eq_left hZ]; exact hRem le_rfl
        · exact hDone (by omega)
      · rw [ite_eq_right hZ]
        refine ih (start + 1) _ (by omega) (by rw [setB32_size_eq, hSz])
          (fun h => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem (by omega))
          (fun h => ?_)
        by_cases hE : idx = start
        · subst hE
          rw [getB32_setB32_eq _ _ _ (by omega), ite_eq_right hZ, hRem le_rfl]
        · rw [getB32_setB32_ne _ _ _ _ hE]; exact hDone (by omega)
  exact hRec count 0 th (Nat.zero_add count) hThSz (fun _ => rfl)
    (fun h => absurd h (Nat.not_lt_zero _))


private theorem narrow_bound_from_add (sc th rs : Binary32)
    (hScF : sc.Finite) (hSc0 : 0 ≤ numerical32 sc) (hSc1 : numerical32 sc ≤ 1)
    (hThF : th.Finite) (hThB : |numerical32 th| ≤ 6)
    (hRsF : rs.Finite) (hRsB : |numerical32 rs| ≤ 501 / 10000) :
    let sc64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc)
    let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps th)
    let upd := Conversion.narrow (cur.add (sc64.mul
      (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rs))))
    upd.Finite ∧
    |numerical32 upd - numerical32 th| ≤ |numerical32 rs| + 1 / 100000 ∧
    (IsZero32 rs → numerical32 upd = numerical32 th) ∧
    (IsZero32 th → IsZero32 rs → IsZero32 upd) ∧
    (th = .zero → IsZero32 rs → upd = .zero) ∧
    (0 ≤ numerical32 rs → numerical32 th - 1 / 100000 ≤ numerical32 upd) ∧
    (numerical32 rs ≤ 0 → numerical32 upd ≤ numerical32 th + 1 / 100000) := by
  dsimp only
  have hAdSc : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc = sc := admit32_of_finite sc hScF
  have hAdTh : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps th = th := admit32_of_finite th hThF
  have hAdRs : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rs = rs := admit32_of_finite rs hRsF
  rw [hAdSc, hAdTh, hAdRs]
  have hWSc : (Conversion.widen sc).Finite ∧ numerical64 (Conversion.widen sc) = numerical32 sc :=
    ⟨Conversion.widen_finite sc hScF, numerical_widen_exact sc hScF⟩
  have hWTh : (Conversion.widen th).Finite ∧ numerical64 (Conversion.widen th) = numerical32 th :=
    ⟨Conversion.widen_finite th hThF, numerical_widen_exact th hThF⟩
  have hWRs : (Conversion.widen rs).Finite ∧ numerical64 (Conversion.widen rs) = numerical32 rs :=
    ⟨Conversion.widen_finite rs hRsF, numerical_widen_exact rs hRsF⟩
  have hMul := binary64_mul_finite_error _ _ hWSc.1 hWRs.1 (by
    rw [hWSc.2, hWRs.2, abs_mul, abs_of_nonneg hSc0]; nlinarith only [hSc0, hSc1, hRsB])
  have hMulB : |numerical64 ((Conversion.widen sc).mul (Conversion.widen rs))| ≤
      |numerical32 rs| + 1 / 1000000 := by
    have h1 := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen sc).mul (Conversion.widen rs)))
      (numerical32 sc * numerical32 rs)
    rw [hWSc.2, hWRs.2] at hMul
    rw [abs_mul, abs_of_nonneg hSc0] at h1
    have h2 : numerical32 sc * |numerical32 rs| ≤ |numerical32 rs| := by
      nlinarith only [hSc1, abs_nonneg (numerical32 rs)]
    linarith only [h1, hMul.2, h2]
  have hAdd := binary64_add_finite_error _ _ hWTh.1 hMul.1 (by
    rw [hWTh.2]
    have hTri := abs_add_le (numerical32 th)
      (numerical64 ((Conversion.widen sc).mul (Conversion.widen rs)))
    linarith only [hTri, hThB, hMulB, hRsB])
  have hAddB : |numerical64 ((Conversion.widen th).add
      ((Conversion.widen sc).mul (Conversion.widen rs)))| ≤ 8 := by
    have h1 := abs_le.mp hAdd.2; rw [hWTh.2] at h1
    have h2 := abs_le.mp hThB; have h3 := abs_le.mp hMulB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hRsB]
  have hAddBReal : |(numerical64 ((Conversion.widen th).add
      ((Conversion.widen sc).mul (Conversion.widen rs))) : ℝ)| ≤ 8 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hAddB
    simpa only [Rat.cast_abs, Rat.cast_ofNat] using h1
  have hNar := narrow_finite_and_error _ hAdd.1 (B := 8) (by norm_num) hAddBReal
  have hUlp : ulp _root_.Float.Model.Format.binary32
      (numerical64 ((Conversion.widen th).add
        ((Conversion.widen sc).mul (Conversion.widen rs))) : ℝ) ≤ (2 : ℝ) ^ (-20 : Int) :=
    ulp32_le_of_abs_le_zpow (k := 3) (by norm_num) (by norm_num at hAddBReal ⊢; exact hAddBReal)
  have hNarErr : |numerical32 (Conversion.narrow ((Conversion.widen th).add
      ((Conversion.widen sc).mul (Conversion.widen rs)))) -
      numerical64 ((Conversion.widen th).add
        ((Conversion.widen sc).mul (Conversion.widen rs)))| ≤ 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h2 : ulp _root_.Float.Model.Format.binary32
        (numerical64 ((Conversion.widen th).add
          ((Conversion.widen sc).mul (Conversion.widen rs))) : ℝ) / 2 ≤ 1 / 1000000 := by
      norm_num at hUlp; linarith
    exact hNar.2.trans h2
  have hME := abs_le.mp hMul.2; rw [hWSc.2, hWRs.2] at hME
  have hAE := abs_le.mp hAdd.2; rw [hWTh.2] at hAE
  have hNE := abs_le.mp hNarErr
  refine ⟨hNar.1, ?_, fun hRZ => ?_, fun hTZ hRZ => ?_, fun hTZ hRZ => ?_,
    fun hP => ?_, fun hN => ?_⟩
  · have h3 := abs_le.mp hMulB
    rw [abs_le]; constructor <;> linarith only [hNE.1, hNE.2, hAE.1, hAE.2, h3.1, h3.2]
  · have hMZ : IsZero64 ((Conversion.widen sc).mul (Conversion.widen rs)) :=
      mul64_zero_right hWSc.1 (widen_of_isZero32 hRZ)
    have hAZ := add64_zero_right hWTh.1 hMZ (by rw [hWTh.2]; linarith only [hThB])
    exact (narrow_eq_of_val hAZ.1 hThF (hThB.trans (by norm_num)) (hAZ.2.trans hWTh.2)).2
  · have hMZ : IsZero64 ((Conversion.widen sc).mul (Conversion.widen rs)) :=
      mul64_zero_right hWSc.1 (widen_of_isZero32 hRZ)
    have hAZ := add64_zero_right hWTh.1 hMZ (by rw [hWTh.2]; linarith only [hThB])
    exact ⟨hNar.1, (narrow_eq_of_val hAZ.1 hThF (hThB.trans (by norm_num))
      (hAZ.2.trans hWTh.2)).2.trans hTZ.2⟩
  · subst hTZ
    have hMZ : IsZero64 ((Conversion.widen sc).mul (Conversion.widen rs)) :=
      mul64_zero_right hWSc.1 (widen_of_isZero32 hRZ)
    have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
    have hAdd0 : PortableTrig.zero64.add ((Conversion.widen sc).mul (Conversion.widen rs)) =
        PortableTrig.zero64 := by
      rcases isZero64_cases hMZ with h0 | hN0
      · rw [h0]; decide
      · rw [hN0]; decide
    rw [hW0, hAdd0]; decide
  · have hProd : 0 ≤ numerical32 sc * numerical32 rs := mul_nonneg hSc0 hP
    linarith only [hNE.1, hAE.1, hME.1, hProd]
  · have hProd : numerical32 sc * numerical32 rs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hSc0 hN
    linarith only [hNE.2, hAE.2, hME.2, hProd]

theorem applyParamSlice_bg_le_one (sc : Binary32) (th rs : Array Binary32)
    (hScF : sc.Finite) (hSc0 : 0 ≤ numerical32 sc) (hSc1 : numerical32 sc ≤ 1)
    (hThSz : th.size = 16)
    (hTh : ∀ i, i < 16 → (getB32 th i).Finite ∧
      -55 / 10 ≤ numerical32 (getB32 th i) ∧ numerical32 (getB32 th i) ≤ 35 / 10)
    (hRs : ∀ i, i < 16 → (getB32 rs i).Finite ∧ |numerical32 (getB32 rs i)| ≤ 501 / 10000) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .gateBias sc 16 th rs).val
    out.size = 16 ∧
    ∀ i, i < 16 →
      (getB32 out i).Finite ∧
      |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤
        |numerical32 (getB32 rs i)| + 1 / 100000 ∧
      (IsZero32 (getB32 rs i) → numerical32 (getB32 out i) = numerical32 (getB32 th i)) := by
  dsimp only
  have hSz := (applyParamSlice_slot_eq .gateBias sc 16 th rs hThSz 0 (by omega)).1
  refine ⟨hSz, fun i hi => ?_⟩
  have hSl := (applyParamSlice_slot_eq .gateBias sc 16 th rs hThSz i hi).2
  rw [hSl]; dsimp only
  have hT := hTh i hi; have hR := hRs i hi
  by_cases hZ : (getB32 rs i == .zero) = true
  · rw [ite_eq_left hZ]
    exact ⟨hT.1, by rw [sub_self, abs_zero]; linarith only [abs_nonneg (numerical32 (getB32 rs i))],
      fun _ => rfl⟩
  · rw [ite_eq_right hZ]
    have hNB := narrow_bound_from_add sc (getB32 th i) (getB32 rs i) hScF hSc0 hSc1 hT.1
      (by rw [abs_le]; constructor <;> linarith only [hT.2.1, hT.2.2]) hR.1 hR.2
    set upd := Conversion.narrow ((Conversion.widen (Acorn.Cslu.admitCsluOp
      Acorn.Cslu.defaultCsluOps (getB32 th i))).add
      ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc)).mul
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rs i)))))
    have hClamp : Acorn.Cslu.defaultCsluOps.clampParam
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) .gateBias upd = upd := by
      change (admit32 upd).saturate Acorn.Cslu.defaultBgMin Acorn.Cslu.defaultBgMax = upd
      rw [admit32_of_finite upd hNB.1]
      have hU := abs_le.mp hNB.2.1
      have hLo : numerical32 Acorn.Cslu.defaultBgMin = -6 := by
        change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-21 : Int) = -6; norm_num
      have hHi : numerical32 Acorn.Cslu.defaultBgMax = 4 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = 4; norm_num
      exact (saturate32_exact Acorn.Cslu.defaultBgMin Acorn.Cslu.defaultBgMax upd
        (by decide) (by decide) (by rw [hLo, hHi]; norm_num)).2.2.2.2.2.2.2 hNB.1
        (by rw [hLo]; linarith only [hU.1, hT.2.1, hR.2])
        (by rw [hHi]; linarith only [hU.2, hT.2.2, hR.2])
    rw [hClamp]
    exact ⟨hNB.1, hNB.2.1, hNB.2.2.1⟩

theorem applyParamSlice_weight_le_one (sc : Binary32) (th rs : Array Binary32)
    (hScF : sc.Finite) (hSc0 : 0 ≤ numerical32 sc) (hSc1 : numerical32 sc ≤ 1)
    (hThSz : th.size = 256)
    (hTh : ∀ idx, idx < 256 → (getB32 th idx).Finite ∧ |numerical32 (getB32 th idx)| ≤ 1 / 2)
    (hRs : ∀ idx, idx < 256 →
      (getB32 rs idx).Finite ∧ |numerical32 (getB32 rs idx)| ≤ 501 / 10000) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg
      .weight sc 256 th rs).val
    out.size = 256 ∧
    ∀ idx, idx < 256 →
      (getB32 out idx).Finite ∧
      |numerical32 (getB32 out idx) - numerical32 (getB32 th idx)| ≤
        |numerical32 (getB32 rs idx)| + 1 / 100000 ∧
      (IsZero32 (getB32 rs idx) → numerical32 (getB32 out idx) = numerical32 (getB32 th idx)) ∧
      (IsZero32 (getB32 th idx) → IsZero32 (getB32 rs idx) → IsZero32 (getB32 out idx)) ∧
      (getB32 th idx = .zero → IsZero32 (getB32 rs idx) → getB32 out idx = .zero) ∧
      (0 ≤ numerical32 (getB32 rs idx) →
        numerical32 (getB32 th idx) - 1 / 100000 ≤ numerical32 (getB32 out idx)) ∧
      (numerical32 (getB32 rs idx) ≤ 0 →
        numerical32 (getB32 out idx) ≤ numerical32 (getB32 th idx) + 1 / 100000) := by
  dsimp only
  have hSz := (applyParamSlice_slot_eq .weight sc 256 th rs hThSz 0 (by omega)).1
  refine ⟨hSz, fun idx hidx => ?_⟩
  have hSl := (applyParamSlice_slot_eq .weight sc 256 th rs hThSz idx hidx).2
  rw [hSl]; dsimp only
  have hT := hTh idx hidx; have hR := hRs idx hidx
  by_cases hZ : (getB32 rs idx == .zero) = true
  · rw [ite_eq_left hZ]
    exact ⟨hT.1, by rw [sub_self, abs_zero]
                    linarith only [abs_nonneg (numerical32 (getB32 rs idx))],
      fun _ => rfl, fun h0 _ => h0, fun h0 _ => h0, fun _ => by linarith, fun _ => by linarith⟩
  · rw [ite_eq_right hZ]
    have hNB := narrow_bound_from_add sc (getB32 th idx) (getB32 rs idx) hScF hSc0 hSc1 hT.1
      (hT.2.trans (by norm_num)) hR.1 hR.2
    set upd := Conversion.narrow ((Conversion.widen (Acorn.Cslu.admitCsluOp
      Acorn.Cslu.defaultCsluOps (getB32 th idx))).add
      ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc)).mul
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rs idx)))))
    have hUpdB : |numerical32 upd| ≤ 10 := by
      have h1 := abs_le.mp hNB.2.1; have h2 := abs_le.mp hT.2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hR.2]
    have hClamp : Acorn.Cslu.defaultCsluOps.clampParam
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) .weight upd = upd := by
      change (admit32 upd).saturate defaultWeightBound.negate defaultWeightBound = upd
      rw [admit32_of_finite upd hNB.1]
      exact saturate_weightBound_id upd hNB.1 (hUpdB.trans (by norm_num))
    rw [hClamp]
    exact ⟨hNB.1, hNB.2.1, hNB.2.2.1, hNB.2.2.2.1, hNB.2.2.2.2.1, hNB.2.2.2.2.2.1,
      hNB.2.2.2.2.2.2⟩


end AcornVerif.V2.CsluPerceivingSteps
