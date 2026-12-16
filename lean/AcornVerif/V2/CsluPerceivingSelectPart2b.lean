module

public import AcornVerif.V2.CsluPerceivingSelectPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)

theorem updateBankBackpropCslu_zeroObs_detail
    (sp : SparseParams) (cross : Acorn.Cslu.CrossExtra) (oldWNl : Array Binary32)
    (pr : Acorn.Cslu.CsluPrevRecord 2) (td : Binary32) (bOld : ℚ)
    (_hb0 : 0 ≤ bOld) (hbHi : bOld ≤ 96 / 10000)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 1)
    (hWNl : ∀ u, u < 64 → (getB32 oldWNl (pr.base.action.val * 64 + u)).Finite ∧
      |numerical32 (getB32 oldWNl (pr.base.action.val * 64 + u))| ≤ 1)
    (hPrObs : ∀ i, getB32 pr.base.obs i = .zero)
    (hPrH : ∀ i, i < 16 → (getB32 pr.prevH i).Finite)
    (hPrP : ∀ u, u < 64 → (getB32 pr.base.pPre u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 pr.base.pPre u = .zero) ∧
      (32 ≤ u → getB32 pr.base.pPre u = .zero))
    (hPrQ : ∀ u, u < 64 → (getB32 pr.base.qPre u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 pr.base.qPre u = .zero))
    (hSizes : sp.valW.size = 512 ∧ sp.valB.size = 64 ∧ sp.gateW.size = 512 ∧
      sp.gateB.size = 64 ∧ sp.vSp.size = 64 ∧ cross.gateWMem.size = 512)
    (hValW : ∀ k, (getB32 sp.valW k).Finite ∧
      (k < 256 → |numerical32 (getB32 sp.valW k)| ≤ 1 / 4) ∧
      (256 ≤ k → |numerical32 (getB32 sp.valW k)| ≤ 2) ∧
      (∀ u, 32 ≤ u → u < 64 → getB32 sp.valW (u * 8) = Binary32.one))
    (hGateW : ∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hValB : ∀ u, u < 64 → (getB32 sp.valB u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 sp.valB u = .zero) ∧
      (u < 32 → |numerical32 (getB32 sp.valB u)| ≤ bOld) ∧
      (32 ≤ u → getB32 sp.valB u = .zero))
    (hGateB : ∀ u, u < 64 → (getB32 sp.gateB u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 sp.gateB u = .zero) ∧
      (u < 32 → |numerical32 (getB32 sp.gateB u)| ≤ bOld) ∧
      (32 ≤ u → |numerical32 (getB32 sp.gateB u)| ≤ 1 / 10))
    (hVSp : ∀ u, u < 64 → (getB32 sp.vSp u).Finite ∧ 0 ≤ numerical32 (getB32 sp.vSp u) ∧
      numerical32 (getB32 sp.vSp u) ≤ 1024)
    (hGWMem : ∀ k, (getB32 cross.gateWMem k).Finite ∧ |numerical32 (getB32 cross.gateWMem k)| ≤ 1) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let res := (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps cfg sp cross oldWNl
      pr td).val
    res.1.valW.size = 512 ∧ res.1.valB.size = 64 ∧ res.1.gateW.size = 512 ∧
    res.1.gateB.size = 64 ∧ res.1.vSp.size = 64 ∧
    res.2.pool1ValIdx = cross.pool1ValIdx ∧ res.2.gateWMem.size = 512 ∧
    (∀ k, (getB32 res.1.valW k).Finite ∧
      numerical32 (getB32 res.1.valW k) = numerical32 (getB32 sp.valW k)) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 res.1.valW (u * 8) = Binary32.one) ∧
    (∀ k, (getB32 res.1.gateW k).Finite ∧
      numerical32 (getB32 res.1.gateW k) = numerical32 (getB32 sp.gateW k)) ∧
    (∀ k, (getB32 res.2.gateWMem k).Finite ∧
      numerical32 (getB32 res.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) ∧
    (∀ u, u < 64 → (getB32 res.1.valB u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 res.1.valB u = .zero) ∧
      (u < 32 → |numerical32 (getB32 res.1.valB u)| ≤ bOld + 96 / 10000) ∧
      (32 ≤ u → getB32 res.1.valB u = .zero)) ∧
    (∀ u, u < 64 → (getB32 res.1.gateB u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 res.1.gateB u = .zero) ∧
      (u < 32 → |numerical32 (getB32 res.1.gateB u)| ≤ bOld + 96 / 10000) ∧
      (32 ≤ u → numerical32 (getB32 res.1.gateB u) = numerical32 (getB32 sp.gateB u))) ∧
    (∀ u, u < 64 → (getB32 res.1.vSp u).Finite ∧ 0 ≤ numerical32 (getB32 res.1.vSp u) ∧
      numerical32 (getB32 res.1.vSp u) ≤ 1024) := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hSpLr : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (cfg.baseCfg.etaSparse.div (Binary32.ofUInt64 (max 1 cfg.baseCfg.fanIn).toUInt64)) =
      spLrConst := by
    rw [← hCfgDef, cslu_perc_cfg_base]
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hClamp : ∀ x : Binary32, x.Finite → |numerical32 x| ≤ 10 →
      Acorn.Cslu.defaultCsluOps.clampParam cfg .weight x = x := fun x hx hB => by
    rw [← hCfgDef]
    change (admit32 x).saturate defaultWeightBound.negate defaultWeightBound = x
    rw [admit32_of_finite x hx]
    exact saturate_weightBound_id x hx (hB.trans (by norm_num))
  have hP0Fold : ∀ (u : Nat) (hu : u < 32) (stP stQ : Binary32), stP.Finite → stQ.Finite →
      ∀ (vw gw : Array Binary32), vw.size = 512 → gw.size = 512 →
      (∀ k, (getB32 vw k).Finite ∧ numerical32 (getB32 vw k) = numerical32 (getB32 sp.valW k)) →
      (∀ v, 32 ≤ v → v < 64 → getB32 vw (v * 8) = Binary32.one) →
      (∀ k, (getB32 gw k).Finite ∧ numerical32 (getB32 gw k) = numerical32 (getB32 sp.gateW k)) →
      let out := (foldNatCosted 8 (vw, gw) fun (vArr, gArr) k =>
        let idxP := (u * 17 + k * 5) % 64
        let idxQ := (u * 17 + (8 + k) * 5) % 64
        let wvNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
          ((getB32 vArr (u * 8 + k)).add (stP.mul (getB32 pr.base.obs idxP)))
        let wgNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
          ((getB32 gArr (u * 8 + k)).add (stQ.mul (getB32 pr.base.obs idxQ)))
        CostedWith.op .sparseBackprop (setB32 vArr (u * 8 + k) wvNew,
          setB32 gArr (u * 8 + k) wgNew)).val
      out.1.size = 512 ∧ out.2.size = 512 ∧
      (∀ k, (getB32 out.1 k).Finite ∧
        numerical32 (getB32 out.1 k) = numerical32 (getB32 sp.valW k)) ∧
      (∀ v, 32 ≤ v → v < 64 → getB32 out.1 (v * 8) = Binary32.one) ∧
      (∀ k, (getB32 out.2 k).Finite ∧
        numerical32 (getB32 out.2 k) = numerical32 (getB32 sp.gateW k)) := by
    intro u hu stP stQ hPF hQF vw gw hS1 hS2 hV hV1 hG
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hL : ∀ rem i (p : Array Binary32 × Array Binary32), i + rem = 8 →
        p.1.size = 512 → p.2.size = 512 →
        (∀ k, (getB32 p.1 k).Finite ∧ numerical32 (getB32 p.1 k) = numerical32 (getB32 sp.valW k)) →
        (∀ v, 32 ≤ v → v < 64 → getB32 p.1 (v * 8) = Binary32.one) →
        (∀ k, (getB32 p.2 k).Finite ∧
          numerical32 (getB32 p.2 k) = numerical32 (getB32 sp.gateW k)) →
        let out := foldNatRec rem i p (fun (vArr, gArr) k =>
          let idxP := (u * 17 + k * 5) % 64
          let idxQ := (u * 17 + (8 + k) * 5) % 64
          let wvNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
            ((getB32 vArr (u * 8 + k)).add (stP.mul (getB32 pr.base.obs idxP)))
          let wgNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
            ((getB32 gArr (u * 8 + k)).add (stQ.mul (getB32 pr.base.obs idxQ)))
          (setB32 vArr (u * 8 + k) wvNew, setB32 gArr (u * 8 + k) wgNew))
        out.1.size = 512 ∧ out.2.size = 512 ∧
        (∀ k, (getB32 out.1 k).Finite ∧
          numerical32 (getB32 out.1 k) = numerical32 (getB32 sp.valW k)) ∧
        (∀ v, 32 ≤ v → v < 64 → getB32 out.1 (v * 8) = Binary32.one) ∧
        (∀ k, (getB32 out.2 k).Finite ∧
          numerical32 (getB32 out.2 k) = numerical32 (getB32 sp.gateW k)) := by
      intro rem; induction rem with
      | zero => intro _ p _ h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
      | succ rem ih =>
        intro i p hSum h1 h2 h3 h4 h5
        unfold foldNatRec; dsimp only
        have hSZP := b32_mul_signedZero_eq stP (getB32 pr.base.obs ((u * 17 + i * 5) % 64)) hPF
          (Or.inl (hPrObs _))
        have hSZQ := b32_mul_signedZero_eq stQ (getB32 pr.base.obs ((u * 17 + (8 + i) * 5) % 64))
          hQF (Or.inl (hPrObs _))
        have hOldV := h3 (u * 8 + i); have hOldG := h5 (u * 8 + i)
        have hVAbs : |numerical32 (getB32 p.1 (u * 8 + i))| ≤ 2 := by
          rw [hOldV.2]; exact ((hValW _).2.1 (by omega)).trans (by norm_num)
        have hGAbs : |numerical32 (getB32 p.2 (u * 8 + i))| ≤ 1 / 4 := by
          rw [hOldG.2]; exact (hGateW _).2
        have hAdV := b32_add_signedZero_num _ _ hOldV.1 (hVAbs.trans (by norm_num)) hSZP
        have hAdG := b32_add_signedZero_num _ _ hOldG.1 (hGAbs.trans (by norm_num)) hSZQ
        rw [hClamp _ hAdV.1 (by rw [hAdV.2]; exact hVAbs.trans (by norm_num)),
          hClamp _ hAdG.1 (by rw [hAdG.2]; exact hGAbs.trans (by norm_num))]
        refine ih (i + 1) _ (by omega) (by rw [setB32_size_eq, h1]) (by rw [setB32_size_eq, h2])
          (fun k => by
            by_cases hEq : k = u * 8 + i
            · subst hEq; rw [getB32_setB32_eq _ _ _
              (by omega)]; exact ⟨hAdV.1, hAdV.2.trans hOldV.2⟩
            · rw [getB32_setB32_ne _ _ _ _ hEq]; exact h3 k)
          (fun v h32 hv64 => by
            rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact h4 v h32 hv64)
          (fun k => by
            by_cases hEq : k = u * 8 + i
            · subst hEq; rw [getB32_setB32_eq _ _ _
              (by omega)]; exact ⟨hAdG.1, hAdG.2.trans hOldG.2⟩
            · rw [getB32_setB32_ne _ _ _ _ hEq]; exact h5 k)
    exact hL 8 0 (vw, gw) rfl hS1 hS2 hV hV1 hG
  have hGWPres : ∀ (pu : Nat) (stQ : Binary32) (hStQ0 : stQ = .zero ∨ stQ = ⟨0x80000000⟩)
      (arr : Array Binary32), arr.size = 512 →
      (∀ k, (getB32 arr k).Finite ∧
        numerical32 (getB32 arr k) = numerical32 (getB32 cross.gateWMem k)) →
      let out := (foldNatCosted 16 arr fun gwArr i =>
        let idx := pu * 16 + i
        let wNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
          ((getB32 gwArr idx).add (stQ.mul (getB32 pr.prevH i)))
        CostedWith.op .sparseBackprop (setB32 gwArr idx wNew)).val
      out.size = 512 ∧
      (∀ k, (getB32 out k).Finite ∧
        numerical32 (getB32 out k) = numerical32 (getB32 cross.gateWMem k)) := by
    intro pu stQ hStQ0 arr hSz hArr
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hL : ∀ rem i (cur : Array Binary32), i + rem = 16 → cur.size = 512 →
        (∀ k, (getB32 cur k).Finite ∧
          numerical32 (getB32 cur k) = numerical32 (getB32 cross.gateWMem k)) →
        let out := foldNatRec rem i cur (fun gwArr j =>
          let idx := pu * 16 + j
          let wNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
            ((getB32 gwArr idx).add (stQ.mul (getB32 pr.prevH j)))
          setB32 gwArr idx wNew)
        out.size = 512 ∧
        (∀ k, (getB32 out k).Finite ∧
          numerical32 (getB32 out k) = numerical32 (getB32 cross.gateWMem k)) := by
      intro rem; induction rem with
      | zero => intro _ cur _ hS hC; exact ⟨hS, hC⟩
      | succ rem ih =>
        intro i cur hSum hS hC
        unfold foldNatRec; dsimp only
        have hSZ := b32_signedZero_mul stQ (getB32 pr.prevH i) hStQ0 (hPrH i (by omega))
        have hOld := hC (pu * 16 + i)
        have hOldB : |numerical32 (getB32 cur (pu * 16 + i))| ≤ 1 := by
          rw [hOld.2]; exact (hGWMem _).2
        have hAd := b32_add_signedZero_num _ _ hOld.1 (hOldB.trans (by norm_num)) hSZ
        rw [hClamp _ hAd.1 (by rw [hAd.2]; exact hOldB.trans (by norm_num))]
        refine ih (i + 1) _ (by omega) (by rw [setB32_size_eq, hS]) (fun k => ?_)
        by_cases hEq : k = pu * 16 + i
        · subst hEq
          by_cases hLt : pu * 16 + i < cur.size
          · rw [getB32_setB32_eq _ _ _ hLt]; exact ⟨hAd.1, hAd.2.trans hOld.2⟩
          · unfold setB32; rw [dite_eq_right hLt]; exact hC _
        · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hC k
    exact hL 16 0 arr rfl hSz hArr
  unfold Acorn.Cslu.updateBankBackpropCosted
  dsimp (config := { zetaHave := true }) only
  rw [hSpLr, foldNatCosted_val]; unfold foldNat
  have hBnk : cfg.baseCfg.bankSize = 64 := by rw [← hCfgDef]; rfl
  have hHB : cfg.baseCfg.bankSize / 2 = 32 := by rw [hBnk]
  have hFI : cfg.baseCfg.fanIn = 16 := by rw [← hCfgDef]; rfl
  have hHF : cfg.baseCfg.fanIn / 2 = 8 := by rw [hFI]
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  have hOD : max 1 cfg.baseCfg.obsDim = 64 := by rw [← hCfgDef]; rfl
  let stepFn : SparseParams × Acorn.Cslu.CrossExtra → Nat →
      SparseParams × Acorn.Cslu.CrossExtra := fun p k =>
    let wOut := getB32 oldWNl (pr.base.action.val * 64 + k)
    (CostedWith.ite (wOut == Binary32.zero) (fun _ => CostedWith.op R2A2CapSite.scalarOp p)
      (fun _ =>
      let isPool1 := decide (32 ≤ k)
      let isBil := isPool1 || (k % 2 == 0)
      let (stepP, stepQ, vSp') := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
        wOut (getB32 pr.base.pPre k) (getB32 pr.base.qPre k) spLrConst (getB32 p.1.vSp k) isBil
      CostedWith.ite isPool1
        (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
          p.1 p.2 pr.base.obs pr.prevH k stepP stepQ vSp')
        (fun _ => CostedWith.bind
          (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
            p.1 pr.base.obs k stepP stepQ vSp')
          fun sp' => CostedWith.op R2A2CapSite.sparseBackprop (sp', p.2)))).val
  have hFnEq : (fun (x : SparseParams × Acorn.Cslu.CrossExtra) (u : Nat) =>
      (match x with
       | (curSp, curCr) =>
         let wOut := getB32 oldWNl (pr.base.action.val * cfg.baseCfg.bankSize + u)
         CostedWith.ite (wOut == Binary32.zero)
           (fun _ => CostedWith.op R2A2CapSite.scalarOp (curSp, curCr))
           (fun _ =>
             let isPool1 := decide (cfg.baseCfg.bankSize / 2 ≤ u)
             let isBil := isPool1 || (u % 2 == 0)
             let (stepP, stepQ, vSp') := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
               wOut (getB32 pr.base.pPre u) (getB32 pr.base.qPre u) spLrConst
               (getB32 curSp.vSp u) isBil
             CostedWith.ite isPool1
               (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                 curSp curCr pr.base.obs pr.prevH u stepP stepQ vSp')
               (fun _ => CostedWith.bind
                 (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                   curSp pr.base.obs u stepP stepQ vSp')
                 fun sp' => CostedWith.op R2A2CapSite.sparseBackprop (sp', curCr)))).val) =
      stepFn := by
    funext ⟨curSp, curCr⟩ k; dsimp only [stepFn]; rw [hHB, hBnk]
  rw [hFnEq, hBnk]
  have hLoop : ∀ rem u (cur : SparseParams × Acorn.Cslu.CrossExtra), u + rem = 64 →
      cur.1.valW.size = 512 → cur.1.valB.size = 64 → cur.1.gateW.size = 512 →
      cur.1.gateB.size = 64 → cur.1.vSp.size = 64 →
      cur.2.pool1ValIdx = cross.pool1ValIdx → cur.2.gateWMem.size = 512 →
      (∀ k, (getB32 cur.1.valW k).Finite ∧
        numerical32 (getB32 cur.1.valW k) = numerical32 (getB32 sp.valW k)) →
      (∀ v, 32 ≤ v → v < 64 → getB32 cur.1.valW (v * 8) = Binary32.one) →
      (∀ k, (getB32 cur.1.gateW k).Finite ∧
        numerical32 (getB32 cur.1.gateW k) = numerical32 (getB32 sp.gateW k)) →
      (∀ k, (getB32 cur.2.gateWMem k).Finite ∧
        numerical32 (getB32 cur.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) →
      (∀ v, u ≤ v → v < 64 → getB32 cur.1.valB v = getB32 sp.valB v ∧
        getB32 cur.1.gateB v = getB32 sp.gateB v ∧ getB32 cur.1.vSp v = getB32 sp.vSp v) →
      (∀ v, v < u → (getB32 cur.1.valB v).Finite ∧
        (v < 32 → v % 2 = 0 → getB32 cur.1.valB v = .zero) ∧
        (v < 32 → |numerical32 (getB32 cur.1.valB v)| ≤ bOld + 96 / 10000) ∧
        (32 ≤ v → getB32 cur.1.valB v = .zero)) →
      (∀ v, v < u → (getB32 cur.1.gateB v).Finite ∧
        (v < 32 → v % 2 = 0 → getB32 cur.1.gateB v = .zero) ∧
        (v < 32 → |numerical32 (getB32 cur.1.gateB v)| ≤ bOld + 96 / 10000) ∧
        (32 ≤ v → numerical32 (getB32 cur.1.gateB v) = numerical32 (getB32 sp.gateB v))) →
      (∀ v, v < u → (getB32 cur.1.vSp v).Finite ∧ 0 ≤ numerical32 (getB32 cur.1.vSp v) ∧
        numerical32 (getB32 cur.1.vSp v) ≤ 1024) →
      let res := foldNatRec rem u cur stepFn
      res.1.valW.size = 512 ∧ res.1.valB.size = 64 ∧ res.1.gateW.size = 512 ∧
      res.1.gateB.size = 64 ∧ res.1.vSp.size = 64 ∧
      res.2.pool1ValIdx = cross.pool1ValIdx ∧ res.2.gateWMem.size = 512 ∧
      (∀ k, (getB32 res.1.valW k).Finite ∧
        numerical32 (getB32 res.1.valW k) = numerical32 (getB32 sp.valW k)) ∧
      (∀ v, 32 ≤ v → v < 64 → getB32 res.1.valW (v * 8) = Binary32.one) ∧
      (∀ k, (getB32 res.1.gateW k).Finite ∧
        numerical32 (getB32 res.1.gateW k) = numerical32 (getB32 sp.gateW k)) ∧
      (∀ k, (getB32 res.2.gateWMem k).Finite ∧
        numerical32 (getB32 res.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) ∧
      (∀ v, v < 64 → (getB32 res.1.valB v).Finite ∧
        (v < 32 → v % 2 = 0 → getB32 res.1.valB v = .zero) ∧
        (v < 32 → |numerical32 (getB32 res.1.valB v)| ≤ bOld + 96 / 10000) ∧
        (32 ≤ v → getB32 res.1.valB v = .zero)) ∧
      (∀ v, v < 64 → (getB32 res.1.gateB v).Finite ∧
        (v < 32 → v % 2 = 0 → getB32 res.1.gateB v = .zero) ∧
        (v < 32 → |numerical32 (getB32 res.1.gateB v)| ≤ bOld + 96 / 10000) ∧
        (32 ≤ v → numerical32 (getB32 res.1.gateB v) = numerical32 (getB32 sp.gateB v))) ∧
      (∀ v, v < 64 → (getB32 res.1.vSp v).Finite ∧ 0 ≤ numerical32 (getB32 res.1.vSp v) ∧
        numerical32 (getB32 res.1.vSp v) ≤ 1024) := by
    intro rem; induction rem with
    | zero =>
      intro u cur hSum hS1 hS2 hS3 hS4 hS5 hP1 hS6 hVW hVW1 hGW hGWM _ hVB hGB hVS
      have hu64 : u = 64 := by omega
      subst hu64
      exact ⟨hS1, hS2, hS3, hS4, hS5, hP1, hS6, hVW, hVW1, hGW, hGWM, hVB, hGB, hVS⟩
    | succ rem ih =>
      intro u cur hSum hS1 hS2 hS3 hS4 hS5 hP1 hS6 hVW hVW1 hGW hGWM hRem hVB hGB hVS
      unfold foldNatRec
      have hu64 : u < 64 := by omega
      by_cases hW0 : (getB32 oldWNl (pr.base.action.val * 64 + u) == .zero) = true
      · have hStep0 : stepFn cur u = cur := by
          dsimp only [stepFn]; rw [CostedWith.ite_val, ite_eq_left hW0, CostedWith.op_val]
        rw [hStep0]
        refine ih (u + 1) cur (by omega) hS1 hS2 hS3 hS4 hS5 hP1 hS6 hVW hVW1 hGW hGWM
          (fun v hv1 hv2 => hRem v (by omega) hv2)
          (fun v hv => by
            by_cases hEq : v = u
            · subst hEq; rw [(hRem v le_rfl hu64).1]
              have h := hValB v hu64
              exact ⟨h.1, h.2.1, fun h32 => (h.2.2.1 h32).trans (by norm_num), h.2.2.2⟩
            · exact hVB v (by omega))
          (fun v hv => by
            by_cases hEq : v = u
            · subst hEq; rw [(hRem v le_rfl hu64).2.1]
              have h := hGateB v hu64
              exact ⟨h.1, h.2.1, fun h32 => (h.2.2.1 h32).trans (by norm_num), fun _ => rfl⟩
            · exact hGB v (by omega))
          (fun v hv => by
            by_cases hEq : v = u
            · subst hEq; rw [(hRem v le_rfl hu64).2.2]; exact hVSp v hu64
            · exact hVS v (by omega))
      · set wOut := getB32 oldWNl (pr.base.action.val * 64 + u)
        set isBil := decide (32 ≤ u) || (u % 2 == 0)
        rcases hStEq : Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut
            (getB32 pr.base.pPre u) (getB32 pr.base.qPre u) spLrConst (getB32 sp.vSp u) isBil with
          ⟨stepP, stepQ, vSp'⟩
        have hStU := bankUnitSteps_universal_props td wOut (getB32 pr.base.pPre u)
          (getB32 pr.base.qPre u) (getB32 sp.vSp u) isBil hTdF (hTdB.trans (by norm_num))
          (hWNl u hu64).1 (hWNl u hu64).2
          (hPrP u hu64).1 (hPrQ u hu64).1 (hVSp u hu64).1 (hVSp u hu64).2.1 (hVSp u hu64).2.2
        dsimp only at hStU
        rw [hCfgDef, hStEq] at hStU
        by_cases hu32 : 32 ≤ u
        · have hP1T : decide (32 ≤ u) = true := decide_eq_true hu32
          have hP0 := (hPrP u hu64).2.2 hu32
          have hStQ0 : stepQ = .zero ∨ stepQ = ⟨0x80000000⟩ := hStU.2.2.2.2.2.2.2.1 hP0
          have hVWNew : Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
              ((getB32 cur.1.valW (u * 8)).add (stepP.mul (getB32 pr.base.obs
                (getNat cur.2.pool1ValIdx (u - 32))))) = Binary32.one := by
            rw [hVW1 u hu32 hu64]
            have hSZ := b32_mul_signedZero_eq stepP
              (getB32 pr.base.obs (getNat cur.2.pool1ValIdx (u - 32))) hStU.1 (Or.inl (hPrObs _))
            have hEq := b32_add_signedZero_exact Binary32.one _ b32_one_fin
              (by rw [b32_one_num]; norm_num) (by rw [b32_one_num]; norm_num) hSZ
            rw [hEq, hClamp _ b32_one_fin (by rw [b32_one_num]; norm_num)]
          have hGBOld := hGateB u hu64
          have hGBAd := b32_add_signedZero_num (getB32 sp.gateB u) stepQ hGBOld.1
            ((hGBOld.2.2.2 hu32).trans (by norm_num)) hStQ0
          have hGWM' := hGWPres (u - 32) stepQ hStQ0 cur.2.gateWMem hS6 hGWM
          let nextPair : SparseParams × Acorn.Cslu.CrossExtra :=
            ({ cur.1 with
                valW := setB32 cur.1.valW (u * 8) Binary32.one
                gateB := setB32 cur.1.gateB u ((getB32 sp.gateB u).add stepQ)
                vSp := setB32 cur.1.vSp u vSp' },
             { cur.2 with
                gateWMem := (foldNatCosted 16 cur.2.gateWMem fun gwArr i =>
                  let idx := (u - 32) * 16 + i
                  let wNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
                    ((getB32 gwArr idx).add (stepQ.mul (getB32 pr.prevH i)))
                  CostedWith.op R2A2CapSite.sparseBackprop (setB32 gwArr idx wNew)).val })
          have hStep1 : stepFn cur u = nextPair := by
            dsimp only [stepFn]
            rw [CostedWith.ite_val, ite_eq_right hW0, (hRem u le_rfl hu64).2.2]
            change (let (sP, sQ, vS) := (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
                wOut (getB32 pr.base.pPre u) (getB32 pr.base.qPre u) spLrConst (getB32 sp.vSp u)
                isBil)
              CostedWith.ite (decide (32 ≤ u))
                (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                  cur.1 cur.2 pr.base.obs pr.prevH u sP sQ vS)
                (fun _ => CostedWith.bind
                  (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                    cur.1 pr.base.obs u sP sQ vS)
                  fun sp' => CostedWith.op R2A2CapSite.sparseBackprop (sp', cur.2))).val = nextPair
            rw [hStEq]; dsimp only
            rw [CostedWith.ite_val, ite_eq_left hP1T]
            unfold Acorn.Cslu.updatePool1BackpropCosted; dsimp only
            have hGBLe10 : |numerical32 ((getB32 sp.gateB u).add stepQ)| ≤ 10 := by
              rw [hGBAd.2]; exact (hGBOld.2.2.2 hu32).trans (by norm_num)
            rw [hHB, hHF, hMU, costedBind_val, CostedWith.op_val, (hRem u le_rfl hu64).2.1,
              hVWNew, hClamp _ hGBAd.1 hGBLe10]
          rw [hStep1]
          refine ih (u + 1) nextPair (by omega) (by rw [setB32_size_eq, hS1]) hS2 hS3
            (by rw [setB32_size_eq, hS4]) (by rw [setB32_size_eq, hS5]) hP1 hGWM'.1
            (fun k => by
              by_cases hEq : k = u * 8
              · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega), (hValW (u * 8)).2.2.2 u hu32 hu64]
                exact ⟨b32_one_fin, rfl⟩
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVW k)
            (fun v h32 hv64 => by
              by_cases hEq : v * 8 = u * 8
              · rw [hEq, getB32_setB32_eq _ _ _ (by omega)]
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVW1 v h32 hv64)
            hGW hGWM'.2
            (fun v hv1 hv2 => by
              rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega)]
              exact hRem v (by omega) hv2)
            (fun v hv => by
              by_cases hEq : v = u
              · subst hEq; rw [(hRem v le_rfl hu64).1]
                exact ⟨(hValB v hu64).1, fun hLt => by omega, fun hLt => by omega,
                  fun _ => (hValB v hu64).2.2.2 hu32⟩
              · exact hVB v (by omega))
            (fun v hv => by
              by_cases hEq : v = u
              · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega)]
                exact ⟨hGBAd.1, fun hLt => by omega, fun hLt => by omega, fun _ => hGBAd.2⟩
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hGB v (by omega))
            (fun v hv => by
              by_cases hEq : v = u
              · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega)]
                exact ⟨hStU.2.2.1, hStU.2.2.2.2.2.1, hStU.2.2.2.2.2.2.1⟩
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVS v (by omega))
        · have huLt32 : u < 32 := by omega
          have hP1F : decide (32 ≤ u) = false := decide_eq_false hu32
          have hPF' := hP0Fold u huLt32 stepP stepQ hStU.1 hStU.2.1 cur.1.valW cur.1.gateW
            hS1 hS3 hVW hVW1 hGW
          have hVBOld := hValB u hu64; have hGBOld := hGateB u hu64
          have hVBAdd := b32_add_rel (getB32 sp.valB u) stepP hVBOld.1 hStU.1 (by
            have := abs_add_le (numerical32 (getB32 sp.valB u)) (numerical32 stepP)
            linarith [hVBOld.2.2.1 huLt32, hStU.2.2.2.1])
          have hGBAdd := b32_add_rel (getB32 sp.gateB u) stepQ hGBOld.1 hStU.2.1 (by
            have := abs_add_le (numerical32 (getB32 sp.gateB u)) (numerical32 stepQ)
            linarith [hGBOld.2.2.1 huLt32, hStU.2.2.2.2.1])
          have hVBB : |numerical32 ((getB32 sp.valB u).add stepP)| ≤ bOld + 96 / 10000 := by
            have h1 := abs_le.mp hVBAdd.2; have h2 := abs_le.mp (hVBOld.2.2.1 huLt32)
            have h3 := abs_le.mp hStU.2.2.2.1; rw [abs_le]; constructor <;> linarith
          have hGBB : |numerical32 ((getB32 sp.gateB u).add stepQ)| ≤ bOld + 96 / 10000 := by
            have h1 := abs_le.mp hGBAdd.2; have h2 := abs_le.mp (hGBOld.2.2.1 huLt32)
            have h3 := abs_le.mp hStU.2.2.2.2.1; rw [abs_le]; constructor <;> linarith
          let p0Out := (foldNatCosted 8 (cur.1.valW, cur.1.gateW) fun (vArr, gArr) k =>
            let idxP := (u * 17 + k * 5) % 64
            let idxQ := (u * 17 + (8 + k) * 5) % 64
            let wvNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
              ((getB32 vArr (u * 8 + k)).add (stepP.mul (getB32 pr.base.obs idxP)))
            let wgNew := Acorn.Cslu.defaultCsluOps.clampParam cfg .weight
              ((getB32 gArr (u * 8 + k)).add (stepQ.mul (getB32 pr.base.obs idxQ)))
            CostedWith.op R2A2CapSite.sparseBackprop
              (setB32 vArr (u * 8 + k) wvNew, setB32 gArr (u * 8 + k) wgNew)).val
          let nextPair : SparseParams × Acorn.Cslu.CrossExtra :=
            ({ cur.1 with
                valW := p0Out.1
                valB := setB32 cur.1.valB u ((getB32 sp.valB u).add stepP)
                gateW := p0Out.2
                gateB := setB32 cur.1.gateB u ((getB32 sp.gateB u).add stepQ)
                vSp := setB32 cur.1.vSp u vSp' }, cur.2)
          have hStep0' : stepFn cur u = nextPair := by
            dsimp only [stepFn]
            rw [CostedWith.ite_val, ite_eq_right hW0, (hRem u le_rfl hu64).2.2]
            change (let (sP, sQ, vS) := (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td
                wOut (getB32 pr.base.pPre u) (getB32 pr.base.qPre u) spLrConst (getB32 sp.vSp u)
                isBil)
              CostedWith.ite (decide (32 ≤ u))
                (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                  cur.1 cur.2 pr.base.obs pr.prevH u sP sQ vS)
                (fun _ => CostedWith.bind
                  (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                    cur.1 pr.base.obs u sP sQ vS)
                  fun sp' => CostedWith.op R2A2CapSite.sparseBackprop (sp', cur.2))).val = nextPair
            rw [hStEq]; dsimp only
            rw [CostedWith.ite_val, ite_eq_right (by rw [hP1F]; exact Bool.false_ne_true),
              costedBind_val, CostedWith.op_val]
            unfold Acorn.Cslu.updatePool0BackpropCosted; dsimp only
            rw [hOD, hHF, costedBind_val, CostedWith.op_val, (hRem u le_rfl hu64).1,
              (hRem u le_rfl hu64).2.1, hClamp _ hVBAdd.1 (hVBB.trans (by linarith)),
              hClamp _ hGBAdd.1 (hGBB.trans (by linarith))]
          rw [hStep0']
          refine ih (u + 1) nextPair (by omega) hPF'.1 (by rw [setB32_size_eq, hS2]) hPF'.2.1
            (by rw [setB32_size_eq, hS4]) (by rw [setB32_size_eq, hS5]) hP1 hS6
            hPF'.2.2.1 hPF'.2.2.2.1 hPF'.2.2.2.2 hGWM
            (fun v hv1 hv2 => by
              rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega),
                getB32_setB32_ne _ _ _ _ (by omega)]
              exact hRem v (by omega) hv2)
            (fun v hv => by
              by_cases hEq : v = u
              · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega)]
                refine ⟨hVBAdd.1, fun _ hEv => ?_, fun _ => hVBB, fun h32 => by omega⟩
                have hBilT : isBil = true := by dsimp only [isBil]; simp [hEv]
                have hStP0 := hStU.2.2.2.2.2.2.2.2 hBilT ((hPrQ v hu64).2 huLt32 hEv)
                rw [hVBOld.2.1 huLt32 hEv, b32_zero_add_signedZero stepP hStP0]
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVB v (by omega))
            (fun v hv => by
              by_cases hEq : v = u
              · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega)]
                refine ⟨hGBAdd.1, fun _ hEv => ?_, fun _ => hGBB, fun h32 => by omega⟩
                have hStQ0 := hStU.2.2.2.2.2.2.2.1 ((hPrP v hu64).2.1 huLt32 hEv)
                rw [hGBOld.2.1 huLt32 hEv, b32_zero_add_signedZero stepQ hStQ0]
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hGB v (by omega))
            (fun v hv => by
              by_cases hEq : v = u
              · subst hEq; rw [getB32_setB32_eq _ _ _ (by omega)]
                exact ⟨hStU.2.2.1, hStU.2.2.2.2.2.1, hStU.2.2.2.2.2.2.1⟩
              · rw [getB32_setB32_ne _ _ _ _ hEq]; exact hVS v (by omega))
  exact hLoop 64 0 (sp, cross) rfl hSizes.1 hSizes.2.1 hSizes.2.2.1 hSizes.2.2.2.1
    hSizes.2.2.2.2.1 rfl hSizes.2.2.2.2.2 (fun k => ⟨(hValW k).1, rfl⟩)
    (fun v h1 h2 => (hValW 0).2.2.2 v h1 h2) (fun k => ⟨(hGateW k).1, rfl⟩)
    (fun k => ⟨(hGWMem k).1, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))


end AcornVerif.V2.CsluPerceiving
