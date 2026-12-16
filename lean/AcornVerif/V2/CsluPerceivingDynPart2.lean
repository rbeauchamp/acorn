module

public import AcornVerif.V2.CsluPerceivingDynPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

theorem recAdvanceTraces_perc_detail (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hEBgSz : rec.traces.eBg.size = 16) (hEBvSz : rec.traces.eBv.size = 16)
    (hEWgSz : rec.traces.eWg.size = 256) (hEWvSz : rec.traces.eWv.size = 256) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs fwdG fwdV fwdHNext).val
    out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
    out.traces.eWg.size = 256 ∧ out.traces.eWv.size = 256 ∧
    out.params = rec.params ∧ out.wiring = rec.wiring ∧
    out.traces.vBg = rec.traces.vBg ∧ out.traces.vBv = rec.traces.vBv ∧
    out.traces.vWg = rec.traces.vWg ∧ out.traces.vWv = rec.traces.vWv ∧
    out.dyn.hCur = fwdHNext ∧
    (∀ i, i < 16 →
      let g := getB32 fwdG i
      let v := getB32 fwdV i
      let g64 := Conversion.widen (admit32 g)
      let v64 := Conversion.widen (admit32 v)
      let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
      let a64 := PortableTrig.one64.sub g64
      let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      getB32 out.traces.eBg i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBg i) g dg ∧
      getB32 out.traces.eBv i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i) g dv ∧
      ∀ k, k < 16 →
        let idx := i * 16 + k
        let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
        let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
        let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
        getB32 out.traces.eWg idx = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWg idx) g locG ∧
        getB32 out.traces.eWv idx = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWv idx) g locV) := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  have hSF : cfg.sparseFanIn = 16 := by rw [← hCfgDef]; rfl
  have hUnit : ∀ (i : Nat) (hi : i < 16) (g dg dv : Binary32) (eWg eWv : Array Binary32),
      eWg.size = 256 → eWv.size = 256 →
      let p := (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps 16 i g dg dv
        rec.wiring.inIdx obs eWg eWv).val
      p.1.size = 256 ∧ p.2.size = 256 ∧
      (∀ idx, idx < i * 16 ∨ i * 16 + 16 ≤ idx →
        getB32 p.1 idx = getB32 eWg idx ∧ getB32 p.2 idx = getB32 eWv idx) ∧
      (∀ k, k < 16 →
        let idx := i * 16 + k
        let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
        let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
        let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
        getB32 p.1 idx = Acorn.Cslu.rtrlTrace32 (getB32 eWg idx) g locG ∧
        getB32 p.2 idx = Acorn.Cslu.rtrlTrace32 (getB32 eWv idx) g locV) := by
    intro i hi g dg dv eWg eWv hSg hSv
    unfold Acorn.Cslu.recAdvanceUnitTracesCosted
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    have hLoop : ∀ rem start (eg ev : Array Binary32), start + rem = 16 →
        eg.size = 256 → ev.size = 256 →
        (∀ idx, idx < i * 16 ∨ i * 16 + start ≤ idx →
          getB32 eg idx = getB32 eWg idx ∧ getB32 ev idx = getB32 eWv idx) →
        (∀ k, k < start →
          let idx := i * 16 + k
          let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
          let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
          getB32 eg idx = Acorn.Cslu.rtrlTrace32 (getB32 eWg idx) g locG ∧
          getB32 ev idx = Acorn.Cslu.rtrlTrace32 (getB32 eWv idx) g locV) →
        let p := foldNatRec rem start (eg, ev) fun cur k =>
          let idx := i * 16 + k
          let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
          let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
          (setB32 cur.1 idx (Acorn.Cslu.rtrlTrace32 (getB32 cur.1 idx) g locG),
           setB32 cur.2 idx (Acorn.Cslu.rtrlTrace32 (getB32 cur.2 idx) g locV))
        p.1.size = 256 ∧ p.2.size = 256 ∧
        (∀ idx, idx < i * 16 ∨ i * 16 + 16 ≤ idx →
          getB32 p.1 idx = getB32 eWg idx ∧ getB32 p.2 idx = getB32 eWv idx) ∧
        (∀ k, k < 16 →
          let idx := i * 16 + k
          let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
          let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
          getB32 p.1 idx = Acorn.Cslu.rtrlTrace32 (getB32 eWg idx) g locG ∧
          getB32 p.2 idx = Acorn.Cslu.rtrlTrace32 (getB32 eWv idx) g locV) := by
      intro rem; induction rem with
      | zero =>
        intro start eg ev hS hEg hEv hOut hDone
        have : start = 16 := by omega
        subst this; exact ⟨hEg, hEv, hOut, hDone⟩
      | succ rem ih =>
        intro start eg ev hS hEg hEv hOut hDone
        unfold foldNatRec; dsimp only
        have hCur := hOut (i * 16 + start) (Or.inr le_rfl)
        refine ih (start + 1) _ _ (by omega) (by rw [setB32_size_eq, hEg])
          (by rw [setB32_size_eq, hEv]) (fun idx hIdx => ?_) (fun k hk => ?_)
        · rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega)]
          exact hOut idx (by omega)
        · by_cases hE : k = start
          · subst hE; dsimp only
            rw [getB32_setB32_eq _ _ _ (by omega), getB32_setB32_eq _ _ _ (by omega),
              hCur.1, hCur.2]
            exact ⟨rfl, rfl⟩
          · dsimp only
            rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega)]
            exact hDone k (by omega)
    exact hLoop 16 0 eWg eWv rfl hSg hSv (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ h => absurd h (Nat.not_lt_zero _))
  unfold Acorn.Cslu.recAdvanceTracesCosted
  rw [costedBind_val, foldNatCosted_val]; unfold foldNat; rw [hMU, hSF, CostedWith.op_val]
  dsimp only
  let stepFn := fun (cur : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32)
      (i : Nat) =>
    let g := getB32 fwdG i
    let v := getB32 fwdV i
    let g64 := Conversion.widen (admit32 g)
    let v64 := Conversion.widen (admit32 v)
    let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
    let a64 := PortableTrig.one64.sub g64
    let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
    let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
    let eBg' := setB32 cur.1 i (Acorn.Cslu.rtrlTrace32 (getB32 cur.1 i) g dg)
    let eBv' := setB32 cur.2.1 i (Acorn.Cslu.rtrlTrace32 (getB32 cur.2.1 i) g dv)
    let wRes := (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps 16 i g dg dv
      rec.wiring.inIdx obs cur.2.2.1 cur.2.2.2).val
    (eBg', eBv', wRes.1, wRes.2)
  have hLoop : ∀ rem start
      (cur : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32),
      start + rem = 16 →
      cur.1.size = 16 → cur.2.1.size = 16 → cur.2.2.1.size = 256 → cur.2.2.2.size = 256 →
      (∀ i, start ≤ i → i < 16 →
        getB32 cur.1 i = getB32 rec.traces.eBg i ∧
        getB32 cur.2.1 i = getB32 rec.traces.eBv i ∧
        ∀ k, k < 16 → getB32 cur.2.2.1 (i * 16 + k) = getB32 rec.traces.eWg (i * 16 + k) ∧
          getB32 cur.2.2.2 (i * 16 + k) = getB32 rec.traces.eWv (i * 16 + k)) →
      (∀ i, i < start →
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (admit32 g)
        let v64 := Conversion.widen (admit32 v)
        let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        getB32 cur.1 i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBg i) g dg ∧
        getB32 cur.2.1 i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i) g dv ∧
        ∀ k, k < 16 →
          let idx := i * 16 + k
          let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
          let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
          getB32 cur.2.2.1 idx = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWg idx) g locG ∧
          getB32 cur.2.2.2 idx = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWv idx) g locV) →
      let out := foldNatRec rem start cur stepFn
      out.1.size = 16 ∧ out.2.1.size = 16 ∧ out.2.2.1.size = 256 ∧ out.2.2.2.size = 256 ∧
      ∀ i, i < 16 →
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (admit32 g)
        let v64 := Conversion.widen (admit32 v)
        let h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        getB32 out.1 i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBg i) g dg ∧
        getB32 out.2.1 i = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eBv i) g dv ∧
        ∀ k, k < 16 →
          let idx := i * 16 + k
          let xk64 := Conversion.widen (admit32 (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := admit32 (Conversion.narrow ((Conversion.widen (admit32 dg)).mul xk64))
          let locV := admit32 (Conversion.narrow ((Conversion.widen (admit32 dv)).mul xk64))
          getB32 out.2.2.1 idx = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWg idx) g locG ∧
          getB32 out.2.2.2 idx = Acorn.Cslu.rtrlTrace32 (getB32 rec.traces.eWv idx) g locV := by
    intro rem; induction rem with
    | zero =>
      intro start cur hS h1 h2 h3 h4 _ hDone
      have : start = 16 := by omega
      subst this; exact ⟨h1, h2, h3, h4, hDone⟩
    | succ rem ih =>
      intro start cur hS h1 h2 h3 h4 hRem hDone
      unfold foldNatRec
      set g := getB32 fwdG start
      set v := getB32 fwdV start
      set g64 := Conversion.widen (admit32 g)
      set v64 := Conversion.widen (admit32 v)
      set h64 := Conversion.widen (admit32 (getB32 rec.dyn.hCur start))
      set a64 := PortableTrig.one64.sub g64
      set dg := admit32 (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      set dv := admit32 (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      have hU := hUnit start (by omega) g dg dv cur.2.2.1 cur.2.2.2 h3 h4
      have hCur := hRem start le_rfl (by omega)
      refine ih (start + 1) (stepFn cur start) (by omega)
        (by dsimp only [stepFn]; rw [setB32_size_eq, h1])
        (by dsimp only [stepFn]; rw [setB32_size_eq, h2])
        hU.1 hU.2.1 (fun i hi1 hi2 => ?_) (fun i hi => ?_)
      · dsimp only [stepFn]
        refine ⟨by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact (hRem i (by omega) hi2).1,
          by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact (hRem i (by omega) hi2).2.1,
          fun k hk => ?_⟩
        have hOut := hU.2.2.1 (i * 16 + k) (Or.inr (by omega))
        exact ⟨hOut.1.trans ((hRem i (by omega) hi2).2.2 k hk).1,
          hOut.2.trans ((hRem i (by omega) hi2).2.2 k hk).2⟩
      · dsimp only [stepFn]
        by_cases hE : i = start
        · subst hE
          refine ⟨by rw [getB32_setB32_eq _ _ _ (by omega), hCur.1],
            by rw [getB32_setB32_eq _ _ _ (by omega), hCur.2.1], fun k hk => ?_⟩
          have hUk := hU.2.2.2 k hk
          dsimp only [g, v, g64, v64, h64, a64, dg, dv] at hUk
          rw [(hCur.2.2 k hk).1, (hCur.2.2 k hk).2] at hUk
          exact hUk
        · have hDi := hDone i (by omega)
          refine ⟨by rw [getB32_setB32_ne _ _ _ _ hE]; exact hDi.1,
            by rw [getB32_setB32_ne _ _ _ _ hE]; exact hDi.2.1, fun k hk => ?_⟩
          have hOut := hU.2.2.1 (i * 16 + k) (Or.inl (by omega))
          exact ⟨hOut.1.trans (hDi.2.2 k hk).1, hOut.2.trans (hDi.2.2 k hk).2⟩
  have hFnEq : (fun (p : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32)
      (i : Nat) =>
      let g := getB32 fwdG i
      let v := getB32 fwdV i
      let g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps g)
      let v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
      let h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 rec.dyn.hCur i))
      let a64 := PortableTrig.one64.sub g64
      let dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      let dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      let eBg' := setB32 p.1 i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 p.1 i) g dg)
      let eBv' := setB32 p.2.1 i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 p.2.1 i) g dv)
      (CostedWith.bind (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps 16 i g dg
          dv rec.wiring.inIdx obs p.2.2.1 p.2.2.2) fun x =>
        CostedWith.op R2A2CapSite.sparseBackprop (eBg', eBv', x.1, x.2)).val) = stepFn := by
    funext p i; simp only [stepFn, costedBind_val, CostedWith.op_val]; rfl
  rw [hFnEq]
  have hR := hLoop 16 0 (rec.traces.eBg, rec.traces.eBv, rec.traces.eWg, rec.traces.eWv)
    rfl hEBgSz hEBvSz hEWgSz hEWvSz (fun _ _ _ => ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hR.2.2.2.2⟩

theorem computeJPrev_perc_inner (seed : UInt64) (gateWMem : Array Binary32)
    (hGW : ∀ pu i, pu < 32 → i < 16 →
      (getB32 gateWMem (pu * 16 + i)).Finite ∧
      numerical32 (getB32 gateWMem (pu * 16 + i)) = percGW0 seed pu i)
    (pu : Nat) (hpu : pu < 32) (jArr : Array Binary64) (dQdq : Binary64)
    (hSz : jArr.size = 16) (hDQF : dQdq.Finite) (hDQB : |numerical64 dQdq| ≤ 1 / 10)
    (hJB : ∀ i, i < 16 → (hI : i < jArr.size) →
      (jArr[i]'hI).Finite ∧ |numerical64 (jArr[i]'hI)| ≤ 2) :
    let out := (foldNatCosted 16 jArr fun arr i =>
      let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
      let gw := Conversion.widen (getB32 gateWMem (pu * 16 + i))
      let nxt := cur.add (dQdq.mul gw)
      CostedWith.op R2A2CapSite.sparseBackprop
        (if hI : i < arr.size then arr.set i nxt hI else arr)).val
    out.size = 16 ∧
    ∀ i, i < 16 → (hI : i < out.size) → (hI0 : i < jArr.size) →
      (out[i]'hI).Finite ∧
      (i % 2 = 0 → numerical64 (out[i]'hI) = numerical64 (jArr[i]'hI0)) ∧
      |numerical64 (out[i]'hI) - (numerical64 (jArr[i]'hI0) +
        numerical64 dQdq * percGW0 seed pu i)| ≤ 1 / 100000000 := by
  dsimp only
  rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  have hInit := cslu_init_perc_props seed
  have hGW0 := hInit.gateWMem
  have hRec : ∀ rem start (arr : Array Binary64), start + rem = 16 → arr.size = 16 →
      (∀ i, start ≤ i → i < 16 → (hI : i < arr.size) → (hI0 : i < jArr.size) →
        arr[i]'hI = jArr[i]'hI0) →
      (∀ i, i < start → (hI : i < arr.size) → (hI0 : i < jArr.size) →
        (arr[i]'hI).Finite ∧
        (i % 2 = 0 → numerical64 (arr[i]'hI) = numerical64 (jArr[i]'hI0)) ∧
        |numerical64 (arr[i]'hI) - (numerical64 (jArr[i]'hI0) +
          numerical64 dQdq * percGW0 seed pu i)| ≤ 1 / 100000000) →
      let out := foldNatRec rem start arr fun a i =>
        let cur := if hI : i < a.size then a[i]'hI else PortableTrig.zero64
        let gw := Conversion.widen (getB32 gateWMem (pu * 16 + i))
        let nxt := cur.add (dQdq.mul gw)
        if hI : i < a.size then a.set i nxt hI else a
      out.size = 16 ∧
      ∀ i, i < 16 → (hI : i < out.size) → (hI0 : i < jArr.size) →
        (out[i]'hI).Finite ∧
        (i % 2 = 0 → numerical64 (out[i]'hI) = numerical64 (jArr[i]'hI0)) ∧
        |numerical64 (out[i]'hI) - (numerical64 (jArr[i]'hI0) +
          numerical64 dQdq * percGW0 seed pu i)| ≤ 1 / 100000000 := by
    intro rem; induction rem with
    | zero =>
      intro start arr hS hSzA _ hDone
      have : start = 16 := by omega
      subst this; exact ⟨hSzA, hDone⟩
    | succ rem ih =>
      intro start arr hS hSzA hRem hDone
      unfold foldNatRec; dsimp only
      have hLt : start < arr.size := by omega
      have hLt0 : start < jArr.size := by omega
      rw [dite_eq_left hLt, dite_eq_left hLt]
      have hEq0 : arr[start]'hLt = jArr[start]'hLt0 := hRem start le_rfl (by omega) hLt hLt0
      have hGWi := hGW pu start hpu (by omega)
      have hGW0i := hGW0 pu start hpu (by omega)
      have hGW0B : |percGW0 seed pu start| ≤ 3537 / 10000 := hGW0i.2.2
      have hWGW := widen_fin_val _ hGWi.1
      have hCurFB := hJB start (by omega) hLt0
      have hProd := binary64_mul_finite_error dQdq _ hDQF hWGW.1 (by
        rw [hWGW.2, hGWi.2, abs_mul]
        nlinarith [hGW0B, abs_nonneg (numerical64 dQdq),
          abs_nonneg (percGW0 seed pu start)])
      have hAdd := binary64_add_finite_error (arr[start]'hLt) _ (hEq0 ▸ hCurFB.1) hProd.1 (by
        rw [hEq0]
        have hP := abs_le.mp hProd.2; rw [hWGW.2, hGWi.2] at hP
        have hPM : |numerical64 dQdq * percGW0 seed pu start| ≤ 1 := by
          rw [abs_mul]
          nlinarith [hGW0B, abs_nonneg (numerical64 dQdq),
            abs_nonneg (percGW0 seed pu start)]
        have hPM' := abs_le.mp hPM; have hC := abs_le.mp hCurFB.2
        rw [abs_le]; constructor <;> linarith)
      refine ih (start + 1) _ (by omega) (by rw [Array.size_set, hSzA])
        (fun i hi1 hi2 hI hI0 => by
          rw [Array.getElem_set_ne hLt (by omega) (by omega)]
          exact hRem i (by omega) hi2 _ hI0)
        (fun i hi hI hI0 => by
          by_cases hE : i = start
          · subst hE
            rw [Array.getElem_set_self]
            refine ⟨hAdd.1, fun hEv => ?_, ?_⟩
            · have hGZ : percGW0 seed pu i = 0 := by
                unfold percGW0; rw [hGW0i.2.1 hEv, b32_zero_num]
              have hGWZ : IsZero64 (Conversion.widen (getB32 gateWMem (pu * 16 + i))) :=
                ⟨hWGW.1, hWGW.2.trans (hGWi.2.trans hGZ)⟩
              have hMZ := mul64_zero_right hDQF hGWZ
              have hAZ := add64_zero_right (hEq0 ▸ hCurFB.1) hMZ
                (by rw [hEq0]; exact hCurFB.2.trans (by norm_num))
              rw [hAZ.2, hEq0]
            · have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hProd.2
              rw [hWGW.2, hGWi.2] at h2; rw [hEq0] at h1 ⊢
              rw [abs_le]; constructor <;> linarith
          · rw [Array.getElem_set_ne hLt (by omega) (Ne.symm hE)]
            exact hDone i (by omega) _ hI0)
  exact hRec 16 0 jArr rfl hSz (fun _ _ _ _ _ => rfl)
    (fun _ h _ _ => absurd h (Nat.not_lt_zero _))

theorem computeJPrev_perc_narrow (seed : UInt64) (a0 pa : Fin 2) (cPos : Bool)
    (wMem : Array Binary32) (j64 : Array Binary64)
    (hWMemFB : ∀ i, i < 16 → (getB32 wMem (pa.val * 16 + i)).Finite ∧
      |numerical32 (getB32 wMem (pa.val * 16 + i))| ≤ 1 ∧
      (i % 2 = 1 → getB32 wMem (pa.val * 16 + i) = .zero))
    (hJSz : j64.size = 16)
    (hJO : ∀ i, i < 16 → (hI : i < j64.size) →
      (j64[i]'hI).Finite ∧
      (i % 2 = 0 → numerical64 (j64[i]'hI) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
      (i % 2 = 1 →
        |numerical64 (j64[i]'hI) - (if pa = a0 then (1 : ℚ) else -1) *
          (cSign cPos * percOddC seed a0 i + percOddM seed a0 i)| ≤ 16 / 1000000))
    (hOddB : ∀ i, i < 16 →
      |(if pa = a0 then (1 : ℚ) else -1) *
        (cSign cPos * percOddC seed a0 i + percOddM seed a0 i)| ≤ 1) :
    ∀ i, i < 16 →
      let out := foldNatRec 16 0 (Array.mkEmpty 16) fun a k =>
        let v := if hK : k < j64.size then j64[k]'hK else PortableTrig.zero64
        a.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow v))
      (getB32 out i).Finite ∧
      (i % 2 = 0 → numerical32 (getB32 out i) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
      (i % 2 = 1 →
        |numerical32 (getB32 out i) - (if pa = a0 then (1 : ℚ) else -1) *
          (cSign cPos * percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000) := by
  have hRec : ∀ rem start (acc : Array Binary32), start + rem = 16 → acc.size = start →
      (∀ i, i < start → (getB32 acc i).Finite ∧
        (i % 2 = 0 → numerical32 (getB32 acc i) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
        (i % 2 = 1 →
          |numerical32 (getB32 acc i) - (if pa = a0 then (1 : ℚ) else -1) *
            (cSign cPos * percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000)) →
      ∀ i, i < 16 →
        let out := foldNatRec rem start acc fun a k =>
          let v := if hK : k < j64.size then j64[k]'hK else PortableTrig.zero64
          a.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow v))
        (getB32 out i).Finite ∧
        (i % 2 = 0 → numerical32 (getB32 out i) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
        (i % 2 = 1 →
          |numerical32 (getB32 out i) - (if pa = a0 then (1 : ℚ) else -1) *
            (cSign cPos * percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000) := by
    intro rem; induction rem with
    | zero => intro start _ hS _ hP i hi; exact hP i (by omega)
    | succ rem ih =>
      intro start acc hS hSz hP i hi
      unfold foldNatRec; dsimp only
      have hLt : start < j64.size := by rw [hJSz]; omega
      rw [dite_eq_left hLt]
      have hOs := hJO start (by omega) hLt
      have hJ64B : |numerical64 (j64[start]'hLt)| ≤ 2 := by
        by_cases hEv : start % 2 = 0
        · rw [hOs.2.1 hEv]; exact (hWMemFB start (by omega)).2.1.trans (by norm_num)
        · have hO1 : start % 2 = 1 := by omega
          have h1 := abs_le.mp (hOs.2.2 hO1); have h2 := abs_le.mp (hOddB start (by omega))
          rw [abs_le]; constructor <;> linarith
      have hNar := narrow_err_le (j64[start]'hLt) hOs.1 1 (1 / 1000000) (by decide) (by decide)
        (by norm_num) (by
          have h2 : (2 : ℚ) ^ (1 : Int) = 2 := by norm_num
          rw [h2]; exact hJ64B)
      rw [admitCsluOp_default, admit32_of_finite _ hNar.1]
      refine ih (start + 1) _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj => ?_) i hi
      by_cases hE : j = start
      · subst hE; unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]
        refine ⟨hNar.1, fun hEv => ?_, fun hO1 => ?_⟩
        · exact (narrow_eq_of_val hOs.1 (hWMemFB j (by omega)).1
            ((hWMemFB j (by omega)).2.1.trans (by norm_num)) (hOs.2.1 hEv)).2
        · have h1 := abs_le.mp hNar.2; have h2 := abs_le.mp (hOs.2.2 hO1)
          rw [abs_le]; constructor <;> linarith
      · have hLtA : j < acc.size := by omega
        unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
        simp only [Array.getElem_push, hLtA, ↓reduceDIte]
        have hPj := hP j (by omega); unfold getB32 at hPj
        rw [dite_eq_left hLtA] at hPj; exact hPj
  exact hRec 16 0 (Array.mkEmpty 16) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))


end AcornVerif.V2.CsluPerceiving
