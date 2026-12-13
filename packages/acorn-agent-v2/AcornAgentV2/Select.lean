module

public import AcornContracts.Poly
public import AcornPrimitives.R2A2Cap
public import AcornPrimitives.R2A2CapCodec
public import AcornAgentV2.Config
public import AcornAgentV2.Encoder
public import AcornAgentV2.State

public section

namespace Acorn.V2.Agent

@[expose] def foldNatWork (n bodyWork : Nat) (κ : CostsOf AgentSite) : Nat :=
  let κR := κ ∘ AgentSite.r2a2
  n * (κR .visit + bodyWork) + κR .visit

private theorem foldNatRecCosted_within_r2 {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Acorn.R2A2Cap.R2A2CapSite α)
    (κ : CostsOf Acorn.R2A2Cap.R2A2CapSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).Within κ
      (rem * (κ .visit + bound) + κ .visit) := by
  induction rem generalizing i acc with
  | zero =>
    unfold Acorn.R2A2Cap.foldNatRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold Acorn.R2A2Cap.foldNatRecCosted
    rw [← CostedWith.bind_eq]
    have hBind := CostedWith.bind_within_all (hf acc i) (fun next => ih (i + 1) next)
    have hCh := CostedWith.charge_within (site := .visit) hBind
    refine hCh.mono ?_
    rw [Nat.succ_mul]
    omega

theorem foldNatCosted_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Acorn.R2A2Cap.R2A2CapSite α)
    (κ : CostsOf AgentSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within (κ ∘ AgentSite.r2a2) bound) :
    ((Acorn.R2A2Cap.foldNatCosted n init f).mapSite AgentSite.r2a2).Within κ
      (foldNatWork n bound κ) :=
  CostedWith.mapSite_within
    (foldNatRecCosted_within_r2 n 0 init f (κ ∘ AgentSite.r2a2) bound hf)

@[expose, noinline] def mapVecToArrCosted {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) : AgentCosted (Array β) :=
  (Acorn.R2A2Cap.foldNatCosted n (Array.mkEmpty n) fun acc i =>
    let x := if h : i < n then f (v[i]'h) else fallback
    CostedWith.op .scalarOp (acc.push x)).mapSite AgentSite.r2a2

@[expose, noinline] def sparseToParamsCosted (sp : Acorn.R2A2Cap.SparseSnapshot) :
    AgentCosted Acorn.R2A2Cap.SparseParams := do
  let valW ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.valW
  let valB ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.valB
  let gateW ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.gateW
  let gateB ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero sp.gateB
  let vSp ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero sp.vSp
  CostedWith.op .bridgeStep
    { valW := valW, valB := valB, gateW := gateW, gateB := gateB, vSp := vSp }

@[expose, noinline] def readoutToParamsCosted {actCount : Nat}
    (hd : Acorn.R2A2Cap.ReadoutSnapshot actCount) :
    AgentCosted Acorn.R2A2Cap.ReadoutParams := do
  let wLin ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.wLin
  let betaLin ← mapVecToArrCosted Bounded32.value .zero hd.betaLin
  let hLin ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.hLin
  let vLin ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero hd.vLin
  let wNl ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.wNl
  let betaNl ← mapVecToArrCosted Bounded32.value .zero hd.betaNl
  let hNl ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.hNl
  let vNl ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero hd.vNl
  let wBias ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.wBias
  let betaBias ← mapVecToArrCosted Bounded32.value .zero hd.betaBias
  let hBias ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero hd.hBias
  let vBias ← mapVecToArrCosted Acorn.R2A2Cap.NonnegFinite32.value .zero hd.vBias
  CostedWith.op .bridgeStep
    { wLin := wLin, betaLin := betaLin, hLin := hLin, vLin := vLin,
      wNl := wNl, betaNl := betaNl, hNl := hNl, vNl := vNl,
      wBias := wBias, betaBias := betaBias, hBias := hBias, vBias := vBias }

@[expose, noinline] def statsToUnitStatsCosted (st : Acorn.R2A2Cap.UnitStatsSnapshot) :
    AgentCosted Acorn.R2A2Cap.UnitStats := do
  let fMean ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero st.fMean
  let fVar ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero st.fVar
  let rankUtil ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero st.rankUtil
  let unitAge ← mapVecToArrCosted Fin.val 0 st.unitAge
  CostedWith.op .bridgeStep
    { fMean := fMean, fVar := fVar, rankUtil := rankUtil, unitAge := unitAge }

@[expose, noinline] def prevToRecordCosted {actCount : Nat}
    (pr : Acorn.R2A2Cap.PrevSnapshot actCount) :
    AgentCosted (Acorn.R2A2Cap.PrevRecord actCount) := do
  let obs ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.obs
  let feats ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.feats
  let pPre ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.pPre
  let qPre ← mapVecToArrCosted Acorn.DiagonalRtu.Finite32.value .zero pr.qPre
  CostedWith.op .bridgeStep
    { obs := obs, feats := feats, pPre := pPre, qPre := qPre,
      action := pr.action, qVal := pr.qVal.value }

@[expose, noinline] def optPrevToRecordCosted {actCount : Nat}
    (pr? : Option (Acorn.R2A2Cap.PrevSnapshot actCount)) :
    AgentCosted (Option (Acorn.R2A2Cap.PrevRecord actCount)) :=
  match pr? with
  | none => CostedWith.op .bridgeStep none
  | some p => do
    let recP ← prevToRecordCosted p
    CostedWith.op .bridgeStep (some recP)

@[expose, noinline] def snapshotToStateCosted (w : Acorn.Wire.WireInterface)
    (r2Cfg : Acorn.R2A2Cap.Config) (snap : Acorn.R2A2Cap.R2A2CapSnapshot w) :
    AgentCosted (Acorn.R2A2Cap.AgentState w) := do
  let sp ← sparseToParamsCosted snap.sparse
  let hd ← readoutToParamsCosted snap.head
  let st ← statsToUnitStatsCosted snap.stats
  let pr ← optPrevToRecordCosted snap.prev
  CostedWith.op .bridgeStep
    { cfg := r2Cfg
      rng := snap.rng.val
      stepCount := snap.stepCount.val
      gtAccrual := snap.gtAccrual.value
      sigmaR := snap.sigmaR.value
      sparse := sp
      head := hd
      stats := st
      prev := pr }

@[expose] def admitStep {α : Type} (admit : Binary32 → Option α) (arr : Array Binary32)
    (acc : Option (Array α)) (k : Nat) : Option (Array α) :=
  match acc with
  | none => none
  | some out =>
    if h : k < arr.size then
      match admit (arr[k]'h) with
      | some v => some (out.push v)
      | none => none
    else none

@[expose, noinline] def admitArrToVecCosted {α : Type} (admit : Binary32 → Option α)
    (n : Nat) (arr : Array Binary32) : AgentCosted (Option (Vector α n)) :=
  CostedWith.ite (arr.size = n)
    (fun _ => do
      let out? ← (Acorn.R2A2Cap.foldNatCosted n (some (Array.mkEmpty n)) fun acc i =>
        CostedWith.op .scalarOp (admitStep admit arr acc i)).mapSite AgentSite.r2a2
      let res :=
        match out? with
        | some out => if hOut : out.size = n then some ⟨out, hOut⟩ else none
        | none => none
      CostedWith.op .bridgeStep res)
    (fun _ => CostedWith.op .bridgeStep none)

@[expose, noinline] def agesArrToVecCosted (arr : Array Nat) :
    AgentCosted (Option (Vector (Fin Acorn.R2A2Cap.r2a2CapMaturityCap) Acorn.R2A2Cap.r2a2CapBankSize)) :=
  CostedWith.ite (arr.size = Acorn.R2A2Cap.r2a2CapBankSize)
    (fun _ => do
      let out ← (Acorn.R2A2Cap.foldNatCosted Acorn.R2A2Cap.r2a2CapBankSize
        (Array.mkEmpty Acorn.R2A2Cap.r2a2CapBankSize) fun acc i =>
          let v :=
            if h : i < arr.size then Acorn.R2A2Cap.satMaturity (arr[i]'h)
            else ⟨0, by decide⟩
          CostedWith.op .scalarOp (acc.push v)).mapSite AgentSite.r2a2
      let res :=
        if hOut : out.size = Acorn.R2A2Cap.r2a2CapBankSize then some ⟨out, hOut⟩ else none
      CostedWith.op .bridgeStep res)
    (fun _ => CostedWith.op .bridgeStep none)

@[expose] def optBind {α β : Type} (x? : Option α) (f : α → Option β) : Option β :=
  match x? with
  | none => none
  | some x => f x

private theorem optBind_eq_bind {α β : Type} (x? : Option α) (f : α → Option β) :
    optBind x? f = (x? >>= f) := by
  cases x? <;> rfl

@[expose, noinline] def sparseOfParamsCosted (sp : Acorn.R2A2Cap.SparseParams) :
    AgentCosted (Option Acorn.R2A2Cap.SparseSnapshot) := do
  let valW? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapSparseCount sp.valW
  let valB? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize sp.valB
  let gateW? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapSparseCount sp.gateW
  let gateB? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize sp.gateB
  let vSp? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize sp.vSp
  CostedWith.op .bridgeStep
    (optBind valW? fun valW =>
      optBind valB? fun valB =>
      optBind gateW? fun gateW =>
      optBind gateB? fun gateB =>
      optBind vSp? fun vSp =>
      some ⟨valW, valB, gateW, gateB, vSp⟩)

@[expose, noinline] def readoutOfParamsCosted (actCount : Nat) (hd : Acorn.R2A2Cap.ReadoutParams) :
    AgentCosted (Option (Acorn.R2A2Cap.ReadoutSnapshot actCount)) := do
  let n := actCount * Acorn.R2A2Cap.r2a2CapObsDim
  let wLin? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.wLin
  let betaLin? ← admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaLinRange) n hd.betaLin
  let hLin? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.hLin
  let vLin? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n hd.vLin
  let wNl? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.wNl
  let betaNl? ← admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaNlRange) n hd.betaNl
  let hNl? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit n hd.hNl
  let vNl? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit n hd.vNl
  let wBias? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit actCount hd.wBias
  let betaBias? ←
    admitArrToVecCosted (Bounded32.admit Acorn.R2A2Cap.r2a2CapBetaBiasRange) actCount hd.betaBias
  let hBias? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit actCount hd.hBias
  let vBias? ← admitArrToVecCosted Acorn.R2A2Cap.NonnegFinite32.admit actCount hd.vBias
  CostedWith.op .bridgeStep
    (optBind wLin? fun wLin =>
      optBind betaLin? fun betaLin =>
      optBind hLin? fun hLin =>
      optBind vLin? fun vLin =>
      optBind wNl? fun wNl =>
      optBind betaNl? fun betaNl =>
      optBind hNl? fun hNl =>
      optBind vNl? fun vNl =>
      optBind wBias? fun wBias =>
      optBind betaBias? fun betaBias =>
      optBind hBias? fun hBias =>
      optBind vBias? fun vBias =>
      some ⟨wLin, betaLin, hLin, vLin, wNl, betaNl, hNl, vNl, wBias, betaBias, hBias, vBias⟩)

@[expose, noinline] def statsOfUnitStatsCosted (st : Acorn.R2A2Cap.UnitStats) :
    AgentCosted (Option Acorn.R2A2Cap.UnitStatsSnapshot) := do
  let fMean? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize st.fMean
  let fVar? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize st.fVar
  let rankUtil? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize st.rankUtil
  let unitAge? ← agesArrToVecCosted st.unitAge
  CostedWith.op .bridgeStep
    (optBind fMean? fun fMean =>
      optBind fVar? fun fVar =>
      optBind rankUtil? fun rankUtil =>
      optBind unitAge? fun unitAge =>
      some ⟨fMean, fVar, rankUtil, unitAge⟩)

@[expose, noinline] def prevOfRecordCosted {actCount : Nat}
    (pr : Acorn.R2A2Cap.PrevRecord actCount) :
    AgentCosted (Option (Acorn.R2A2Cap.PrevSnapshot actCount)) := do
  let obs? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapObsDim pr.obs
  let feats? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize pr.feats
  let pPre? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize pr.pPre
  let qPre? ← admitArrToVecCosted Acorn.DiagonalRtu.Finite32.admit
    Acorn.R2A2Cap.r2a2CapBankSize pr.qPre
  CostedWith.op .bridgeStep
    (optBind obs? fun obs =>
      optBind feats? fun feats =>
      optBind pPre? fun pPre =>
      optBind qPre? fun qPre =>
      optBind (Acorn.DiagonalRtu.Finite32.admit pr.qVal) fun qVal =>
      some ⟨obs, feats, pPre, qPre, pr.action, qVal⟩)

@[expose, noinline] def optPrevOfRecordCosted {actCount : Nat}
    (pr? : Option (Acorn.R2A2Cap.PrevRecord actCount)) :
    AgentCosted (Option (Option (Acorn.R2A2Cap.PrevSnapshot actCount))) :=
  match pr? with
  | none => CostedWith.op .bridgeStep (some none)
  | some p => do
    let pSnap? ← prevOfRecordCosted p
    CostedWith.op .bridgeStep (pSnap?.map some)

@[expose, noinline] def stateToSnapshotCosted (w : Acorn.Wire.WireInterface)
    (s : Acorn.R2A2Cap.AgentState w) :
    AgentCosted (Option (Acorn.R2A2Cap.R2A2CapSnapshot w)) := do
  let sp? ← sparseOfParamsCosted s.sparse
  let hd? ← readoutOfParamsCosted w.iface.maxActions.word.toNat s.head
  let st? ← statsOfUnitStatsCosted s.stats
  let pr? ← optPrevOfRecordCosted s.prev
  CostedWith.op .bridgeStep
    (optBind (Acorn.CompactTrunk.admitNonZeroXoshiro s.rng) fun rng =>
      optBind (Acorn.DiagonalRtu.Finite32.admit s.gtAccrual) fun gtAccrual =>
      optBind (Acorn.R2A2Cap.NonnegFinite32.admit s.sigmaR) fun sigmaR =>
      optBind sp? fun sp =>
      optBind hd? fun hd =>
      optBind st? fun st =>
      optBind pr? fun pr =>
      some ⟨rng, Acorn.R2A2Cap.satMaturity s.stepCount, gtAccrual, sigmaR, sp, hd, st, pr⟩)

@[expose, noinline] def r2a2StepSnapshotCosted (w : Acorn.Wire.WireInterface)
    (r2Cfg : Acorn.R2A2Cap.Config) (snap : Acorn.R2A2Cap.R2A2CapSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    AgentCosted (Fin w.iface.maxActions.word.toNat × Acorn.R2A2Cap.R2A2CapSnapshot w) := do
  let rawState ← snapshotToStateCosted w r2Cfg snap
  let r2Res ← (Acorn.R2A2Cap.r2a2CapStepCosted w rawState percept).mapSite AgentSite.r2a2
  let nextSnap? ← stateToSnapshotCosted w r2Res.2
  let nextSnap := match nextSnap? with
    | some ns => ns
    | none => snap
  CostedWith.op .bridgeStep (r2Res.1, nextSnap)

structure SmdpStepSignals (cfg : AgentConfig) (HookState : Type) where
  nextHookState : HookState
  trackEvent : Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount
  optionTargetProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionTermProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionNextPolicies :
    Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
      cfg.optionCount

structure SmdpHook (cfg : AgentConfig) (HookState : Type) where
  initial : HookState
  stepSignalsCosted : HookState → Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig →
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim →
    Acorn.Poly.ActionMask cfg.maxActions →
    Fin cfg.maxActions.word.toNat →
    AgentCosted (SmdpStepSignals cfg HookState)

def defaultTrackEventCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount) :=
  CostedWith.dite (0 < cfg.optionCount)
    (fun hOpt =>
      if planner.track.isIdle then do
        let bestOpt ← (Acorn.V2.SmdpOptionPlanner.smdpChooseOptionCosted planner zLatent hOpt).mapSite
          AgentSite.smdp
        CostedWith.op .smdpHook
          (Acorn.V2.SmdpOptionPlanner.TrackEvent.startExecuting bestOpt.1)
      else
        CostedWith.op .smdpHook Acorn.V2.SmdpOptionPlanner.TrackEvent.terminate)
    (fun _ => CostedWith.op .smdpHook Acorn.V2.SmdpOptionPlanner.TrackEvent.stay)

theorem defaultTrackEvent_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hOpt : 0 < cfg.optionCount) (hIdle : planner.track = .idle) :
    ∃ opt : Fin cfg.optionCount,
      (defaultTrackEventCosted cfg planner zLatent).val =
        Acorn.V2.SmdpOptionPlanner.TrackEvent.startExecuting opt := by
  unfold defaultTrackEventCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt, hIdle]
  simp only [Acorn.V2.LatentActionModel.OptionTrack.isIdle, ↓reduceIte,
    CostedWith.bind_val, CostedWith.op_val]
  exact ⟨_, rfl⟩

theorem defaultTrackEvent_not_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hOpt : 0 < cfg.optionCount) (hNotIdle : planner.track.isIdle = false) :
    (defaultTrackEventCosted cfg planner zLatent).val =
      Acorn.V2.SmdpOptionPlanner.TrackEvent.terminate := by
  unfold defaultTrackEventCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt, hNotIdle]
  simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]

def defaultOptionNextPoliciesCosted (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fallback : { a : Fin cfg.maxActions.word.toNat // mask.allowed[a] = true }) :
    AgentCosted
      (Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
        cfg.optionCount) :=
  CostedWith.ofFn fun opt : Fin cfg.optionCount =>
    let target := v2OptionTargetActionWithFallback cfg mask fallback opt
    CostedWith.ofFn fun a : Fin cfg.maxActions.word.toNat =>
      CostedWith.op .smdpHook
        (if a.val = target.val then
          Acorn.V2.LatentActionModel.oneUnit
        else
          Acorn.V2.LatentActionModel.zeroUnit)

def defaultStepSignalsCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    AgentCosted (SmdpStepSignals cfg Unit) := do
  let trackEvent ← defaultTrackEventCosted cfg planner zLatent
  let fallback ← firstLegalActionCosted mask
  let optTargets ← CostedWith.ofFn fun opt : Fin cfg.optionCount =>
    CostedWith.op .smdpHook
      (if action.val = (v2OptionTargetActionWithFallback cfg mask fallback opt).val then
        Acorn.V2.LatentActionModel.oneUnit
      else
        Acorn.V2.LatentActionModel.zeroUnit)
  let optTerms ← CostedWith.ofFn fun _ : Fin cfg.optionCount =>
    CostedWith.op .smdpHook defaultOptionTermProb
  let optNextPols ← defaultOptionNextPoliciesCosted cfg mask fallback
  CostedWith.op .smdpHook ⟨(), trackEvent, optTargets, optTerms, optNextPols⟩

@[expose] def defaultSmdpHook (cfg : AgentConfig) : SmdpHook cfg Unit where
  initial := ()
  stepSignalsCosted _ planner zLatent mask action :=
    defaultStepSignalsCosted cfg planner zLatent mask action

theorem defaultStepSignals_fields (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    let sig := (defaultStepSignalsCosted cfg planner zLatent mask action).val
    sig.trackEvent = (defaultTrackEventCosted cfg planner zLatent).val ∧
      sig.optionTargetProbs = v2OptionTargetProbs cfg mask action ∧
      sig.optionTermProbs = v2OptionTermProbs cfg ∧
      sig.optionNextPolicies = v2OptionNextPolicies cfg mask zLatent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [defaultStepSignalsCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
  · simp only [defaultStepSignalsCosted, v2OptionTargetProbs, v2OptionTargetAction, v2FirstLegal,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    rfl
  · simp only [defaultStepSignalsCosted, v2OptionTermProbs,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    ext k hk
    rw [Vector.getElem_ofFn, Vector.getElem_replicate hk]
  · simp only [defaultStepSignalsCosted, defaultOptionNextPoliciesCosted,
      v2OptionNextPolicies, v2OptionPolicy, v2OptionPolicyWithFallback, v2FirstLegal,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    rfl

structure RtuForwardOutput (cfg : AgentConfig) where
  nextRtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim

def unitScalarVecToBinary32Costed {n : Nat}
    (v : Vector Acorn.Poly.UnitScalar n) : AgentCosted (Vector Binary32 n) :=
  CostedWith.ofFn fun i : Fin n => CostedWith.op .bridgeStep (v.get i).value

def rtuOutToLatentCosted (cfg : AgentConfig)
    (out : Acorn.DiagonalRtu.LinearStepOutput cfg.rtuUnits) :
    AgentCosted (Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :=
  CostedWith.ofFn fun idx : Fin cfg.latentDim =>
    let v :=
      if h : idx.val < cfg.rtuUnits then
        out.out1[idx.val]'h
      else
        out.out2[idx.val - cfg.rtuUnits]'(by
          have hLt := idx.isLt
          unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim at hLt
          omega)
    CostedWith.op .bridgeStep (Bounded32.project Acorn.Poly.unitSigned v)

def encodeAndRtuLatentCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted (RtuForwardOutput cfg) := do
  let obsUnit ← encodeObsCosted cfg obs
  let obs32 ← unitScalarVecToBinary32Costed obsUnit
  let rtuRes ← (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
    obs32).mapSite AgentSite.rtu
  let zLatent ← rtuOutToLatentCosted cfg rtuRes.1
  CostedWith.op .bridgeStep ⟨rtuRes.2, zLatent⟩

private theorem foldNatRec_map_aux {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) :
    ∀ (rem i : Nat) (acc : Array β)
      (_hSum : i + rem = n)
      (_hSz : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(by omega) = f (v[j]'(by omega))) →
      ∃ hSz : (Acorn.R2A2Cap.foldNatRec rem i acc (fun a k =>
        a.push (if h : k < n then f (v[k]'h) else fallback))).size = n,
      ∀ j (hj : j < n),
        (Acorn.R2A2Cap.foldNatRec rem i acc (fun a k =>
          a.push (if h : k < n then f (v[k]'h) else fallback)))[j]'(hSz.symm ▸ hj) =
          f (v[j]'hj)
  | 0, i, acc, hSum, hSz, hPrev => by
    have hi : i = n := by omega
    subst hi
    exact ⟨hSz, fun j hj => hPrev j hj⟩
  | rem + 1, i, acc, hSum, hSz, hPrev => by
    have hiLt : i < n := by omega
    have hNext := foldNatRec_map_aux f fallback v rem (i + 1)
      (acc.push (if h : i < n then f (v[i]'h) else fallback))
      (by omega) (by rw [Array.size_push, hSz])
      (fun j hj => by
        by_cases hji : j < i
        · rw [Array.getElem_push_lt (by omega)]
          exact hPrev j hji
        · have hEq : j = i := by omega
          subst hEq
          have hPush :
              (acc.push (if h : j < n then f (v[j]'h) else fallback))[j]'(by rw [Array.size_push, hSz]; omega) =
                (if h : j < n then f (v[j]'h) else fallback) := by
            simpa only [hSz] using Array.getElem_push_eq (xs := acc)
              (x := if h : j < n then f (v[j]'h) else fallback)
          rw [hPush]
          simp [hiLt])
    simpa [Acorn.R2A2Cap.foldNatRec] using hNext

private theorem foldNat_map_eq {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) :
    Acorn.R2A2Cap.foldNat n (Array.mkEmpty n) (fun a k =>
      a.push (if h : k < n then f (v[k]'h) else fallback)) =
      Acorn.R2A2Cap.mapVectorToArray f v := by
  obtain ⟨hSz, hGet⟩ := foldNatRec_map_aux f fallback v n 0 (Array.mkEmpty n)
    (Nat.zero_add n) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
  apply Array.ext
  · rw [Acorn.R2A2Cap.mapVectorToArray, Array.size_map, Vector.size_toArray]
    exact hSz
  · intro j hj1 hj2
    have hjN : j < n := by rw [Acorn.R2A2Cap.foldNat, hSz] at hj1; exact hj1
    have hG := hGet j hjN
    dsimp only [Acorn.R2A2Cap.foldNat, Acorn.R2A2Cap.mapVectorToArray] at hj1 hj2 ⊢
    rw [Array.getElem_map]
    exact hG

theorem mapVecToArrCosted_val {α β : Type} (f : α → β) (fallback : β) {n : Nat}
    (v : Vector α n) :
    (mapVecToArrCosted f fallback v).val = Acorn.R2A2Cap.mapVectorToArray f v := by
  unfold mapVecToArrCosted
  rw [CostedWith.mapSite_val, Acorn.R2A2Cap.foldNatCosted_val]
  simpa only [CostedWith.op_val] using foldNat_map_eq f fallback v

theorem snapshotToStateCosted_val (w : Acorn.Wire.WireInterface)
    (r2Cfg : Acorn.R2A2Cap.Config) (hCfg : r2Cfg = Acorn.R2A2Cap.Config.forWire w)
    (snap : Acorn.R2A2Cap.R2A2CapSnapshot w) :
    (snapshotToStateCosted w r2Cfg snap).val = snap.toState w := by
  subst hCfg
  unfold snapshotToStateCosted sparseToParamsCosted readoutToParamsCosted
    statsToUnitStatsCosted optPrevToRecordCosted prevToRecordCosted
    Acorn.R2A2Cap.R2A2CapSnapshot.toState Acorn.R2A2Cap.sparseToParams
    Acorn.R2A2Cap.readoutToParams Acorn.R2A2Cap.statsToUnitStats Acorn.R2A2Cap.prevToRecord
  cases snap.prev with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val, mapVecToArrCosted_val, Option.map_none]
  | some p =>
    simp only [CostedWith.bind_val, CostedWith.op_val, mapVecToArrCosted_val, Option.map_some]

private theorem foldNatRec_admit_none {α : Type} (admit : Binary32 → Option α)
    (arr : Array Binary32) :
    ∀ (rem i : Nat),
      Acorn.R2A2Cap.foldNatRec rem i (none : Option (Array α)) (admitStep admit arr) = none
  | 0, _ => rfl
  | rem + 1, i => foldNatRec_admit_none admit arr rem (i + 1)

private theorem foldNatRec_admit_eq {α : Type} (admit : Binary32 → Option α)
    (arr : Array Binary32) :
    ∀ (rem i : Nat) (acc : Array α),
      Acorn.R2A2Cap.foldNatRec rem i (some acc) (admitStep admit arr) =
      Acorn.R2A2Cap.admitArrayRec? admit arr rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold Acorn.R2A2Cap.foldNatRec Acorn.R2A2Cap.admitArrayRec? admitStep
    by_cases h : i < arr.size
    · simp only [h, ↓reduceDIte]
      cases hAdm : admit (arr[i]'h) with
      | none => exact foldNatRec_admit_none admit arr rem (i + 1)
      | some v => exact foldNatRec_admit_eq admit arr rem (i + 1) (acc.push v)
    · simp only [h, ↓reduceDIte]
      exact foldNatRec_admit_none admit arr rem (i + 1)

theorem admitArrToVecCosted_val {α : Type} (admit : Binary32 → Option α)
    (n : Nat) (arr : Array Binary32) :
    (admitArrToVecCosted admit n arr).val = Acorn.R2A2Cap.admitArrayToVector? admit n arr := by
  unfold admitArrToVecCosted Acorn.R2A2Cap.admitArrayToVector?
  rw [CostedWith.ite_val]
  by_cases hSz : arr.size = n
  · simp only [hSz, ↓reduceIte, ↓reduceDIte, CostedWith.bind_val, CostedWith.mapSite_val,
      Acorn.R2A2Cap.foldNatCosted_val, CostedWith.op_val, Acorn.R2A2Cap.foldNat]
    rw [foldNatRec_admit_eq admit arr n 0 (Array.mkEmpty n)]
    cases Acorn.R2A2Cap.admitArrayRec? admit arr n 0 (Array.mkEmpty n) <;> rfl
  · simp only [hSz, ↓reduceIte, ↓reduceDIte, CostedWith.op_val]

private theorem foldNatRec_ages_aux (arr : Array Nat) (hSz : arr.size = Acorn.R2A2Cap.r2a2CapBankSize) :
    ∀ (rem i : Nat) (acc : Array (Fin Acorn.R2A2Cap.r2a2CapMaturityCap))
      (_hSum : i + rem = Acorn.R2A2Cap.r2a2CapBankSize)
      (_hAcc : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(by omega) = Acorn.R2A2Cap.satMaturity (arr[j]'(by omega))) →
      ∃ hOut : (Acorn.R2A2Cap.foldNatRec rem i acc (fun a k =>
        a.push (if h : k < arr.size then Acorn.R2A2Cap.satMaturity (arr[k]'h) else ⟨0, by decide⟩))).size =
          Acorn.R2A2Cap.r2a2CapBankSize,
      ∀ j (hj : j < Acorn.R2A2Cap.r2a2CapBankSize),
        (Acorn.R2A2Cap.foldNatRec rem i acc (fun a k =>
          a.push (if h : k < arr.size then Acorn.R2A2Cap.satMaturity (arr[k]'h) else ⟨0, by decide⟩)))[j]'(
            hOut.symm ▸ hj) = Acorn.R2A2Cap.satMaturity (arr[j]'(by omega))
  | 0, i, acc, hSum, hAcc, hPrev => by
    have hi : i = Acorn.R2A2Cap.r2a2CapBankSize := by omega
    subst hi
    exact ⟨hAcc, fun j hj => hPrev j hj⟩
  | rem + 1, i, acc, hSum, hAcc, hPrev => by
    have hiLt : i < arr.size := by omega
    have hNext := foldNatRec_ages_aux arr hSz rem (i + 1)
      (acc.push (if h : i < arr.size then Acorn.R2A2Cap.satMaturity (arr[i]'h) else ⟨0, by decide⟩))
      (by omega) (by rw [Array.size_push, hAcc])
      (fun j hj => by
        by_cases hji : j < i
        · rw [Array.getElem_push_lt (by omega)]
          exact hPrev j hji
        · have hEq : j = i := by omega
          subst hEq
          have hPush :
              (acc.push (if h : j < arr.size then Acorn.R2A2Cap.satMaturity (arr[j]'h)
                else ⟨0, by decide⟩))[j]'(by rw [Array.size_push, hAcc]; omega) =
                (if h : j < arr.size then Acorn.R2A2Cap.satMaturity (arr[j]'h)
                  else ⟨0, by decide⟩) := by
            simpa only [hAcc] using Array.getElem_push_eq (xs := acc)
              (x := if h : j < arr.size then Acorn.R2A2Cap.satMaturity (arr[j]'h)
                else ⟨0, by decide⟩)
          rw [hPush]
          simp [hiLt])
    simpa [Acorn.R2A2Cap.foldNatRec] using hNext

theorem agesArrToVecCosted_val (arr : Array Nat) :
    (agesArrToVecCosted arr).val = Acorn.R2A2Cap.agesToVector? arr := by
  unfold agesArrToVecCosted Acorn.R2A2Cap.agesToVector?
  rw [CostedWith.ite_val]
  by_cases hSz : arr.size = Acorn.R2A2Cap.r2a2CapBankSize
  · rw [ite_eq_left hSz, dite_eq_left hSz, CostedWith.bind_val,
      CostedWith.mapSite_val, Acorn.R2A2Cap.foldNatCosted_val, CostedWith.op_val]
    obtain ⟨hOut, hGet⟩ := foldNatRec_ages_aux arr hSz Acorn.R2A2Cap.r2a2CapBankSize 0
      (Array.mkEmpty Acorn.R2A2Cap.r2a2CapBankSize) (Nat.zero_add _) rfl
      (fun j hj => absurd hj (Nat.not_lt_zero j))
    have hOutSz :
        (Acorn.R2A2Cap.foldNat Acorn.R2A2Cap.r2a2CapBankSize
          (Array.mkEmpty Acorn.R2A2Cap.r2a2CapBankSize)
          (fun a k => (CostedWith.op Acorn.R2A2Cap.R2A2CapSite.scalarOp
            (a.push (if h : k < arr.size then Acorn.R2A2Cap.satMaturity (arr[k]'h)
              else ⟨0, by decide⟩))).val)).size = Acorn.R2A2Cap.r2a2CapBankSize := by
      simpa only [Acorn.R2A2Cap.foldNat, CostedWith.op_val] using hOut
    rw [dite_eq_left hOutSz]
    apply congrArg some
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, Vector.getElem_mk]
    simpa only [Acorn.R2A2Cap.foldNat, CostedWith.op_val] using hGet j hj
  · rw [ite_eq_right hSz, dite_eq_right hSz, CostedWith.op_val]

theorem sparseOfParamsCosted_val (sp : Acorn.R2A2Cap.SparseParams) :
    (sparseOfParamsCosted sp).val = Acorn.R2A2Cap.sparseOfParams? sp := by
  unfold sparseOfParamsCosted Acorn.R2A2Cap.sparseOfParams?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem readoutOfParamsCosted_val (actCount : Nat) (hd : Acorn.R2A2Cap.ReadoutParams) :
    (readoutOfParamsCosted actCount hd).val = Acorn.R2A2Cap.readoutOfParams? actCount hd := by
  unfold readoutOfParamsCosted Acorn.R2A2Cap.readoutOfParams?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem statsOfUnitStatsCosted_val (st : Acorn.R2A2Cap.UnitStats) :
    (statsOfUnitStatsCosted st).val = Acorn.R2A2Cap.statsOfUnitStats? st := by
  unfold statsOfUnitStatsCosted Acorn.R2A2Cap.statsOfUnitStats?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val,
    agesArrToVecCosted_val, optBind_eq_bind]

theorem prevOfRecordCosted_val {actCount : Nat} (pr : Acorn.R2A2Cap.PrevRecord actCount) :
    (prevOfRecordCosted pr).val = Acorn.R2A2Cap.prevOfRecord? pr := by
  unfold prevOfRecordCosted Acorn.R2A2Cap.prevOfRecord?
  simp only [CostedWith.bind_val, CostedWith.op_val, admitArrToVecCosted_val, optBind_eq_bind]

theorem optPrevOfRecordCosted_val {actCount : Nat}
    (pr? : Option (Acorn.R2A2Cap.PrevRecord actCount)) :
    (optPrevOfRecordCosted pr?).val =
      match pr? with
      | none => some none
      | some p => (Acorn.R2A2Cap.prevOfRecord? p).map some := by
  unfold optPrevOfRecordCosted
  cases pr? with
  | none => simp only [CostedWith.op_val]
  | some p => simp only [CostedWith.bind_val, CostedWith.op_val, prevOfRecordCosted_val]

theorem stateToSnapshotCosted_val (w : Acorn.Wire.WireInterface)
    (s : Acorn.R2A2Cap.AgentState w) :
    (stateToSnapshotCosted w s).val = Acorn.R2A2Cap.R2A2CapSnapshot.ofState w s := by
  unfold stateToSnapshotCosted Acorn.R2A2Cap.R2A2CapSnapshot.ofState
  simp only [CostedWith.bind_val, CostedWith.op_val, sparseOfParamsCosted_val,
    readoutOfParamsCosted_val, statsOfUnitStatsCosted_val, optPrevOfRecordCosted_val,
    optBind_eq_bind]
  cases s.prev <;> rfl

theorem r2a2StepSnapshotCosted_val (w : Acorn.Wire.WireInterface)
    (r2Cfg : Acorn.R2A2Cap.Config) (hCfg : r2Cfg = Acorn.R2A2Cap.Config.forWire w)
    (snap : Acorn.R2A2Cap.R2A2CapSnapshot w) (percept : Acorn.Poly.PolyPercept w.iface) :
    let raw := Acorn.R2A2Cap.r2a2CapStep w (snap.toState w) percept
    (r2a2StepSnapshotCosted w r2Cfg snap percept).val =
      (raw.1, (Acorn.R2A2Cap.R2A2CapSnapshot.ofState w raw.2).getD snap) := by
  unfold r2a2StepSnapshotCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
    snapshotToStateCosted_val w r2Cfg hCfg, Acorn.R2A2Cap.r2a2CapStepCosted_val,
    stateToSnapshotCosted_val]
  cases Acorn.R2A2Cap.R2A2CapSnapshot.ofState w (Acorn.R2A2Cap.r2a2CapStep w (snap.toState w) percept).2 <;>
    rfl

@[expose] def snapshotToStateWork (actCount : Nat) (κ : CostsOf AgentSite) : Nat :=
  let sc := κ (.r2a2 .scalarOp)
  let br := κ .bridgeStep
  let spW :=
    foldNatWork 512 sc κ + foldNatWork 64 sc κ + foldNatWork 512 sc κ +
      foldNatWork 64 sc κ + foldNatWork 64 sc κ + br
  let n := actCount * 64
  let hdW :=
    foldNatWork n sc κ + foldNatWork n sc κ + foldNatWork n sc κ + foldNatWork n sc κ +
      foldNatWork n sc κ + foldNatWork n sc κ + foldNatWork n sc κ + foldNatWork n sc κ +
      foldNatWork actCount sc κ + foldNatWork actCount sc κ +
      foldNatWork actCount sc κ + foldNatWork actCount sc κ + br
  let stW :=
    foldNatWork 64 sc κ + foldNatWork 64 sc κ + foldNatWork 64 sc κ + foldNatWork 64 sc κ + br
  let prW :=
    foldNatWork 64 sc κ + foldNatWork 64 sc κ + foldNatWork 64 sc κ + foldNatWork 64 sc κ + br + br
  spW + hdW + stW + prW + br

@[expose] def stateToSnapshotWork (actCount : Nat) (κ : CostsOf AgentSite) : Nat :=
  let sc := κ (.r2a2 .scalarOp)
  let br := κ .bridgeStep
  let spW :=
    (foldNatWork 512 sc κ + br) + (foldNatWork 64 sc κ + br) +
      (foldNatWork 512 sc κ + br) + (foldNatWork 64 sc κ + br) +
      (foldNatWork 64 sc κ + br) + br
  let n := actCount * 64
  let hdW :=
    (foldNatWork n sc κ + br) + (foldNatWork n sc κ + br) +
      (foldNatWork n sc κ + br) + (foldNatWork n sc κ + br) +
      (foldNatWork n sc κ + br) + (foldNatWork n sc κ + br) +
      (foldNatWork n sc κ + br) + (foldNatWork n sc κ + br) +
      (foldNatWork actCount sc κ + br) + (foldNatWork actCount sc κ + br) +
      (foldNatWork actCount sc κ + br) + (foldNatWork actCount sc κ + br) + br
  let stW :=
    (foldNatWork 64 sc κ + br) + (foldNatWork 64 sc κ + br) +
      (foldNatWork 64 sc κ + br) + (foldNatWork 64 sc κ + br) + br
  let prW :=
    (foldNatWork 64 sc κ + br) + (foldNatWork 64 sc κ + br) +
      (foldNatWork 64 sc κ + br) + (foldNatWork 64 sc κ + br) + br + br
  spW + hdW + stW + prW + br

theorem snapshotToStateCosted_within (w : Acorn.Wire.WireInterface)
    (r2Cfg : Acorn.R2A2Cap.Config) (snap : Acorn.R2A2Cap.R2A2CapSnapshot w)
    (κ : CostsOf AgentSite) :
    (snapshotToStateCosted w r2Cfg snap).Within κ
      (snapshotToStateWork w.iface.maxActions.word.toNat κ) := by
  have hMap : ∀ {α β : Type} (f : α → β) (fb : β) {n : Nat} (v : Vector α n),
      (mapVecToArrCosted f fb v).Within κ (foldNatWork n (κ (.r2a2 .scalarOp)) κ) := by
    intro α β f fb n v
    exact foldNatCosted_within _ _ _ κ _ fun _ _ =>
      CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.r2a2)
  have hSp : (sparseToParamsCosted snap.sparse).Within κ
      (foldNatWork 512 (κ (.r2a2 .scalarOp)) κ + foldNatWork 64 (κ (.r2a2 .scalarOp)) κ +
        foldNatWork 512 (κ (.r2a2 .scalarOp)) κ + foldNatWork 64 (κ (.r2a2 .scalarOp)) κ +
        foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) := by
    unfold sparseToParamsCosted
    refine (CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapSparseCount, Acorn.R2A2Cap.r2a2CapBankSize]
    omega
  have hHd : (readoutToParamsCosted snap.head).Within κ
      (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ +
        foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ +
        foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ +
        foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ +
        foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ +
        κ .bridgeStep) := by
    unfold readoutToParamsCosted
    refine (CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize]
    omega
  have hSt : (statsToUnitStatsCosted snap.stats).Within κ
      (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + foldNatWork 64 (κ (.r2a2 .scalarOp)) κ +
        foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + foldNatWork 64 (κ (.r2a2 .scalarOp)) κ +
        κ .bridgeStep) := by
    unfold statsToUnitStatsCosted
    refine (CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.bind_within_all (hMap _ _ _) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapBankSize]
    omega
  have hPr : (optPrevToRecordCosted snap.prev).Within κ
      (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + foldNatWork 64 (κ (.r2a2 .scalarOp)) κ +
        foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + foldNatWork 64 (κ (.r2a2 .scalarOp)) κ +
        κ .bridgeStep + κ .bridgeStep) := by
    unfold optPrevToRecordCosted
    cases snap.prev with
    | none =>
      refine (CostedWith.op_within .bridgeStep none κ).mono ?_
      omega
    | some p =>
      unfold prevToRecordCosted
      refine (CostedWith.bind_within_all
        (CostedWith.bind_within_all (hMap _ _ p.obs) fun _ =>
          CostedWith.bind_within_all (hMap _ _ p.feats) fun _ =>
          CostedWith.bind_within_all (hMap _ _ p.pPre) fun _ =>
          CostedWith.bind_within_all (hMap _ _ p.qPre) fun _ =>
          CostedWith.op_within .bridgeStep _ κ)
        fun _ => CostedWith.op_within .bridgeStep _ κ).mono ?_
      dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize]
      omega
  unfold snapshotToStateCosted snapshotToStateWork
  refine (CostedWith.bind_within_all hSp fun _ =>
    CostedWith.bind_within_all hHd fun _ =>
    CostedWith.bind_within_all hSt fun _ =>
    CostedWith.bind_within_all hPr fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only
  omega

theorem stateToSnapshotCosted_within (w : Acorn.Wire.WireInterface)
    (s : Acorn.R2A2Cap.AgentState w) (κ : CostsOf AgentSite) :
    (stateToSnapshotCosted w s).Within κ
      (stateToSnapshotWork w.iface.maxActions.word.toNat κ) := by
  have hAdm : ∀ {α : Type} (admit : Binary32 → Option α) (n : Nat) (arr : Array Binary32),
      (admitArrToVecCosted admit n arr).Within κ
        (foldNatWork n (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) := by
    intro α admit n arr
    unfold admitArrToVecCosted
    exact CostedWith.ite_within
      (fun _ => CostedWith.bind_within_all
        (foldNatCosted_within _ _ _ κ _ fun _ _ => CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.r2a2))
        fun _ => CostedWith.op_within .bridgeStep _ κ)
      (fun _ => (CostedWith.op_within .bridgeStep none κ).mono (by omega))
  have hAge : ∀ arr,
      (agesArrToVecCosted arr).Within κ (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) := by
    intro arr
    unfold agesArrToVecCosted
    exact CostedWith.ite_within
      (fun _ => CostedWith.bind_within_all
        (foldNatCosted_within _ _ _ κ _ fun _ _ => CostedWith.op_within .scalarOp _ (κ ∘ AgentSite.r2a2))
        fun _ => CostedWith.op_within .bridgeStep _ κ)
      (fun _ => (CostedWith.op_within .bridgeStep none κ).mono (by omega))
  have hSp : (sparseOfParamsCosted s.sparse).Within κ
      ((foldNatWork 512 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 512 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) + κ .bridgeStep) := by
    unfold sparseOfParamsCosted
    refine (CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapSparseCount, Acorn.R2A2Cap.r2a2CapBankSize]
    omega
  have hHd : (readoutOfParamsCosted w.iface.maxActions.word.toNat s.head).Within κ
      ((foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork (w.iface.maxActions.word.toNat * 64) (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork w.iface.maxActions.word.toNat (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        κ .bridgeStep) := by
    unfold readoutOfParamsCosted
    refine (CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize]
    omega
  have hSt : (statsOfUnitStatsCosted s.stats).Within κ
      ((foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) + κ .bridgeStep) := by
    unfold statsOfUnitStatsCosted
    refine (CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
      CostedWith.bind_within_all (hAge _) fun _ =>
      CostedWith.op_within .bridgeStep _ κ).mono ?_
    dsimp only [Acorn.R2A2Cap.r2a2CapBankSize]
    omega
  have hPr : (optPrevOfRecordCosted s.prev).Within κ
      ((foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        (foldNatWork 64 (κ (.r2a2 .scalarOp)) κ + κ .bridgeStep) +
        κ .bridgeStep + κ .bridgeStep) := by
    unfold optPrevOfRecordCosted
    cases s.prev with
    | none =>
      refine (CostedWith.op_within .bridgeStep _ κ).mono ?_
      omega
    | some p =>
      unfold prevOfRecordCosted
      refine (CostedWith.bind_within_all
        (CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
          CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
          CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
          CostedWith.bind_within_all (hAdm _ _ _) fun _ =>
          CostedWith.op_within .bridgeStep _ κ)
        fun _ => CostedWith.op_within .bridgeStep _ κ).mono ?_
      dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize]
      omega
  unfold stateToSnapshotCosted stateToSnapshotWork
  refine (CostedWith.bind_within_all hSp fun _ =>
    CostedWith.bind_within_all hHd fun _ =>
    CostedWith.bind_within_all hSt fun _ =>
    CostedWith.bind_within_all hPr fun _ =>
    CostedWith.op_within .bridgeStep _ κ).mono ?_
  dsimp only
  omega

@[expose] def defaultTrackEventWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Acorn.V2.SmdpOptionPlanner.smdpChooseOptionWorkBound cfg.plannerConfig (κ ∘ AgentSite.smdp) +
    κ .smdpHook

@[expose] def defaultStepSignalsWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  defaultTrackEventWork cfg κ +
    (firstLegalActionWork cfg.maxActions.word.toNat κ +
      (Library.ofFn.work (κ .visit) cfg.optionCount (κ .smdpHook) +
        (Library.ofFn.work (κ .visit) cfg.optionCount (κ .smdpHook) +
          (Library.ofFn.work (κ .visit) cfg.optionCount
            (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .smdpHook)) +
            κ .smdpHook))))

@[expose] def encodeAndRtuLatentWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  encodeObsWork cfg maxTokens maxScalars κ +
    (Library.ofFn.work (κ .visit) cfg.obsDim (κ .bridgeStep) +
      (Acorn.DiagonalRtu.linearStepWork (κ ∘ AgentSite.rtu) cfg.rtuUnits cfg.obsDim +
        (Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep) + κ .bridgeStep)))

theorem defaultTrackEventCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (κ : CostsOf AgentSite) :
    (defaultTrackEventCosted cfg planner zLatent).Within κ (defaultTrackEventWork cfg κ) := by
  unfold defaultTrackEventCosted defaultTrackEventWork
  refine CostedWith.dite_within (fun hOpt => ?_) (fun _ => ?_)
  · cases planner.track.isIdle with
    | true =>
      simp only [↓reduceIte]
      exact CostedWith.bind_within_all
        (CostedWith.mapSite_within
          (Acorn.V2.SmdpOptionPlanner.smdpChooseOptionCosted_within planner zLatent hOpt _))
        fun _ => CostedWith.op_within .smdpHook _ κ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (CostedWith.op_within .smdpHook _ κ).mono (Nat.le_add_left _ _)
  · exact (CostedWith.op_within .smdpHook _ κ).mono (Nat.le_add_left _ _)

theorem defaultStepSignalsCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) (κ : CostsOf AgentSite) :
    (defaultStepSignalsCosted cfg planner zLatent mask action).Within κ
      (defaultStepSignalsWork cfg κ) := by
  unfold defaultStepSignalsCosted defaultStepSignalsWork defaultOptionNextPoliciesCosted
  refine CostedWith.bind_within_all (defaultTrackEventCosted_within cfg planner zLatent κ) fun _ => ?_
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  exact CostedWith.op_within .smdpHook _ κ

theorem encodeAndRtuLatentCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndRtuLatentCosted cfg state obs).Within κ
      (encodeAndRtuLatentWork cfg maxTokens maxScalars κ) := by
  unfold encodeAndRtuLatentCosted encodeAndRtuLatentWork unitScalarVecToBinary32Costed
    rtuOutToLatentCosted
  refine CostedWith.bind_within_all (encodeObsCosted_within cfg obs κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.mapSite_within
      (Acorn.DiagonalRtu.linearStepCosted_within .tanh state.rtuParams state.rtuState _ _))
    fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  exact CostedWith.op_within .bridgeStep _ κ

theorem encodeAndRtuLatent_nextRtuState_eq {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeAndRtuLatentCosted cfg state obs).val.nextRtuState =
      (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
        (unitScalarVecToBinary32 (encodeObs cfg obs))).val.2 := by
  have hU : (unitScalarVecToBinary32Costed (encodeObs cfg obs)).val =
      unitScalarVecToBinary32 (encodeObs cfg obs) := by
    unfold unitScalarVecToBinary32Costed unitScalarVecToBinary32
    simp only [CostedWith.ofFn_val, CostedWith.op_val]
  unfold encodeAndRtuLatentCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val, encodeObs_val_eq]
  rw [hU]

theorem encodeAndRtuLatent_zLatent_get {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (i : Fin cfg.latentDim) :
    (encodeAndRtuLatentCosted cfg state obs).val.zLatent.get i =
      let rtuOut := (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
        (unitScalarVecToBinary32 (encodeObs cfg obs))).val.1
      Bounded32.project Acorn.Poly.unitSigned
        (if h : i.val < cfg.rtuUnits then
          rtuOut.out1.get ⟨i.val, h⟩
        else
          rtuOut.out2.get ⟨i.val - cfg.rtuUnits, by
            have hLt := i.isLt
            unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim at hLt
            omega⟩) := by
  have hU : (unitScalarVecToBinary32Costed (encodeObs cfg obs)).val =
      unitScalarVecToBinary32 (encodeObs cfg obs) := by
    unfold unitScalarVecToBinary32Costed unitScalarVecToBinary32
    simp only [CostedWith.ofFn_val, CostedWith.op_val]
  unfold encodeAndRtuLatentCosted rtuOutToLatentCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val,
    CostedWith.op_val, encodeObs_val_eq]
  rw [hU]
  exact Vector.getElem_ofFn i.isLt

end Acorn.V2.Agent
