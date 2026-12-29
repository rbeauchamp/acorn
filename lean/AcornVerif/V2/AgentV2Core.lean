module

public import AcornVerif.Or3Work
public import AcornVerif.V2.CompactTrunk
public import AcornVerif.V2.SmdpOptionPlanner
public import AcornVerif.V2.AgentV2Sensitivity

@[expose] public section

namespace AcornVerif.V2.AgentV2Core

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.V2.Agent Acorn.V2.LatentActionModel
  Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner AcornVerif.Intent AcornVerif.CurrentFloat
  AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentRounding
  AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open Float.Model (Format)

theorem v2Init_cslu_eq_snapshotInit (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).cslu = Acorn.Cslu.csluSnapshotInit w seed := by
  rw [v2WireFactory_init_eq, State.initial_cslu]
  have hOf := Acorn.Cslu.CsluSnapshot.ofState_ofWellFormed w
    (Acorn.Cslu.csluWireFactory.init w seed)
    (Acorn.Cslu.csluWireInit_wellFormed w seed)
  exact initCsluSnapshot_eq_of_some w seed (Acorn.Cslu.csluSnapshotInit w seed) hOf

theorem v2Init_or2_eq (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).or2.val = Acorn.Or2.or2Init w seed := by
  rw [v2WireFactory_init_eq, State.initial_or2]; rfl

theorem v2Init_or3_eq (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).or3.val = Acorn.Or3.or3Init w := by
  rw [v2WireFactory_init_eq, State.initial_or3]; rfl

theorem v2WireInit_or2_stepIdx (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).or2.val.base.stepIdx = 0 := by
  rw [v2Init_or2_eq]
  unfold Acorn.Or2.or2Init Acorn.Or2.or2InitCosted Acorn.Or2.or2InitBaseCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]

theorem v2WireInit_or3_stepIdx (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).or3.val.fifo.stepIdx = 0 := by
  rw [v2Init_or3_eq]
  unfold Acorn.Or3.or3Init Acorn.Or3.or3InitCosted Acorn.Or3.or3InitFifoCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]

theorem v2Step_csluOr2Or3_eq (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let percept : PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
    let rawIn : Acorn.Or3.CsluOr2Or3State cfg.wire :=
      { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
    let raw := Acorn.Or3.csluOr2Or3Step cfg.wire rawIn percept
    let hWf := (Acorn.Or3.csluOr2Or3Step_preserves_wf cfg.wire rawIn percept
      ⟨state.cslu.toState_wellFormed cfg.wire, state.or2.property, state.or3.property⟩).1.csluWf
    (step cfg state obs reward mask signals).1 = raw.1 ∧
    (step cfg state obs reward mask signals).2.1.cslu =
      Acorn.Cslu.CsluSnapshot.ofWellFormed cfg.wire raw.2.cslu hWf ∧
    (step cfg state obs reward mask signals).2.1.or2.val = raw.2.or2 ∧
    (step cfg state obs reward mask signals).2.1.or3.val = raw.2.or3 := by
  dsimp only
  let percept : PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
  let rawIn : Acorn.Or3.CsluOr2Or3State cfg.wire :=
    { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
  have hStep := step_csluOr2Or3_eq cfg state obs reward mask signals
  have hWf := (Acorn.Or3.csluOr2Or3Step_preserves_wf cfg.wire rawIn percept
    ⟨state.cslu.toState_wellFormed cfg.wire, state.or2.property, state.or3.property⟩).1.csluWf
  have hOf := Acorn.Cslu.CsluSnapshot.ofState_ofWellFormed cfg.wire _ hWf
  refine ⟨hStep.1, ?_, hStep.2.2.1, hStep.2.2.2⟩
  rw [hStep.2.1]
  change (Acorn.Cslu.CsluSnapshot.ofState cfg.wire
    (Acorn.Or3.csluOr2Or3Step cfg.wire rawIn percept).2.cslu).getD state.cslu = _
  rw [hOf]
  rfl

theorem v2WireStep_action_eq_csluOr2Or3 (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireFactory.step w state percept).1 =
      (Acorn.Or3.csluOr2Or3Step w
        { cslu := state.cslu.toState w, or2 := state.or2.val, or3 := state.or3.val }
        percept).1 := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact (step_csluOr2Or3_eq (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals).1

theorem v2WireInit_cslu_equiv (w : WireInterface) (seed : UInt64) :
    Acorn.Cslu.CsluStateEquiv w ((v2WireFactory.init w seed).cslu.toState w)
      (Acorn.Cslu.csluWireFactory.init w seed) := by
  rw [v2Init_cslu_eq_snapshotInit w seed]
  exact Acorn.Cslu.csluSnapshotInit_equiv w seed

theorem v2WireInit_csluOr2Or3_equiv (w : WireInterface) (seed : UInt64) :
    Acorn.Cslu.CsluStateEquiv w ((v2WireFactory.init w seed).cslu.toState w)
      (Acorn.Or3.csluOr2Or3WireFactory.init w seed).cslu ∧
    (v2WireFactory.init w seed).or2.val =
      (Acorn.Or3.csluOr2Or3WireFactory.init w seed).or2 ∧
    (v2WireFactory.init w seed).or3.val =
      (Acorn.Or3.csluOr2Or3WireFactory.init w seed).or3 := by
  have hInit :
      (Acorn.Or3.csluOr2Or3WireFactory.init w seed).cslu =
        Acorn.Cslu.csluWireFactory.init w seed ∧
      (Acorn.Or3.csluOr2Or3WireFactory.init w seed).or2 = Acorn.Or2.or2Init w seed ∧
      (Acorn.Or3.csluOr2Or3WireFactory.init w seed).or3 = Acorn.Or3.or3Init w := by
    rw [Acorn.Or3.csluOr2Or3WireFactory_init_eq]
    unfold Acorn.Or3.csluOr2Or3Init Acorn.Or3.csluOr2Or3InitCosted
      Acorn.Or2.or2Init Acorn.Or3.or3Init
    simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact ⟨trivial, trivial, trivial⟩
  rw [hInit.1, hInit.2.1, hInit.2.2]
  exact ⟨v2WireInit_cslu_equiv w seed, v2Init_or2_eq w seed, v2Init_or3_eq w seed⟩

theorem v2WireStep_csluOr2Or3_equiv (w : WireInterface) (sV2 : WireState w)
    (sRaw : Acorn.Or3.CsluOr2Or3State w) (percept : PolyPercept w.iface)
    (hCslu : Acorn.Cslu.CsluStateEquiv w (sV2.cslu.toState w) sRaw.cslu)
    (hOr2 : sV2.or2.val = sRaw.or2) (hOr3 : sV2.or3.val = sRaw.or3) :
    (v2WireFactory.step w sV2 percept).1 =
      (Acorn.Or3.csluOr2Or3WireFactory.step w sRaw percept).1 ∧
    Acorn.Cslu.CsluStateEquiv w ((v2WireFactory.step w sV2 percept).2.cslu.toState w)
      (Acorn.Or3.csluOr2Or3WireFactory.step w sRaw percept).2.cslu ∧
    (v2WireFactory.step w sV2 percept).2.or2.val =
      (Acorn.Or3.csluOr2Or3WireFactory.step w sRaw percept).2.or2 ∧
    (v2WireFactory.step w sV2 percept).2.or3.val =
      (Acorn.Or3.csluOr2Or3WireFactory.step w sRaw percept).2.or3 := by
  let rawIn : Acorn.Or3.CsluOr2Or3State w :=
    { cslu := sV2.cslu.toState w, or2 := sV2.or2.val, or3 := sV2.or3.val }
  have hStep := v2Step_csluOr2Or3_eq (AgentConfig.forWire w) sV2 percept.obs
    percept.reward percept.available percept.signals
  have hWf := (Acorn.Or3.csluOr2Or3Step_preserves_wf w rawIn percept
    ⟨sV2.cslu.toState_wellFormed w, sV2.or2.property, sV2.or3.property⟩).1.csluWf
  have hSnapEq := Acorn.Cslu.CsluSnapshot.toState_ofWellFormed_equiv w
    (Acorn.Or3.csluOr2Or3Step w rawIn percept).2.cslu hWf
  have hSim := AcornVerif.V2.AgentV2Or3Equiv.csluOr2Or3Step_respects_stateEquiv w
    rawIn sRaw percept hCslu hOr2 hOr3
  rw [v2WireFactory_step_eq, v2WireStep_eq_step, Acorn.Or3.csluOr2Or3WireFactory_step_eq]
  dsimp only
  rw [hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2]
  exact ⟨hSim.1, hSnapEq.trans hSim.2.1, hSim.2.2.1, hSim.2.2.2⟩

def runFactoryTrace {S : WireInterface → Type} (factory : PolyWireFactory S)
    (w : WireInterface) :
    S w → List (PolyPercept w.iface) → List (PolyAction w.iface) × S w
  | s, [] => ([], s)
  | s, p :: ps =>
    let out := factory.step w s p
    let rest := runFactoryTrace factory w out.2 ps
    (out.1 :: rest.1, rest.2)

theorem v2WireFactory_trace_bisim_csluOr2Or3 (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ (sV2 : WireState w) (sRaw : Acorn.Or3.CsluOr2Or3State w),
      Acorn.Cslu.CsluStateEquiv w (sV2.cslu.toState w) sRaw.cslu →
      sV2.or2.val = sRaw.or2 →
      sV2.or3.val = sRaw.or3 →
      (runFactoryTrace v2WireFactory w sV2 ps).1 =
        (runFactoryTrace Acorn.Or3.csluOr2Or3WireFactory w sRaw ps).1 ∧
      Acorn.Cslu.CsluStateEquiv w
        ((runFactoryTrace v2WireFactory w sV2 ps).2.cslu.toState w)
        (runFactoryTrace Acorn.Or3.csluOr2Or3WireFactory w sRaw ps).2.cslu ∧
      (runFactoryTrace v2WireFactory w sV2 ps).2.or2.val =
        (runFactoryTrace Acorn.Or3.csluOr2Or3WireFactory w sRaw ps).2.or2 ∧
      (runFactoryTrace v2WireFactory w sV2 ps).2.or3.val =
        (runFactoryTrace Acorn.Or3.csluOr2Or3WireFactory w sRaw ps).2.or3 := by
  induction ps with
  | nil =>
    intro sV2 sRaw hC h2 h3
    exact ⟨rfl, hC, h2, h3⟩
  | cons p ps ih =>
    intro sV2 sRaw hC h2 h3
    unfold runFactoryTrace
    dsimp only
    have hStep := v2WireStep_csluOr2Or3_equiv w sV2 sRaw p hC h2 h3
    have hRest := ih (v2WireFactory.step w sV2 p).2
      (Acorn.Or3.csluOr2Or3WireFactory.step w sRaw p).2
      hStep.2.1 hStep.2.2.1 hStep.2.2.2
    exact ⟨by rw [hStep.1, hRest.1], hRest.2.1, hRest.2.2.1, hRest.2.2.2⟩

theorem v2WireFactory_trace_eq_csluOr2Or3 (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) :
    (runFactoryTrace v2WireFactory w (v2WireFactory.init w seed) ps).1 =
      (runFactoryTrace Acorn.Or3.csluOr2Or3WireFactory w
        (Acorn.Or3.csluOr2Or3WireFactory.init w seed) ps).1 :=
  let hInit := v2WireInit_csluOr2Or3_equiv w seed
  (v2WireFactory_trace_bisim_csluOr2Or3 w ps (v2WireFactory.init w seed)
    (Acorn.Or3.csluOr2Or3WireFactory.init w seed) hInit.1 hInit.2.1 hInit.2.2).1

private theorem satIncU64_toNat_of_lt16 (x : UInt64) (hLt : x.toNat < 16) :
    (Acorn.Or2.satIncU64 x).toNat = x.toNat + 1 := by
  have hMax : Acorn.Or2.or2U64Max.toNat = 2 ^ 64 - 1 := by decide
  have hNe : (x == Acorn.Or2.or2U64Max) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    rw [heq, hMax] at hLt
    omega
  unfold Acorn.Or2.satIncU64
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
  omega

theorem v2WireStep_cslu_equiv_lt16 (w : WireInterface) (sV2 : WireState w)
    (sCslu : Acorn.Cslu.WireState w) (percept : PolyPercept w.iface)
    (hEq : Acorn.Cslu.CsluStateEquiv w (sV2.cslu.toState w) sCslu)
    (hOr2Lt : sV2.or2.val.base.stepIdx.toNat < Acorn.Or2.minEvalSeen)
    (hOr3Lt : sV2.or3.val.fifo.stepIdx.toNat < Acorn.Or3.or3MinEvalSeen) :
    (v2WireFactory.step w sV2 percept).1 =
      (Acorn.Cslu.csluWireFactory.step w sCslu percept).1 ∧
    Acorn.Cslu.CsluStateEquiv w ((v2WireFactory.step w sV2 percept).2.cslu.toState w)
      (Acorn.Cslu.csluWireFactory.step w sCslu percept).2 ∧
    (v2WireFactory.step w sV2 percept).2.or2.val.base.stepIdx.toNat =
      sV2.or2.val.base.stepIdx.toNat + 1 ∧
    (v2WireFactory.step w sV2 percept).2.or3.val.fifo.stepIdx.toNat =
      sV2.or3.val.fifo.stepIdx.toNat + 1 := by
  let rawIn : Acorn.Or3.CsluOr2Or3State w :=
    { cslu := sV2.cslu.toState w, or2 := sV2.or2.val, or3 := sV2.or3.val }
  have hRawWf : Acorn.Or3.CsluOr2Or3WellFormed w rawIn :=
    ⟨sV2.cslu.toState_wellFormed w, sV2.or2.property, sV2.or3.property⟩
  have hStep := v2Step_csluOr2Or3_eq (AgentConfig.forWire w) sV2 percept.obs
    percept.reward percept.available percept.signals
  have hPres := Acorn.Or3.csluOr2Or3Step_preserves_wf w rawIn percept hRawWf
  have hLt16 := Acorn.Or3.csluOr2Or3Step_eq_csluStep_lt16 w rawIn percept hRawWf hOr2Lt hOr3Lt
  have hSnapEq := Acorn.Cslu.CsluSnapshot.toState_ofWellFormed_equiv w
    (Acorn.Or3.csluOr2Or3Step w rawIn percept).2.cslu hPres.1.csluWf
  have hCsluEq := Acorn.Cslu.csluStep_respects_stateEquiv w (sV2.cslu.toState w) sCslu percept hEq
  rw [v2WireFactory_step_eq, v2WireStep_eq_step, Acorn.Cslu.csluWireFactory_step_eq]
  dsimp only
  rw [hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2]
  refine ⟨hLt16.1.trans hCsluEq.1, hSnapEq.trans (hLt16.2.symm ▸ hCsluEq.2), ?_, ?_⟩
  · change (Acorn.Or3.csluOr2Or3Step w rawIn percept).2.or2.base.stepIdx.toNat = _
    rw [hPres.2.1]
    exact satIncU64_toNat_of_lt16 sV2.or2.val.base.stepIdx hOr2Lt
  · change (Acorn.Or3.csluOr2Or3Step w rawIn percept).2.or3.fifo.stepIdx.toNat = _
    rw [hPres.2.2]
    exact satIncU64_toNat_of_lt16 sV2.or3.val.fifo.stepIdx hOr3Lt

theorem v2WireFactory_trace_bisim_cslu_lt16 (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ (sV2 : WireState w) (sCslu : Acorn.Cslu.WireState w),
      Acorn.Cslu.CsluStateEquiv w (sV2.cslu.toState w) sCslu →
      sV2.or2.val.base.stepIdx.toNat + ps.length ≤ Acorn.Or2.minEvalSeen →
      sV2.or3.val.fifo.stepIdx.toNat + ps.length ≤ Acorn.Or3.or3MinEvalSeen →
      (runFactoryTrace v2WireFactory w sV2 ps).1 =
        (runFactoryTrace Acorn.Cslu.csluWireFactory w sCslu ps).1 ∧
      Acorn.Cslu.CsluStateEquiv w
        ((runFactoryTrace v2WireFactory w sV2 ps).2.cslu.toState w)
        (runFactoryTrace Acorn.Cslu.csluWireFactory w sCslu ps).2 := by
  induction ps with
  | nil =>
    intro sV2 sCslu hEq _ _
    exact ⟨rfl, hEq⟩
  | cons p ps ih =>
    intro sV2 sCslu hEq h2Len h3Len
    have h2Lt : sV2.or2.val.base.stepIdx.toNat < Acorn.Or2.minEvalSeen := by
      simp only [List.length_cons] at h2Len; omega
    have h3Lt : sV2.or3.val.fifo.stepIdx.toNat < Acorn.Or3.or3MinEvalSeen := by
      simp only [List.length_cons] at h3Len; omega
    unfold runFactoryTrace
    dsimp only
    have hStep := v2WireStep_cslu_equiv_lt16 w sV2 sCslu p hEq h2Lt h3Lt
    have hRest := ih (v2WireFactory.step w sV2 p).2
      (Acorn.Cslu.csluWireFactory.step w sCslu p).2 hStep.2.1
      (by rw [hStep.2.2.1]; simp only [List.length_cons] at h2Len; omega)
      (by rw [hStep.2.2.2]; simp only [List.length_cons] at h3Len; omega)
    exact ⟨by rw [hStep.1, hRest.1], hRest.2⟩

theorem v2WireFactory_trace_eq_cslu_lt16 (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) (hLen : ps.length ≤ Acorn.Or3.or3MinEvalSeen) :
    (runFactoryTrace v2WireFactory w (v2WireFactory.init w seed) ps).1 =
      (runFactoryTrace Acorn.Cslu.csluWireFactory w
        (Acorn.Cslu.csluWireFactory.init w seed) ps).1 :=
  (v2WireFactory_trace_bisim_cslu_lt16 w ps (v2WireFactory.init w seed)
    (Acorn.Cslu.csluWireFactory.init w seed) (v2WireInit_cslu_equiv w seed)
    (by rw [v2WireInit_or2_stepIdx]; change 0 + ps.length ≤ Acorn.Or3.or3MinEvalSeen; omega)
    (by rw [v2WireInit_or3_stepIdx]; change 0 + ps.length ≤ Acorn.Or3.or3MinEvalSeen; omega)).1

theorem v2WireFactory_or3_injected_wiring_responsiveness_witness :
    ∃ (st : WireState Acorn.Or3.or3WitnessWire)
      (p : PolyPercept Acorn.Or3.or3WitnessWire.iface),
      (st.cslu.toState Acorn.Or3.or3WitnessWire).stepCount = 0 ∧
      st.or2.val.base.stepIdx.toNat = 0 ∧
      st.or3.val.fifo.stepIdx.toNat = 17 ∧
      Acorn.Or3.or3MinEvalSeen ≤ st.or3.val.fifo.stepIdx.toNat ∧
      (v2WireFactory.step Acorn.Or3.or3WitnessWire st p).1 = ⟨1, by decide⟩ ∧
      (Acorn.Cslu.csluStep Acorn.Or3.or3WitnessWire
        (st.cslu.toState Acorn.Or3.or3WitnessWire) p).1 = ⟨0, by decide⟩ ∧
      (v2WireFactory.step Acorn.Or3.or3WitnessWire st p).1 ≠
        (Acorn.Cslu.csluStep Acorn.Or3.or3WitnessWire
          (st.cslu.toState Acorn.Or3.or3WitnessWire) p).1 :=
  AcornVerif.V2.AgentV2Or3Equiv.v2WireFactory_or3_injected_wiring_responsiveness_witness

theorem v2Step_action_seam_invariant (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (rtuParams' : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState' : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (planner' : SmdpPlannerState cfg.plannerConfig)
    (prevStep' : Option (PrevStep cfg)) :
    let state' : State cfg :=
      { cslu := state.cslu
        or2 := state.or2
        or3 := state.or3
        rtuParams := rtuParams'
        rtuState := rtuState'
        planner := planner'
        prevStep := prevStep' }
    (step cfg state' obs reward mask signals).1 =
      (step cfg state obs reward mask signals).1 := by
  dsimp only
  rw [(step_csluOr2Or3_eq cfg _ obs reward mask signals).1,
    (step_csluOr2Or3_eq cfg state obs reward mask signals).1]

theorem v2StepWithHook_legal {HookState : Type} (cfg : AgentConfig) (hook : SmdpHook cfg HookState)
    (state : State cfg) (hookState : HookState)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    mask.allowed[(stepWithHook cfg hook state hookState obs reward mask signals).1]'
      (stepWithHook cfg hook state hookState obs reward mask signals).1.isLt = true := by
  have hAct := (stepWithHook_csluOr2Or3_eq cfg hook state hookState obs reward mask signals).1
  have hCongr :
      ∀ x y : Fin cfg.maxActions.word.toNat, x = y →
        mask.allowed[x]'x.isLt = mask.allowed[y]'y.isLt := by
    rintro x _ rfl; rfl
  rw [hCongr _ _ hAct]
  exact Acorn.Or3.csluOr2Or3Step_legal cfg.wire
    { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
    ⟨obs, mask, reward, signals⟩

theorem v2Step_legal (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    mask.allowed[(step cfg state obs reward mask signals).1]'
      (step cfg state obs reward mask signals).1.isLt = true :=
  step_action_legal cfg state obs reward mask signals

theorem v2WireStep_legal (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    PolyAction.Legal percept.available (v2WireStep w state percept).1 := by
  rw [PolyAction.Legal, v2WireStep_eq_step]
  exact v2Step_legal (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem v2WireFactory_legal (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    PolyAction.Legal percept.available (v2WireFactory.step w state percept).1 :=
  Acorn.V2.Agent.v2WireFactory_step_legal w state percept

theorem v2OptionTrack_exclusive (track : OptionTrack) :
    ¬ (track.isExecuting = true ∧ track.isFollowing = true) := by
  cases track <;> rintro ⟨h1, h2⟩ <;> first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

theorem v2State_optionTrack_exclusive (cfg : AgentConfig) (s : State cfg) :
    ¬ (s.optionTrack.isExecuting = true ∧ s.optionTrack.isFollowing = true) ∧
      s.optionTrack.Valid cfg.optionCount :=
  ⟨v2OptionTrack_exclusive s.optionTrack, State.optionTrack_valid s⟩

theorem v2Step_optionTrack_exclusive (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let next := (step cfg state obs reward mask signals).2.1
    ¬ (next.optionTrack.isExecuting = true ∧ next.optionTrack.isFollowing = true) ∧
      next.optionTrack.Valid cfg.optionCount :=
  v2State_optionTrack_exclusive cfg (step cfg state obs reward mask signals).2.1

theorem v2StepWithHook_optionTrack_exclusive {HookState : Type} (cfg : AgentConfig)
    (hook : SmdpHook cfg HookState) (state : State cfg) (hookState : HookState)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let next := (stepWithHook cfg hook state hookState obs reward mask signals).2.1
    ¬ (next.optionTrack.isExecuting = true ∧ next.optionTrack.isFollowing = true) ∧
      next.optionTrack.Valid cfg.optionCount :=
  v2State_optionTrack_exclusive cfg
    (stepWithHook cfg hook state hookState obs reward mask signals).2.1

def csluOr2Or3StepSnapshotWork (w : WireInterface) (κ : CostsOf AgentSite) : Nat :=
  csluSnapshotToStateWork w.iface.maxActions.word.toNat κ +
    (Acorn.Or3.csluOr2Or3StepWork (κ ∘ mapCsluOr2Or3Site) w +
    (csluStateToSnapshotWork w.iface.maxActions.word.toNat κ + κ .bridgeStep))

private theorem csluOr2Or3StepSnapshotCosted_within (w : WireInterface)
    (csluCfg : Acorn.Cslu.Config) (hCfg : csluCfg = Acorn.Cslu.Config.forWire w)
    (snap : Acorn.Cslu.CsluSnapshot w)
    (or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s })
    (or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s })
    (percept : PolyPercept w.iface) (κ : CostsOf AgentSite) :
    (csluOr2Or3StepSnapshotCosted w csluCfg snap or2 or3 percept).Within κ
      (csluOr2Or3StepSnapshotWork w κ) := by
  unfold csluOr2Or3StepSnapshotCosted csluOr2Or3StepSnapshotWork
  refine CostedWith.bind_within (csluSnapshotToStateCosted_within w csluCfg snap κ) ?_
  rw [csluSnapshotToStateCosted_val w csluCfg hCfg snap]
  have hRawWf : Acorn.Or3.CsluOr2Or3WellFormed w
      { cslu := snap.toState w, or2 := or2.val, or3 := or3.val } :=
    ⟨snap.toState_wellFormed w, or2.property, or3.property⟩
  have hStepW := Acorn.Or3.CsluOr2Or3_polyWork w
    { cslu := snap.toState w, or2 := or2.val, or3 := or3.val } percept hRawWf
    (κ ∘ mapCsluOr2Or3Site)
  refine CostedWith.bind_within_all (CostedWith.attach_within (CostedWith.mapSite_within hStepW))
    fun res => ?_
  refine CostedWith.bind_within_all (csluStateToSnapshotCosted_within w res.val.2.cslu κ)
    fun _ => ?_
  exact CostedWith.op_within .bridgeStep _ κ

def v2StepWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  (csluOr2Or3StepSnapshotWork cfg.wire κ +
    (encodeAndRtuLatentWork cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars κ +
      (defaultStepSignalsWork cfg κ + (stepPlannerMaxWork cfg κ + κ .stepClose)))) +
    κ .stepClose

theorem v2StepCosted_within (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (κ : CostsOf AgentSite) :
    (Acorn.V2.Agent.stepCosted cfg state obs reward mask signals).Within κ (v2StepWork cfg κ) :=
  stepCosted_within_of_csluOr2Or3 cfg state obs reward mask signals κ
    (csluOr2Or3StepSnapshotWork cfg.wire κ)
    (csluOr2Or3StepSnapshotCosted_within cfg.wire cfg.csluCfg cfg.csluCfgEq state.cslu
      state.or2 state.or3 ⟨obs, mask, reward, signals⟩ κ)

theorem v2TransitionInput_aligned {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (zLatent : LatentVec cfg.latentDim) (sigOut : SmdpStepSignals cfg HookState)
    (extCumulants : Vector LatentScalar cfg.gvfCount) :
    let inp := mkSmdpTransitionInput cfg prev reward zLatent sigOut extCumulants
    inp.prevLatent = prev.latent ∧
    inp.action = prev.action ∧
    inp.nextLatent = zLatent ∧
    inp.behaviorProb = oneUnit ∧
    inp.targetProb = oneUnit ∧
    inp.optionTargetProbs = prev.optionTargetProbs ∧
    inp.optionTermProbs = sigOut.optionTermProbs ∧
    inp.optionNextPolicies = sigOut.optionNextPolicies ∧
    inp.gvfTargetProbs = Vector.replicate cfg.gvfCount oneUnit ∧
    inp.trackEvent = sigOut.trackEvent :=
  mkSmdpTransitionInput_aligned cfg prev reward zLatent sigOut extCumulants

private theorem obsDim_le_rtuParamCount (cfg : AgentConfig) :
    cfg.obsDim ≤ cfg.rtuParamCount := by
  have hr : 1 ≤ cfg.rtuUnits := cfg.rtuUnitsPos
  have hMul : cfg.obsDim ≤ cfg.rtuUnits * cfg.obsDim := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right cfg.obsDim hr
  unfold AgentConfig.rtuParamCount
  rw [Nat.mul_assoc]
  omega

private theorem rtuUnits_le_rtuParamCount (cfg : AgentConfig) :
    cfg.rtuUnits ≤ cfg.rtuParamCount := by
  unfold AgentConfig.rtuParamCount
  omega

private theorem actions_le_modelParamCount (cfg : AgentConfig) :
    cfg.maxActions.word.toNat ≤ cfg.modelParamCount := by
  have hd : 1 ≤ cfg.latentDim := cfg.latentDimPos
  have h1 : 1 ≤ 5 * cfg.latentDim + 1 := by omega
  have hMul : cfg.maxActions.word.toNat ≤
      cfg.maxActions.word.toNat * (5 * cfg.latentDim + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.maxActions.word.toNat h1
  unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
    AgentConfig.modelConfig
  dsimp only
  omega

private theorem csluOr2Or3StepSnapshotWork_unit_le (w : WireInterface) :
    csluOr2Or3StepSnapshotWork w (fun _ => 1) ≤
      1061000 * w.iface.maxTokens + 1000 * w.iface.maxScalars +
        115400 * w.iface.maxActions.word.toNat + 30076000 := by
  have hCslu := Acorn.Cslu.csluStepWork_forWire_le w
  have hOr2 := Acorn.Or2.Or2_polyWork_unit_linear w
  have hOr3 := Acorn.Or3.Or3_polyWork_unit_linear w
  have hsLe : Acorn.Or2.scalCountFor w ≤ w.iface.maxScalars := Nat.min_le_right _ _
  have hCore : Acorn.Or3.csluOr2Or3StepWork (fun _ => 1) w ≤
      Acorn.Or3.csluOr2Or3WireStepUnitWorkBound w := by
    unfold Acorn.Or3.csluOr2Or3StepWork Acorn.Or3.csluOr2Or3WireStepUnitWorkBound
    unfold Acorn.Cslu.csluStepWork Acorn.Cslu.csluWireStepUnitWorkBound at hCslu
    dsimp only at hOr2 hOr3 ⊢
    omega
  unfold Acorn.Or3.csluOr2Or3WireStepUnitWorkBound at hCore
  unfold csluOr2Or3StepSnapshotWork csluSnapshotToStateWork csluStateToSnapshotWork
    csluMapWork csluAdmitWork Acorn.V2.Agent.foldNatWork
  dsimp only [Function.comp_def]
  omega

private theorem encodeAndRtuLatentWork_unit_le (cfg : AgentConfig) (maxTokens maxScalars : Nat) :
    encodeAndRtuLatentWork cfg maxTokens maxScalars (fun _ => 1) ≤
      52 * cfg.rtuParamCount + 4 * maxTokens + 4 * maxScalars + 40 := by
  have hRtu := Acorn.DiagonalRtu.linearStepWork_unit_bound cfg.rtuUnits cfg.obsDim
  have hObs := obsDim_le_rtuParamCount cfg
  have hU := rtuUnits_le_rtuParamCount cfg
  have hMul : cfg.rtuUnits * cfg.obsDim ≤ cfg.rtuParamCount := by
    unfold AgentConfig.rtuParamCount
    rw [Nat.mul_assoc]
    omega
  unfold encodeAndRtuLatentWork encodeObsWork AgentConfig.latentDim AgentConfig.rtuFeatureDim
    Library.work Library.control Library.passes
  dsimp only [Function.comp_def]
  simp only [Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem updateRtuWork_unit_le (cfg : AgentConfig) :
    updateRtuWork cfg (fun _ => 1) ≤
      40 * cfg.rtuParamCount + 12 * cfg.modelParamCount + 64 := by
  have hBack := Acorn.DiagonalRtu.backwardWork_unit_bound cfg.rtuUnits cfg.obsDim
  have hU := rtuUnits_le_rtuParamCount cfg
  have hRtuProd : cfg.rtuUnits * cfg.obsDim ≤ cfg.rtuParamCount := by
    unfold AgentConfig.rtuParamCount
    rw [Nat.mul_assoc]
    omega
  have hObsLe : cfg.obsDim ≤ cfg.rtuUnits * cfg.obsDim := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right cfg.obsDim cfg.rtuUnitsPos
  have hLatModel : cfg.latentDim ≤ cfg.modelParamCount := by
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  unfold updateRtuWork rtuSeamGradWork applyRtuParamUpdateWork
    Acorn.V2.AmortizedPlanner.linearEvalWork Acorn.V2.LatentActionModel.affineWideWork
    Acorn.V2.LatentActionModel.dotProductWideWork Library.work Library.control Library.passes
  dsimp only [Function.comp_def]
  simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem defaultStepSignalsWork_unit_le (cfg : AgentConfig) :
    defaultStepSignalsWork cfg (fun _ => 1) ≤ 18 * cfg.modelParamCount + 40 := by
  have hChoose := AcornVerif.V2.SmdpOptionPlanner.smdpChooseOption_work_linear_in_params
    cfg.plannerConfig
  have hd : 1 ≤ cfg.latentDim := cfg.latentDimPos
  have hActLe := actions_le_modelParamCount cfg
  have hOptLe : cfg.optionCount ≤ cfg.modelParamCount := by
    have hD1 : 1 ≤ cfg.latentDim + 1 := by omega
    have hMul : cfg.optionCount ≤ cfg.optionCount * (cfg.latentDim + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.optionCount hD1
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hOALe : cfg.optionCount * cfg.maxActions.word.toNat ≤ cfg.modelParamCount := by
    have h4 : 1 ≤ 4 * cfg.latentDim + 2 := by omega
    have hMul : cfg.optionCount * cfg.maxActions.word.toNat ≤
        cfg.optionCount * cfg.maxActions.word.toNat * (4 * cfg.latentDim + 2) := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (cfg.optionCount * cfg.maxActions.word.toNat) h4
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    omega
  simp only [defaultStepSignalsWork, defaultTrackEventWork, firstLegalActionWork,
    Library.work, Library.control, Library.passes, Function.comp_def]
  have hModelEq : smdpParamCount cfg.plannerConfig = cfg.modelParamCount := rfl
  rw [hModelEq] at hChoose
  simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem stepPlannerMaxWork_unit_le (cfg : AgentConfig) :
    stepPlannerMaxWork cfg (fun _ => 1) ≤
      40 * cfg.rtuParamCount + 788 * cfg.modelParamCount + 3600 := by
  have hSmdp := AcornVerif.V2.SmdpOptionPlanner.smdpStep_work_linear_in_params cfg.plannerConfig
  have hUpd := updateRtuWork_unit_le cfg
  have hActLe := actions_le_modelParamCount cfg
  have hGvfLe : cfg.gvfCount ≤ cfg.modelParamCount := by
    have hD1 : 1 ≤ cfg.latentDim + 1 := by omega
    have hMul : cfg.gvfCount ≤ cfg.gvfCount * (cfg.latentDim + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.gvfCount hD1
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    omega
  have hBackLe :
      smdpPlanBackupsWorkBound cfg.planBudget cfg.plannerConfig.model.actionCount
        cfg.plannerConfig.model.latentDim (fun _ => 1) ≤
      smdpLearnAndPlanWorkBound cfg.plannerConfig (fun _ => 1) := by
    unfold smdpLearnAndPlanWorkBound
    change smdpPlanBackupsWorkBound cfg.plannerConfig.planBudget
      cfg.plannerConfig.model.actionCount cfg.plannerConfig.model.latentDim (fun _ => 1) ≤ _
    omega
  have hModelEq : smdpParamCount cfg.plannerConfig = cfg.modelParamCount := rfl
  rw [hModelEq] at hSmdp
  simp only [stepPlannerMaxWork, stepPlannerNoPrevWork, stepPlannerWithPrevWork,
    firstLegalActionWork, Library.work, Library.control, Library.passes, Function.comp_def]
  omega

theorem v2StepWork_unit_linear (cfg : AgentConfig) :
    v2StepWork cfg (fun _ => 1) ≤
      v2StepUnitWorkBound cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars := by
  have hCore := csluOr2Or3StepSnapshotWork_unit_le cfg.wire
  have hEnc := encodeAndRtuLatentWork_unit_le cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars
  have hSig := defaultStepSignalsWork_unit_le cfg
  have hPlan := stepPlannerMaxWork_unit_le cfg
  unfold v2StepWork v2StepUnitWorkBound AgentConfig.paramCount AgentConfig.csluParamCount
    AgentConfig.maxActions
  dsimp only
  omega

theorem v2StepCosted_within_linear (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (stepCosted cfg state obs reward mask signals).Within (fun _ => 1)
      (v2StepUnitWorkBound cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars) :=
  (v2StepCosted_within cfg state obs reward mask signals (fun _ => 1)).mono
    (v2StepWork_unit_linear cfg)

private def v2AllBytes : List UInt8 :=
  (List.range 256).map UInt8.ofNat

private theorem mem_v2AllBytes (b : UInt8) : b ∈ v2AllBytes := by
  unfold v2AllBytes
  refine List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.toNat_lt, ?_⟩
  exact UInt8.ofNat_toNat

private def v2ByteListsOfLength : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    v2AllBytes.flatMap fun b =>
      (v2ByteListsOfLength n).map fun rest => b :: rest

private theorem mem_v2ByteListsOfLength :
    ∀ (xs : List UInt8), xs ∈ v2ByteListsOfLength xs.length
  | [] => List.mem_cons_self
  | b :: rest => by
    simp only [List.length_cons, v2ByteListsOfLength, List.mem_flatMap, List.mem_map]
    exact ⟨b, mem_v2AllBytes b, rest, mem_v2ByteListsOfLength rest, rfl⟩

private def v2ByteListsUpTo : Nat → List (List UInt8)
  | 0 => v2ByteListsOfLength 0
  | n + 1 => v2ByteListsUpTo n ++ v2ByteListsOfLength (n + 1)

private theorem mem_v2ByteListsUpTo :
    ∀ (n : Nat) (xs : List UInt8), xs.length ≤ n → xs ∈ v2ByteListsUpTo n
  | 0, xs, h => by
    cases xs with
    | nil => exact List.mem_cons_self
    | cons _ _ => exact nomatch h
  | n + 1, xs, h => by
    unfold v2ByteListsUpTo
    rw [List.mem_append]
    by_cases hEq : xs.length = n + 1
    · right
      rw [← hEq]
      exact mem_v2ByteListsOfLength xs
    · left
      exact mem_v2ByteListsUpTo n xs (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq))

private def allV2States (cfg : AgentConfig) : List (State cfg) :=
  (v2ByteListsUpTo (stateFormat_boundedExact cfg).bounds.maxBytes).filterMap fun bs =>
    match (stateFormat cfg).decode bs with
    | some (s, []) => some s
    | _ => none

private theorem mem_allV2States (cfg : AgentConfig) (s : State cfg) :
    s ∈ allV2States cfg := by
  unfold allV2States
  refine List.mem_filterMap.mpr ⟨(stateFormat cfg).encode s, ?_, ?_⟩
  · exact mem_v2ByteListsUpTo _ _ ((stateFormat_boundedExact cfg).encodedBounded s)
  · have hDec := (stateFormat_boundedExact cfg).exact.lawful s []
    rw [List.append_nil] at hDec
    rw [hDec]

theorem v2State_finite_enumeration (cfg : AgentConfig) :
    ∃ L : List (State cfg), ∀ s : State cfg, s ∈ L :=
  ⟨allV2States cfg, mem_allV2States cfg⟩

theorem v2ResumeState_roundtrip (cfg : AgentConfig) (s : State cfg) :
    resumeState cfg s = s :=
  resumeState_eq cfg s

def toOneStreamUpdate : UpdateKind → OneStream.Update
  | .learnCurrent => .learn (.stream 0)
  | .planBackup => .plan

theorem v2Step_backups_pos (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    0 < (step cfg state obs reward mask signals).2.2.backupsExecuted := by
  rw [step_backupsExecuted]
  exact cfg.planBudgetPos

theorem v2Step_updates_learnsOnArrival (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (d : OneStream.Datum)
    (hMem : OneStream.Update.learn d ∈
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate) :
    d = .stream 0 := by
  rw [step_receipt] at hMem
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate] at hMem
  rcases hMem with hEq | ⟨_, hEq⟩
  · exact OneStream.Update.learn.inj hEq
  · exact nomatch hEq

theorem v2Step_updates_learnsEveryStep (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    OneStream.Update.learn (.stream 0) ∈
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate := by
  rw [step_receipt]
  simp only [List.map_cons, toOneStreamUpdate]
  exact List.mem_cons_self

theorem v2Step_updates_plansEveryStep (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    OneStream.Update.plan ∈
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate :=
  List.mem_map.mpr ⟨.planBackup, step_plansEveryStep cfg state obs reward mask signals, rfl⟩

theorem v2Step_updates_noReset (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    OneStream.Update.reset ∉
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate := by
  intro hMem
  rw [step_receipt] at hMem
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate] at hMem
  rcases hMem with hEq | ⟨_, hEq⟩
  · exact nomatch hEq
  · exact nomatch hEq

theorem v2Step_updates_length (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    ((step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate).length =
      cfg.planBudget + 1 := by
  rw [step_receipt]
  simp only [List.length_map, List.length_cons, List.length_replicate]

noncomputable def v2StepActualWork (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) : Nat :=
  Classical.choose ((stepCosted cfg state obs reward mask signals).single (fun _ => 1))

theorem v2StepActualWork_le_bound (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    v2StepActualWork cfg state obs reward mask signals ≤
      v2StepUnitWorkBound cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars :=
  v2StepCosted_within_linear cfg state obs reward mask signals _
    (Classical.choose_spec
      ((stepCosted cfg state obs reward mask signals).single (fun _ => 1))).1

structure V2WorldAdapter (W : WorldInterface.World) (cfg : AgentConfig) where
  obsOf : W.Obs × Rat → StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars
  rewardOf : W.Obs × Rat → Binary32
  maskOf : W.Obs × Rat → ActionMask cfg.maxActions
  signalsOf : W.Obs × Rat → Vector Binary32 cfg.wire.iface.signalCount
  decodeAct : Fin cfg.maxActions.word.toNat → W.Act

def v2WorldAgent (W : WorldInterface.World) (cfg : AgentConfig) (seed : UInt64)
    (adapter : V2WorldAdapter W cfg) : WorldInterface.Agent W.Obs W.Act where
  Memory := State cfg
  initial := State.initial cfg seed
  act state pair :=
    let res := step cfg state (adapter.obsOf pair) (adapter.rewardOf pair)
      (adapter.maskOf pair) (adapter.signalsOf pair)
    (adapter.decodeAct res.1, res.2.1)

noncomputable def v2OneStreamLearner (W : WorldInterface.World) (cfg : AgentConfig)
    (seed : UInt64) (adapter : V2WorldAdapter W cfg) : OneStream.Learner :=
  OneStream.learner W (v2WorldAgent W cfg seed adapter)
    (fun state pair =>
      (step cfg state (adapter.obsOf pair) (adapter.rewardOf pair)
        (adapter.maskOf pair) (adapter.signalsOf pair)).2.2.updates.map toOneStreamUpdate)
    (fun state pair =>
      v2StepActualWork cfg state (adapter.obsOf pair) (adapter.rewardOf pair)
        (adapter.maskOf pair) (adapter.signalsOf pair))
    (resumeState cfg)

theorem v2Learner_meets_oneStream (W : WorldInterface.World) (cfg : AgentConfig)
    (seed : UInt64) (adapter : V2WorldAdapter W cfg) :
    OneStream.oneStream.Meets (v2OneStreamLearner W cfg seed adapter) := by
  refine OneStream.learner_meets W (v2WorldAgent W cfg seed adapter) _ _ (resumeState cfg)
    ?_ ?_ ?_ (v2State_finite_enumeration cfg) ?_ ?_ ?_ (v2ResumeState_roundtrip cfg)
  · intro m o
    change State cfg at m
    rw [step_receipt]
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate,
      OneStream.learnCount_cons_learn, OneStream.learnCount_replicate_plan]
    decide
  · intro m o d hMem
    exact v2Step_updates_learnsOnArrival cfg m _ _ _ _ d hMem
  · refine ⟨max (v2StepUnitWorkBound cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
      (cfg.planBudget + 1), ?_⟩
    intro m o
    exact ⟨le_trans (v2StepActualWork_le_bound cfg m _ _ _ _) (le_max_left _ _),
      le_trans (le_of_eq (v2Step_updates_length cfg m _ _ _ _)) (le_max_right _ _)⟩
  · exact Or.inl fun m o => ⟨.stream 0, v2Step_updates_learnsEveryStep cfg m _ _ _ _⟩
  · exact Or.inl fun m o => v2Step_updates_plansEveryStep cfg m _ _ _ _
  · intro m o
    exact v2Step_updates_noReset cfg m _ _ _ _

theorem v2Learner_meets_worldInterface (W : WorldInterface.World) (cfg : AgentConfig)
    (seed : UInt64) (adapter : V2WorldAdapter W cfg)
    (hAvail : ∀ s o a, (adapter.maskOf o).allowed[a]'a.isLt = true →
      W.available s (adapter.decodeAct a)) :
    WorldInterface.worldInterface.Meets (v2OneStreamLearner W cfg seed adapter).toSystem :=
  WorldInterface.couple_meets W (v2WorldAgent W cfg seed adapter) fun s m =>
    hAvail s (W.observe s, W.reward s) _
      (v2Step_legal cfg m (adapter.obsOf (W.observe s, W.reward s))
        (adapter.rewardOf (W.observe s, W.reward s))
        (adapter.maskOf (W.observe s, W.reward s))
        (adapter.signalsOf (W.observe s, W.reward s)))

theorem v2Envelope_exact (cfg : AgentConfig) :
    (v2EnvelopeFormat cfg).Exact :=
  (v2EnvelopeFormat_boundedExact cfg).exact

theorem v2Envelope_roundtrip (cfg : AgentConfig) (s : State cfg) :
    decodeState cfg (encodeState cfg s) = .ok s :=
  decodeEnvelopeExact_roundtrip (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
    (Nat.le_refl _) s

theorem v2Envelope_canonical (cfg : AgentConfig) (bytes : List UInt8) (s : State cfg)
    (hDec : decodeState cfg bytes = .ok s) :
    bytes = encodeState cfg s :=
  decodeEnvelopeExact_canonical (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
    (Nat.le_refl _) bytes s hDec

theorem v2Envelope_refuses_badMagic (cfg : AgentConfig) (magic : UInt64)
    (rest : List UInt8) (hBad : magic ≠ envelopeMagicWord) :
    decodeState cfg (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (v2EnvelopeSpec cfg) (stateFormat cfg) magic rest hBad

theorem v2Envelope_refuses_badVersion (cfg : AgentConfig) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ (v2EnvelopeSpec cfg).version) :
    decodeState cfg (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg) version rest hBad

theorem v2Envelope_refuses_badSchemaTag (cfg : AgentConfig) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ v2SchemaTag) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode (v2EnvelopeSpec cfg).version ++
        u64Codec.encode schemaTag ++ rest) = .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    schemaTag rest hBad

theorem v2Envelope_refuses_preOr4Version (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreOr4EnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  v2Envelope_rejects_preOr4Version cfg rest

theorem v2Envelope_refuses_preOr4SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreOr4SchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_preOr4SchemaTag cfg rest

theorem v2Envelope_refuses_preOr1Version (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreOr1EnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  v2Envelope_rejects_preOr1Version cfg rest

theorem v2Envelope_refuses_preOr1SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreOr1SchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_preOr1SchemaTag cfg rest

theorem v2Envelope_refuses_preOr2Or3Version (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreOr2Or3EnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  v2Envelope_rejects_preOr2Or3Version cfg rest

theorem v2Envelope_refuses_preOr2Or3SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreOr2Or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_preOr2Or3SchemaTag cfg rest

theorem v2Envelope_refuses_preStage1BVersion (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreStage1BEnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  v2Envelope_rejects_preStage1BVersion cfg rest

theorem v2Envelope_refuses_preStage1BSchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreStage1BSchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_preStage1BSchemaTag cfg rest

theorem v2Envelope_refuses_or2SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Or2.or2SchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_or2SchemaTag cfg rest

theorem v2Envelope_refuses_or3SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Or3.or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_or3SchemaTag cfg rest

theorem v2Envelope_refuses_csluOr2Or3SchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Or3.csluOr2Or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_csluOr2Or3SchemaTag cfg rest

theorem v2Envelope_refuses_csluSchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Cslu.csluSchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_csluSchemaTag cfg rest

theorem v2Envelope_refuses_r2a2CapSchemaTag (cfg : AgentConfig) (rest : List UInt8) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
      .error .schemaMismatch :=
  v2Envelope_rejects_r2a2CapSchemaTag cfg rest

theorem v2Envelope_refuses_oversizedPayload (cfg : AgentConfig) (payloadLen : UInt32)
    (rest : List UInt8) (hBig : (v2EnvelopeSpec cfg).maxPayloadBytes < payloadLen.toNat) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode (v2EnvelopeSpec cfg).version ++
        u64Codec.encode v2SchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (v2EnvelopeSpec cfg) (stateFormat cfg)
    payloadLen rest hBig

theorem v2Envelope_refuses_truncatedPayload (cfg : AgentConfig) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ (v2EnvelopeSpec cfg).maxPayloadBytes)
    (hShort : short.length < payloadLen.toNat) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode (v2EnvelopeSpec cfg).version ++
        u64Codec.encode v2SchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (v2EnvelopeSpec cfg) (stateFormat cfg)
    payloadLen short hAdmit hShort

theorem v2Envelope_refuses_trailingBytes (cfg : AgentConfig) (s : State cfg)
    (extra : List UInt8) (hNonempty : extra ≠ []) :
    decodeState cfg (encodeState cfg s ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
    (Nat.le_refl _) s extra hNonempty

private theorem decodeState_invalidPayload_of_none (cfg : AgentConfig)
    (payload : List UInt8) (hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes)
    (hNone : (stateFormat cfg).decode payload = none) :
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  let env : Envelope (v2EnvelopeSpec cfg) := ⟨payload, hPayLe⟩
  have hBytes : decodeEnvelopeBytes (v2EnvelopeSpec cfg)
      ((envelopeFormat (v2EnvelopeSpec cfg)).encode env) = .ok (env, []) :=
    (decodeEnvelopeBytes_ok_iff (v2EnvelopeSpec cfg) _ env []).mpr
      (by simpa using (envelopeFormat_exact (v2EnvelopeSpec cfg)).lawful env [])
  have hEncEq : (envelopeFormat (v2EnvelopeSpec cfg)).encode env =
      envelopeHeaderFormat.encode
        ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩ ++ payload := by
    simp only [envelopeFormat, admittedEnvelopeHeaderFormat, Format.filterMap,
      env, v2EnvelopeSpec]
  rw [hEncEq] at hBytes
  unfold decodeState decodeEnvelopeExact decodeEnvelopePayloadExact
  simp only [hBytes, bind, Except.bind, List.isEmpty_nil, ↓reduceIte, env, hNone]

theorem v2Envelope_refuses_allZero_csluActRng (cfg : AgentConfig) (state : State cfg) :
    let actCount := cfg.wire.iface.maxActions.word.toNat
    let seedEnc := u64Codec.format.encode state.cslu.coreMeta.1
    let metaTail := ((Format.fin 3 Acorn.Cslu.csluStepCountCap).pair
      (Acorn.DiagonalRtu.finite32Format.pair
        (Acorn.DiagonalRtu.finite32Format.pair Acorn.R2A2Cap.nonnegFinite32Format))).encode
        state.cslu.coreMeta.2.2
    let bankFmt :=
      (Acorn.R2A2Cap.sparseSnapshotFormat.pair Acorn.Cslu.crossExtraFormat).pair
        ((Acorn.R2A2Cap.readoutSnapshotFormat actCount).pair
          (Acorn.R2A2Cap.readoutQuadFormat Acorn.R2A2Cap.r2a2CapBetaLinRange
            (actCount * Acorn.Cslu.csluMemUnits)))
    let tailFmt :=
      (Acorn.R2A2Cap.unitStatsSnapshotFormat.pair
        (Acorn.Cslu.recSnapshotFormat.pair (Acorn.Cslu.propSnapshotFormat actCount))).pair
        (Acorn.Cslu.csluPrevFormat actCount).option
    let csluTail := (bankFmt.pair tailFmt).encode
      (((state.cslu.sparse, state.cslu.cross), (state.cslu.head, state.cslu.memHead)),
       ((state.cslu.stats, (state.cslu.mem, state.cslu.prop)), state.cslu.prev))
    let or2Or3Enc := ((Acorn.Or2.or2StateFormat cfg.wire).pair
      (Acorn.Or3.or3StateFormat cfg.wire)).encode (state.or2, state.or3)
    let seamEnc := (stateSeamFormat cfg).encode (stateSeamOf state)
    let payload := seedEnc ++ List.replicate 32 0 ++ metaTail ++ csluTail ++ or2Or3Enc ++ seamEnc
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    (∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none) ∧
      decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  let actCount := cfg.wire.iface.maxActions.word.toNat
  let seedEnc := u64Codec.format.encode state.cslu.coreMeta.1
  let metaTail := ((Format.fin 3 Acorn.Cslu.csluStepCountCap).pair
    (Acorn.DiagonalRtu.finite32Format.pair
      (Acorn.DiagonalRtu.finite32Format.pair Acorn.R2A2Cap.nonnegFinite32Format))).encode
      state.cslu.coreMeta.2.2
  let bankFmt :=
    (Acorn.R2A2Cap.sparseSnapshotFormat.pair Acorn.Cslu.crossExtraFormat).pair
      ((Acorn.R2A2Cap.readoutSnapshotFormat actCount).pair
        (Acorn.R2A2Cap.readoutQuadFormat Acorn.R2A2Cap.r2a2CapBetaLinRange
          (actCount * Acorn.Cslu.csluMemUnits)))
  let tailFmt :=
    (Acorn.R2A2Cap.unitStatsSnapshotFormat.pair
      (Acorn.Cslu.recSnapshotFormat.pair (Acorn.Cslu.propSnapshotFormat actCount))).pair
      (Acorn.Cslu.csluPrevFormat actCount).option
  let csluTail := (bankFmt.pair tailFmt).encode
    (((state.cslu.sparse, state.cslu.cross), (state.cslu.head, state.cslu.memHead)),
     ((state.cslu.stats, (state.cslu.mem, state.cslu.prop)), state.cslu.prev))
  let or2Or3Enc := ((Acorn.Or2.or2StateFormat cfg.wire).pair
    (Acorn.Or3.or3StateFormat cfg.wire)).encode (state.or2, state.or3)
  let seamEnc := (stateSeamFormat cfg).encode (stateSeamOf state)
  let payload := seedEnc ++ List.replicate 32 0 ++ metaTail ++ csluTail ++ or2Or3Enc ++ seamEnc
  have hRaw : ∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none := by
    intro suffix
    have hSeedDec := (Format.ofCodecBounded u64Codec_boundedCanonical).exact.lawful
      state.cslu.coreMeta.1
      (List.replicate 32 0 ++ (metaTail ++ (csluTail ++ (or2Or3Enc ++ (seamEnc ++ suffix)))))
    have hZeroDec :=
      (AcornVerif.V2.CompactTrunk.xoshiroFormat_refuses_allZero
        (metaTail ++ (csluTail ++ (or2Or3Enc ++ (seamEnc ++ suffix))))).1
    simp only [stateFormat, Acorn.Or3.csluOr2Or3StateFormat, Acorn.Cslu.csluStateFormat,
      Acorn.Cslu.csluMetaFormat, Format.map, Format.filterMap, Format.pair, payload, seedEnc,
      List.append_assoc, hSeedDec, hZeroDec, bind, Option.bind]
  have hXLen : (Acorn.CompactTrunk.xoshiroFormat.encode state.cslu.coreMeta.2.1).length = 32 := by
    simp only [Acorn.CompactTrunk.xoshiroFormat, Acorn.CompactTrunk.xoshiroRawFormat,
      Format.filterMap, Format.map, Format.pair, Codec.format, List.length_append,
      Codec.u64Codec_length]
  have hPayEq : payload.length = ((stateFormat cfg).encode state).length := by
    let xEnc := Acorn.CompactTrunk.xoshiroFormat.encode state.cslu.coreMeta.2.1
    change (seedEnc ++ List.replicate 32 0 ++ metaTail ++ csluTail ++ or2Or3Enc ++ seamEnc).length =
      ((((seedEnc ++ (xEnc ++ metaTail)) ++ csluTail) ++ or2Or3Enc) ++ seamEnc).length
    simp only [List.length_append, List.length_replicate, xEnc, hXLen]
    omega
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes := by
    rw [hPayEq]
    exact (stateFormat_boundedExact cfg).encodedBounded state
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  have h := hRaw []; rwa [List.append_nil] at h

theorem v2Envelope_refuses_nonfinite_rtu (cfg : AgentConfig) (state : State cfg)
    (words : List Binary32)
    (hLen : words.length = Acorn.DiagonalRtu.linearCheckpointWords cfg.rtuUnits cfg.obsDim)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    let coreEnc := (Acorn.Or3.csluOr2Or3StateFormat cfg.wire).encode
      (state.cslu, (state.or2, state.or3))
    let badRtuEnc := words.flatMap Acorn.DiagonalRtu.binary32Format.encode
    let tailEnc := ((smdpPlannerStateFormat cfg.plannerConfig).pair
      (Format.option (prevStepFormat cfg))).encode (state.planner, state.prevStep)
    let payload := coreEnc ++ badRtuEnc ++ tailEnc
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    (∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none) ∧
      decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  let coreEnc := (Acorn.Or3.csluOr2Or3StateFormat cfg.wire).encode
    (state.cslu, (state.or2, state.or3))
  let badRtuEnc := words.flatMap Acorn.DiagonalRtu.binary32Format.encode
  let tailEnc := ((smdpPlannerStateFormat cfg.plannerConfig).pair
    (Format.option (prevStepFormat cfg))).encode (state.planner, state.prevStep)
  let payload := coreEnc ++ badRtuEnc ++ tailEnc
  have hRtuRefuse :=
    (AcornVerif.V2.DiagonalRtu.linearCheckpoint_refuses_nonfinite cfg.rtuUnits cfg.obsDim
      words hLen hBad).1
  have hRaw : ∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none := by
    intro suffix
    have hCoreDec :=
      (Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).exact.lawful
        (state.cslu, (state.or2, state.or3)) (badRtuEnc ++ (tailEnc ++ suffix))
    have hNone := hRtuRefuse (tailEnc ++ suffix)
    simp only [stateFormat, stateSeamFormat, Format.map, Format.filterMap, Format.pair,
      payload, coreEnc, badRtuEnc, List.append_assoc, hCoreDec, hNone, bind, Option.bind]
  have hWordLen : ∀ ws : List Binary32,
      (ws.flatMap Acorn.DiagonalRtu.binary32Format.encode).length = 4 * ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have hB : (Acorn.DiagonalRtu.binary32Format.encode w).length = 4 := by
        simp only [Acorn.DiagonalRtu.binary32Format, Codec.format, Codec.binary32Codec_length]
      rw [hB, Nat.mul_succ, Nat.add_comm]
  have hBadLe : badRtuEnc.length ≤
      (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact
        cfg.rtuUnits cfg.obsDim).bounds.maxBytes := by
    rw [Acorn.DiagonalRtu.linearCheckpointFormat_maxBytes]
    unfold Acorn.DiagonalRtu.linearCheckpointMaxBytes
    rw [show badRtuEnc.length = 4 * words.length from hWordLen words, hLen]
  have hCoreLe : coreEnc.length ≤
      (Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).bounds.maxBytes :=
    (Acorn.Or3.csluOr2Or3StateFormat_boundedExact cfg.wire).encodedBounded
      (state.cslu, (state.or2, state.or3))
  have hTailLe : tailEnc.length ≤
      (Format.pair_boundedExact
        ((smdpPlannerStateFormat_boundedExact cfg.plannerConfig).named 2)
        ((Format.option_boundedExact (prevStepFormat_boundedExact cfg)).named 3)).bounds.maxBytes :=
    (Format.pair_boundedExact
      ((smdpPlannerStateFormat_boundedExact cfg.plannerConfig).named 2)
      ((Format.option_boundedExact (prevStepFormat_boundedExact cfg)).named 3)).encodedBounded
      (state.planner, state.prevStep)
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes := by
    have hLenEq : payload.length = coreEnc.length + badRtuEnc.length + tailEnc.length := by
      simp only [payload, List.length_append]
    rw [hLenEq]
    simp only [v2EnvelopeSpec, stateFormat_boundedExact, stateSeamFormat_boundedExact,
      Format.BoundedExact.named, Format.map_boundedExact, Format.pair_boundedExact,
      CodecResourceBounds.wrap, CodecResourceBounds.pair] at hTailLe ⊢
    omega
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  have h := hRaw []; rwa [List.append_nil] at h

theorem v2EncodeObs_finite {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : StructuredObs maxTokens maxScalars) (i : Fin cfg.obsDim) :
    ((encodeObs cfg obs).get i).value.Finite ∧
      unitSigned.Contains ((encodeObs cfg obs).get i).value :=
  ⟨encodeObs_coord_finite cfg obs i, encodeObs_coord_unitSigned cfg obs i⟩

abbrev emptyObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars :=
  AcornVerif.V2.AgentV2Sensitivity.emptyObs maxTokens maxScalars

abbrev singleTokenObs {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens)
    (word : Features.SensorWord) : StructuredObs maxTokens maxScalars :=
  AcornVerif.V2.AgentV2Sensitivity.singleTokenObs (maxScalars := maxScalars) hTok word

abbrev singleScalarObs {maxTokens maxScalars : Nat} (idx : Fin maxScalars) (val : UnitScalar) :
    StructuredObs maxTokens maxScalars :=
  AcornVerif.V2.AgentV2Sensitivity.singleScalarObs (maxTokens := maxTokens) idx val

private theorem narrowTanh64_ne_zero_of_abs_ge_half (x : Binary64) (hFin : x.Finite)
    (hxAbsQ : (1 / 2 : ℚ) ≤ |numerical64 x|) :
    narrowTanh64 x ≠ narrowTanh64 PortableTrig.zero64 := by
  have hxAbsR : (1 / 2 : ℝ) ≤ |(numerical64 x : ℝ)| := by
    have hCast := Rat.cast_le (K := ℝ).mpr hxAbsQ
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs] at hCast
  obtain ⟨hyFin, hyLo, hyHi, hyErr⟩ :=
    AcornVerif.V2.DiagonalRtu.tanhWide64_finite_bounds_and_error x hFin
  let y := PortableTrig.tanhWide64 x
  have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| :=
    AcornVerif.V2.AgentV2SensitivityFloat.realTanh_abs_ge_three_eighths _ hxAbsR
  have hyAbsR : ((3 / 8 - 3 / 100000000 : ℚ) : ℝ) ≤ |(numerical64 y : ℝ)| := by
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
    exact (sub_le_sub_right hTanhLo _).trans
      (sub_le_comm.mp ((abs_sub_abs_le_abs_sub (realTanh (numerical64 x : ℝ))
        (numerical64 y : ℝ)).trans (by rw [abs_sub_comm]; exact hyErr)))
  have hyAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| :=
    Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_abs]; exact hyAbsR)
  have hN := AcornVerif.V2.AgentV2SensitivityFloat.narrow_error_of_abs_le y hyFin
    ((abs_le.mpr ⟨hyLo, hyHi⟩).trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  have hNR := narrow_roundNearestEven y hyFin hN.1
  have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_neg, Rat.cast_one,
      ← AcornVerif.V2.AgentV2SensitivityFloat.roundNearestEven_binary32_negOne]
    exact roundNearestEven_mono Format.binary32
      (by have h := Rat.cast_le (K := ℝ).mpr hyLo; rwa [Rat.cast_neg, Rat.cast_one] at h))
  have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_one, ← AcornVerif.V2.RealSwiftTd.roundNearestEven_binary32_one]
    exact roundNearestEven_mono Format.binary32
      (by have h := Rat.cast_le (K := ℝ).mpr hyHi; rwa [Rat.cast_one] at h))
  have hCont := AcornVerif.V2.AgentV2SensitivityFloat.unitSigned_contains_of_bounds
    (Conversion.narrow y) hN.1 hNLo hNHi
  have hnAbs : (3 / 8 : ℚ) - 3 / 100000000 - 1 / 1048576 ≤
      |numerical32 (Conversion.narrow y)| :=
    (sub_le_sub_right hyAbsQ _).trans
      (sub_le_comm.mp ((abs_sub_abs_le_abs_sub (numerical64 y)
        (numerical32 (Conversion.narrow y))).trans (by rw [abs_sub_comm]; exact hN.2)))
  intro hEq
  have hValEq : (narrowTanh64 x).value = Binary32.zero := by
    rw [hEq, AcornVerif.V2.AgentV2SensitivityFloat.narrowTanh64_zero_eq]; rfl
  have hProj : (narrowTanh64 x).value = Conversion.narrow y :=
    unitSigned.saturate_identity (Conversion.narrow y) hCont
  rw [hProj] at hValEq
  rw [hValEq, AcornVerif.V2.RealSwiftTd.binary32_zero_numerical, abs_zero] at hnAbs
  exact not_lt_of_ge hnAbs (by norm_num)

private theorem narrowTanh64_tokenContrib_ne_zero (word : Features.SensorWord) :
    narrowTanh64 (PortableTrig.zero64.add (tokenContribution64 word)) ≠
      narrowTanh64 PortableTrig.zero64 := by
  obtain ⟨hcFin, hcLo, hcHi⟩ :=
    AcornVerif.V2.AgentV2SensitivityFloat.tokenContribution64_bounds word
  have hAdd := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_l _ _
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_fin hcFin
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num
    (hcHi.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  exact narrowTanh64_ne_zero_of_abs_ge_half _ hAdd.1 (by rw [hAdd.2]; exact hcLo)

theorem v2EncodeObs_token_nonBlind {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word) ≠
      encodeObs cfg (emptyObs maxTokens maxScalars) := by
  intro hEq
  let b := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  have hCoord := congrArg (fun v : Vector UnitScalar cfg.obsDim =>
    v.get ⟨b.val, by unfold AgentConfig.obsDim; omega⟩) hEq
  rw [encodeObs_get_token cfg (singleTokenObs hTok word) b,
    encodeObs_get_token cfg (emptyObs maxTokens maxScalars) b] at hCoord
  have hEmptyAcc :
      (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
        (emptyObs maxTokens maxScalars).tokens).get b = PortableTrig.zero64 := by
    unfold accumTokensVal emptyObs AcornVerif.V2.AgentV2Sensitivity.emptyObs
    change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64)[b.val]'b.isLt = _
    exact Vector.getElem_replicate b.isLt
  have hSingleAcc :
      (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
        (singleTokenObs (maxScalars := maxScalars) hTok word).tokens).get b =
      PortableTrig.zero64.add (tokenContribution64 word) := by
    unfold accumTokensVal singleTokenObs AcornVerif.V2.AgentV2Sensitivity.singleTokenObs
    simp only [List.foldl_cons, List.foldl_nil]
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get b =
        PortableTrig.zero64 := by
      change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64)[b.val]'b.isLt = _
      exact Vector.getElem_replicate b.isLt
    change ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set b.val
      ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get b |>.add
        (tokenContribution64 word)) b.isLt)[b.val]'b.isLt = _
    rw [Vector.getElem_set_self, hRep]
  rw [hSingleAcc, hEmptyAcc] at hCoord
  exact narrowTanh64_tokenContrib_ne_zero word hCoord

private theorem foldl_scalar_single_of_not_mem {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (target : Fin maxScalars) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars)) (hNotMem : target ∉ items)
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    items.foldl
      (fun a idx =>
        if ((Vector.replicate maxScalars false).set target.val true target.isLt).get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b).add PortableTrig.one64
          (a.1.set b.val valSum b.isLt, a.2.set b.val maskSum b.isLt)
        else a) acc = acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]
    have hNe : target.val ≠ x.val := fun hEq =>
      hNotMem (by rw [Fin.ext hEq]; exact List.mem_cons_self)
    have hF :
        ((Vector.replicate maxScalars false).set target.val true target.isLt).get x = false := by
      change
        ((Vector.replicate maxScalars false).set target.val true target.isLt)[x.val]'x.isLt = false
      rw [Vector.getElem_set_ne _ _ hNe]
      exact Vector.getElem_replicate x.isLt
    rw [hF]
    exact ih (fun hIn => hNotMem (List.mem_cons_of_mem _ hIn)) acc

private theorem foldl_scalar_single_nodup {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (target : Fin maxScalars) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars)) (hNodup : items.Nodup) (hMem : target ∈ items)
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    let b : Fin scalarBuckets := ⟨target.val % scalarBuckets, Nat.mod_lt _ hPos⟩
    items.foldl
      (fun a idx =>
        if ((Vector.replicate maxScalars false).set target.val true target.isLt).get idx = true then
          let b' : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b').add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b').add PortableTrig.one64
          (a.1.set b'.val valSum b'.isLt, a.2.set b'.val maskSum b'.isLt)
        else a) acc =
      (acc.1.set b.val ((acc.1.get b).add (Conversion.widen (scalars.get target).value)) b.isLt,
       acc.2.set b.val ((acc.2.get b).add PortableTrig.one64) b.isLt) := by
  dsimp only
  induction items generalizing acc with
  | nil => exact nomatch hMem
  | cons x rest ih =>
    rw [List.foldl_cons]
    obtain ⟨hNotIn, hRestNodup⟩ := List.nodup_cons.mp hNodup
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · have hT :
          ((Vector.replicate maxScalars false).set target.val true target.isLt).get target =
            true := by
        change ((Vector.replicate maxScalars false).set
          target.val true target.isLt)[target.val]'target.isLt = true
        exact Vector.getElem_set_self target.isLt
      rw [hT]
      simp only [↓reduceIte]
      exact foldl_scalar_single_of_not_mem scalarBuckets hPos target scalars rest hNotIn _
    · have hNe : target.val ≠ x.val := fun hEq => hNotIn (Fin.ext hEq ▸ hInRest)
      have hF :
          ((Vector.replicate maxScalars false).set target.val true target.isLt).get x = false := by
        change ((Vector.replicate maxScalars false).set
          target.val true target.isLt)[x.val]'x.isLt = false
        rw [Vector.getElem_set_ne _ _ hNe]
        exact Vector.getElem_replicate x.isLt
      rw [hF]
      exact ih hRestNodup hInRest acc

private theorem narrowTanh64_zero_add_one_ne_zero :
    narrowTanh64 (PortableTrig.zero64.add PortableTrig.one64) ≠
      narrowTanh64 PortableTrig.zero64 := by
  have hAdd := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_l _ _
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_fin
    AcornVerif.V2.AgentV2SensitivityFloat.b64_one_fin
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num
    (by
      rw [AcornVerif.V2.AgentV2SensitivityFloat.b64_one_num, abs_one]
      exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))
  refine narrowTanh64_ne_zero_of_abs_ge_half _ hAdd.1 ?_
  rw [hAdd.2, AcornVerif.V2.AgentV2SensitivityFloat.b64_one_num, abs_one]
  exact (div_le_one zero_lt_two).mpr one_le_two

private theorem narrowTanh64_zero_add_widen_one_ne_zero :
    narrowTanh64 (PortableTrig.zero64.add (Conversion.widen Binary32.one)) ≠
      narrowTanh64 (PortableTrig.zero64.add (Conversion.widen Binary32.zero)) := by
  have h1 : Conversion.widen Binary32.one = PortableTrig.one64 := by decide
  have h0 : PortableTrig.zero64.add (Conversion.widen Binary32.zero) = PortableTrig.zero64 := by
    decide
  rw [h1, h0]
  exact narrowTanh64_zero_add_one_ne_zero

theorem v2EncodeObs_scalarMask_nonBlind {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (idx : Fin maxScalars) (val : UnitScalar) :
    encodeObs cfg (singleScalarObs (maxTokens := maxTokens) idx val) ≠
      encodeObs cfg (emptyObs maxTokens maxScalars) := by
  intro hEq
  let b : Fin cfg.scalarBuckets := ⟨idx.val % cfg.scalarBuckets, Nat.mod_lt _ cfg.scalarBucketsPos⟩
  have hCoord := congrArg (fun v : Vector UnitScalar cfg.obsDim =>
    v.get ⟨cfg.tokenBuckets + cfg.scalarBuckets + b.val, by unfold AgentConfig.obsDim; omega⟩) hEq
  rw [encodeObs_get_scalarMask cfg (singleScalarObs idx val) b,
    encodeObs_get_scalarMask cfg (emptyObs maxTokens maxScalars) b] at hCoord
  have hEmptyMask :
      (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
        (emptyObs maxTokens maxScalars).scalars
        (emptyObs maxTokens maxScalars).scalarMask).2.get b =
      PortableTrig.zero64 := by
    unfold accumScalarsVal emptyObs AcornVerif.V2.AgentV2Sensitivity.emptyObs
    rw [AcornVerif.V2.AgentV2SensitivityFloat.foldl_scalar_allFalse
      cfg.scalarBuckets cfg.scalarBucketsPos]
    change (Vector.replicate cfg.scalarBuckets PortableTrig.zero64)[b.val]'b.isLt = _
    exact Vector.getElem_replicate b.isLt
  have hSingleMask :
      (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
        (singleScalarObs (maxTokens := maxTokens) idx val).scalars
        (singleScalarObs (maxTokens := maxTokens) idx val).scalarMask).2.get b =
      PortableTrig.zero64.add PortableTrig.one64 := by
    unfold accumScalarsVal singleScalarObs AcornVerif.V2.AgentV2Sensitivity.singleScalarObs
    rw [foldl_scalar_single_nodup cfg.scalarBuckets cfg.scalarBucketsPos idx _ _
      (List.nodup_finRange maxScalars) (List.mem_finRange idx)]
    have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b =
        PortableTrig.zero64 := by
      change (Vector.replicate cfg.scalarBuckets PortableTrig.zero64)[b.val]'b.isLt = _
      exact Vector.getElem_replicate b.isLt
    change ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).set b.val
      ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b |>.add
        PortableTrig.one64) b.isLt)[b.val]'b.isLt = _
    rw [Vector.getElem_set_self, hRep]
  rw [hSingleMask, hEmptyMask] at hCoord
  exact narrowTanh64_zero_add_one_ne_zero hCoord

theorem v2EncodeObs_scalarVal_nonBlind {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (idx : Fin maxScalars) :
    encodeObs cfg (singleScalarObs (maxTokens := maxTokens) idx ⟨Binary32.one, by decide⟩) ≠
      encodeObs cfg (singleScalarObs (maxTokens := maxTokens) idx ⟨Binary32.zero, by decide⟩) := by
  intro hEq
  let b : Fin cfg.scalarBuckets := ⟨idx.val % cfg.scalarBuckets, Nat.mod_lt _ cfg.scalarBucketsPos⟩
  have hCoord := congrArg (fun v : Vector UnitScalar cfg.obsDim =>
    v.get ⟨cfg.tokenBuckets + b.val, by unfold AgentConfig.obsDim; omega⟩) hEq
  rw [encodeObs_get_scalarVal cfg (singleScalarObs idx ⟨Binary32.one, by decide⟩) b,
    encodeObs_get_scalarVal cfg (singleScalarObs idx ⟨Binary32.zero, by decide⟩) b] at hCoord
  have hVal : ∀ v : UnitScalar,
      (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
        (singleScalarObs (maxTokens := maxTokens) idx v).scalars
        (singleScalarObs (maxTokens := maxTokens) idx v).scalarMask).1.get b =
      PortableTrig.zero64.add (Conversion.widen v.value) := by
    intro v
    unfold accumScalarsVal singleScalarObs AcornVerif.V2.AgentV2Sensitivity.singleScalarObs
    rw [foldl_scalar_single_nodup cfg.scalarBuckets cfg.scalarBucketsPos idx _ _
      (List.nodup_finRange maxScalars) (List.mem_finRange idx)]
    have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b =
        PortableTrig.zero64 := by
      change (Vector.replicate cfg.scalarBuckets PortableTrig.zero64)[b.val]'b.isLt = _
      exact Vector.getElem_replicate b.isLt
    have hSetV : ((Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set
        idx.val v idx.isLt).get idx = v := by
      change ((Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set
        idx.val v idx.isLt)[idx.val]'idx.isLt = v
      exact Vector.getElem_set_self idx.isLt
    change ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).set b.val
      ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b |>.add
        (Conversion.widen
          (((Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set
            idx.val v idx.isLt).get idx).value))
      b.isLt)[b.val]'b.isLt = _
    rw [Vector.getElem_set_self, hRep, hSetV]
  rw [hVal ⟨Binary32.one, by decide⟩, hVal ⟨Binary32.zero, by decide⟩] at hCoord
  exact narrowTanh64_zero_add_widen_one_ne_zero hCoord

theorem v2Envelope_maxStateBytes_eq (w : WireInterface) :
    (v2WireFactory.envelope w).maxStateBytes.toNat =
      v2MaxEnvelopeBytes (AgentConfig.forWire w) := by
  have hLt := v2MaxEnvelopeBytes_lt_u64 (AgentConfig.forWire w)
  rw [v2WireFactory_envelope_eq]
  simp only [v2Envelope, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt]

theorem v2Envelope_maxStepWorkUnits_eq (w : WireInterface) :
    (v2WireFactory.envelope w).maxStepWorkUnits.toNat =
      v2StepUnitWorkBound (AgentConfig.forWire w) w.iface.maxTokens w.iface.maxScalars := by
  have hLt := v2StepUnitWorkBound_lt_u64 w
  rw [v2WireFactory_envelope_eq]
  simp only [v2Envelope, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt]

theorem v2WireFactory_envelope_stateBytes_sound (w : WireInterface) (state : WireState w) :
    (encodeState (AgentConfig.forWire w) state).length ≤
      (v2WireFactory.envelope w).maxStateBytes.toNat := by
  rw [v2Envelope_maxStateBytes_eq w]
  exact encodeState_length_le_maxEnvelopeBytes (AgentConfig.forWire w) state

theorem v2WireFactory_envelope_stepWork_sound (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
      percept.available percept.signals).Within (fun _ => 1)
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq w]
  exact v2StepCosted_within_linear (AgentConfig.forWire w) state
    percept.obs percept.reward percept.available percept.signals

theorem v2ForWire_paramCount (w : WireInterface) :
    (AgentConfig.forWire w).paramCount = 2889 + 507 * w.iface.maxActions.word.toNat :=
  AgentConfig.forWire_paramCount w

theorem v2EncodeAndRtuLatent_token_sensitive {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (seed : UInt64) (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let fwdTok := (encodeAndRtuLatentCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndRtuLatentCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 16 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent :=
  AcornVerif.V2.AgentV2Sensitivity.encodeAndRtuLatent_token_sensitive cfg seed hTok word

theorem v2WireStep_token_sensitive (w : WireInterface) (hTok : 0 < w.iface.maxTokens)
    (seed : UInt64) (word : Features.SensorWord) (reward : Binary32)
    (mask : ActionMask w.iface.maxActions) (signals : Vector Binary32 w.iface.signalCount) :
    let s0 := v2WireFactory.init w seed
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    let outEmpty := v2WireFactory.step w s0 pEmpty
    let outTok := v2WireFactory.step w s0 pTok
    outTok.2.prevStep.map (·.latent) ≠ outEmpty.2.prevStep.map (·.latent) ∧
      outTok.2.cslu ≠ outEmpty.2.cslu :=
  AcornVerif.V2.AgentV2Sensitivity.wireStep_token_sensitive w hTok seed word reward mask signals

theorem v2OptionPolicy_zero_on_illegal (cfg : AgentConfig) (mask : ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim)
    (a : Fin cfg.maxActions.word.toNat) (hIll : mask.allowed[a]'a.isLt = false) :
    (v2OptionPolicy cfg mask opt z).get a = zeroUnit := by
  let target := v2OptionTargetAction cfg mask opt
  have hLeg : mask.allowed[target]'target.isLt = true := v2OptionTargetAction_legal cfg mask opt
  have hNe : a.val ≠ target.val := by
    intro hEq
    have hFin : a = target := Fin.ext hEq
    have hAllowEq : mask.allowed[a]'a.isLt = mask.allowed[target]'target.isLt := by
      rw [hFin]
    rw [hIll, hLeg] at hAllowEq
    exact Bool.noConfusion hAllowEq
  unfold v2OptionPolicy v2OptionPolicyWithFallback
  change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
    if x.val = target.val then oneUnit else zeroUnit))[a.val]'a.isLt = zeroUnit
  rw [Vector.getElem_ofFn, ite_eq_right hNe]

theorem v2OptionPolicy_legal_support (cfg : AgentConfig) (mask : ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) :
    let target := v2OptionTargetAction cfg mask opt
    mask.allowed[target]'target.isLt = true ∧ (v2OptionPolicy cfg mask opt z).get target = oneUnit ∧
      ∀ a : Fin cfg.maxActions.word.toNat, a ≠ target →
        (v2OptionPolicy cfg mask opt z).get a = zeroUnit := by
  refine ⟨v2OptionTargetAction_legal cfg mask opt, ?_, fun a hNe => ?_⟩
  · unfold v2OptionPolicy v2OptionPolicyWithFallback
    let tgt := v2OptionTargetAction cfg mask opt
    change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
      if x.val = tgt.val then oneUnit else zeroUnit))[tgt.val]'tgt.isLt = oneUnit
    rw [Vector.getElem_ofFn, ite_eq_left rfl]
  · have hNeV : a.val ≠ (v2OptionTargetAction cfg mask opt).val := fun h => hNe (Fin.ext h)
    unfold v2OptionPolicy v2OptionPolicyWithFallback
    let tgt := v2OptionTargetAction cfg mask opt
    change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
      if x.val = tgt.val then oneUnit else zeroUnit))[a.val]'a.isLt = zeroUnit
    rw [Vector.getElem_ofFn, ite_eq_right hNeV]

private def v2InitialNuLogTarget (k : Nat) : ℚ :=
  match k with
  | 0 => 3 / 2
  | 1 => 1
  | 2 => 1 / 2
  | 3 => 1 / 4
  | 4 => -(1 / 2)
  | 5 => -1
  | 6 => -(3 / 2)
  | _ => -(5 / 2)

private theorem v2InitialNuLog_num_eq (u : Fin 8) :
    numerical32 (v2InitialNuLog u.val).value = v2InitialNuLogTarget u.val := by
  rcases u with ⟨u, hu⟩
  dsimp only
  match u, hu with
  | 0, _ =>
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-23 : Int) = 3 / 2; norm_num
  | 1, _ =>
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  | 2, _ =>
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  | 3, _ =>
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4; norm_num
  | 4, _ =>
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = -(1 / 2); norm_num
  | 5, _ =>
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  | 6, _ =>
    change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-23 : Int) = -(3 / 2); norm_num
  | 7, _ =>
    change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-22 : Int) = -(5 / 2); norm_num

private theorem v2InitialNuLogTarget_ne_zero (u : Fin 8) :
    v2InitialNuLogTarget u.val ≠ 0 := by
  rcases u with ⟨u, hu⟩
  match u, hu with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    unfold v2InitialNuLogTarget; norm_num

private theorem v2InitialNuLogTarget_strictAnti (u1 u2 : Fin 8) (hLt : u1.val < u2.val) :
    v2InitialNuLogTarget u2.val < v2InitialNuLogTarget u1.val := by
  rcases u1 with ⟨u1, hu1⟩; rcases u2 with ⟨u2, hu2⟩
  dsimp only at hLt
  match u1, hu1, u2, hu2 with
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
  | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
  | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
  | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
  | 5, _, 6, _ | 5, _, 7, _
  | 6, _, 7, _ => unfold v2InitialNuLogTarget; norm_num
  | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _
  | 7, _, 7, _ => omega

theorem v2InitialRtu_multiTimescale (cfg : AgentConfig) (seed : UInt64)
    (h8 : cfg.rtuUnits = 8) :
    (∀ u : Fin cfg.rtuUnits,
      (State.initial cfg seed).rtuParams.nuLog.get u = v2InitialNuLog u.val) ∧
    (∀ u : Fin cfg.rtuUnits,
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u).value ≠ 0) ∧
    (∀ u1 u2 : Fin cfg.rtuUnits, u1.val < u2.val →
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u2).value <
        numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u1).value) ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨0, by omega⟩).value = 3 / 2 ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨7, by omega⟩).value = -(5 / 2) := by
  have hGet := State.initial_rtuParams_nuLog cfg seed
  refine ⟨hGet, fun u => ?_, fun u1 u2 hLt => ?_, ?_, ?_⟩
  · rw [hGet u, v2InitialNuLog_num_eq ⟨u.val, by omega⟩]
    exact v2InitialNuLogTarget_ne_zero ⟨u.val, by omega⟩
  · rw [hGet u1, hGet u2, v2InitialNuLog_num_eq ⟨u1.val, by omega⟩,
      v2InitialNuLog_num_eq ⟨u2.val, by omega⟩]
    exact v2InitialNuLogTarget_strictAnti ⟨u1.val, by omega⟩ ⟨u2.val, by omega⟩ hLt
  · rw [hGet ⟨0, by omega⟩]; exact v2InitialNuLog_num_eq ⟨0, by decide⟩
  · rw [hGet ⟨7, by omega⟩]; exact v2InitialNuLog_num_eq ⟨7, by decide⟩

def AgentV2CoreCertified : Prop :=
  (∀ (w : WireInterface) (state : WireState w) (percept : PolyPercept w.iface),
    PolyAction.Legal percept.available (v2WireFactory.step w state percept).1) ∧
  (∀ (w : WireInterface) (seed : UInt64) (ps : List (PolyPercept w.iface)),
    (runFactoryTrace v2WireFactory w (v2WireFactory.init w seed) ps).1 =
      (runFactoryTrace Acorn.Or3.csluOr2Or3WireFactory w
        (Acorn.Or3.csluOr2Or3WireFactory.init w seed) ps).1) ∧
  (∀ (w : WireInterface) (seed : UInt64) (ps : List (PolyPercept w.iface)),
    ps.length ≤ Acorn.Or3.or3MinEvalSeen →
    (runFactoryTrace v2WireFactory w (v2WireFactory.init w seed) ps).1 =
      (runFactoryTrace Acorn.Cslu.csluWireFactory w
        (Acorn.Cslu.csluWireFactory.init w seed) ps).1) ∧
  (∃ (st : WireState Acorn.Or3.or3WitnessWire)
      (p : PolyPercept Acorn.Or3.or3WitnessWire.iface),
    (st.cslu.toState Acorn.Or3.or3WitnessWire).stepCount = 0 ∧
    st.or2.val.base.stepIdx.toNat = 0 ∧
    st.or3.val.fifo.stepIdx.toNat = 17 ∧
    Acorn.Or3.or3MinEvalSeen ≤ st.or3.val.fifo.stepIdx.toNat ∧
    (v2WireFactory.step Acorn.Or3.or3WitnessWire st p).1 = ⟨1, by decide⟩ ∧
    (Acorn.Cslu.csluStep Acorn.Or3.or3WitnessWire
      (st.cslu.toState Acorn.Or3.or3WitnessWire) p).1 = ⟨0, by decide⟩ ∧
    (v2WireFactory.step Acorn.Or3.or3WitnessWire st p).1 ≠
      (Acorn.Cslu.csluStep Acorn.Or3.or3WitnessWire
        (st.cslu.toState Acorn.Or3.or3WitnessWire) p).1) ∧
  (∀ (w : WireInterface) (state : WireState w) (percept : PolyPercept w.iface),
    (encodeState (AgentConfig.forWire w) state).length ≤
      (v2WireFactory.envelope w).maxStateBytes.toNat ∧
    (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
      percept.available percept.signals).Within (fun _ => 1)
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat) ∧
  (∀ (W : WorldInterface.World) (cfg : AgentConfig) (seed : UInt64)
      (adapter : V2WorldAdapter W cfg),
    OneStream.oneStream.Meets (v2OneStreamLearner W cfg seed adapter)) ∧
  (∀ (cfg : AgentConfig) (s : State cfg),
    resumeState cfg s = s ∧
      decodeState cfg (encodeState cfg s) = .ok s ∧
      ¬ (s.optionTrack.isExecuting = true ∧ s.optionTrack.isFollowing = true) ∧
      s.optionTrack.Valid cfg.optionCount) ∧
  (∀ (cfg : AgentConfig), (v2EnvelopeFormat cfg).Exact) ∧
  (∀ (cfg : AgentConfig) (rest : List UInt8),
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreOr4EnvelopeVersion ++ rest) =
        .error .unsupportedVersion ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreOr4SchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreOr1EnvelopeVersion ++ rest) =
        .error .unsupportedVersion ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreOr1SchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreOr2Or3EnvelopeVersion ++ rest) =
        .error .unsupportedVersion ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreOr2Or3SchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2PreStage1BEnvelopeVersion ++ rest) =
        .error .unsupportedVersion ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode v2PreStage1BSchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Or2.or2SchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Or3.or3SchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Or3.csluOr2Or3SchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.Cslu.csluSchemaTag ++ rest) =
        .error .schemaMismatch ∧
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode v2EnvelopeVersion ++
        u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
        .error .schemaMismatch) ∧
  (∀ (cfg : AgentConfig) (state : State cfg)
      (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
      (reward : Binary32) (mask : ActionMask cfg.maxActions)
      (signals : Vector Binary32 cfg.wire.iface.signalCount),
    (stepCosted cfg state obs reward mask signals).Within (fun _ => 1)
      (v2StepUnitWorkBound cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars) ∧
      0 < (step cfg state obs reward mask signals).2.2.backupsExecuted) ∧
  (∀ (cfg : AgentConfig) (maxTokens maxScalars : Nat) (hTok : 0 < maxTokens)
      (word : Features.SensorWord),
    encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word) ≠
      encodeObs cfg (emptyObs maxTokens maxScalars)) ∧
  (∀ (w : WireInterface),
    (AgentConfig.forWire w).paramCount = 2889 + 507 * w.iface.maxActions.word.toNat) ∧
  (∀ (cfg : AgentConfig) (seed : UInt64) (maxTokens maxScalars : Nat) (hTok : 0 < maxTokens)
      (word : Features.SensorWord),
    let fwdTok := (encodeAndRtuLatentCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndRtuLatentCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 16 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent) ∧
  (∀ (w : WireInterface) (hTok : 0 < w.iface.maxTokens) (seed : UInt64)
      (word : Features.SensorWord) (reward : Binary32) (mask : ActionMask w.iface.maxActions)
      (signals : Vector Binary32 w.iface.signalCount),
    let s0 := v2WireFactory.init w seed
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    let outEmpty := v2WireFactory.step w s0 pEmpty
    let outTok := v2WireFactory.step w s0 pTok
    outTok.2.prevStep.map (·.latent) ≠ outEmpty.2.prevStep.map (·.latent) ∧
      outTok.2.cslu ≠ outEmpty.2.cslu) ∧
  (∀ (cfg : AgentConfig) (mask : ActionMask cfg.maxActions) (opt : Fin cfg.optionCount)
      (z : LatentVec cfg.latentDim) (a : Fin cfg.maxActions.word.toNat),
    mask.allowed[a]'a.isLt = false → (v2OptionPolicy cfg mask opt z).get a = zeroUnit) ∧
  (∀ (cfg : AgentConfig) (state : State cfg)
      (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
      (reward : Binary32) (mask : ActionMask cfg.maxActions)
      (signals : Vector Binary32 cfg.wire.iface.signalCount)
      (rtuParams' : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
      (rtuState' : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
      (planner' : SmdpPlannerState cfg.plannerConfig)
      (prevStep' : Option (PrevStep cfg)),
    let state' : State cfg :=
      { cslu := state.cslu
        or2 := state.or2
        or3 := state.or3
        rtuParams := rtuParams'
        rtuState := rtuState'
        planner := planner'
        prevStep := prevStep' }
    (step cfg state' obs reward mask signals).1 =
      (step cfg state obs reward mask signals).1) ∧
  (∀ (cfg : AgentConfig) (seed : UInt64) (h8 : cfg.rtuUnits = 8),
    (∀ u : Fin cfg.rtuUnits,
      (State.initial cfg seed).rtuParams.nuLog.get u = v2InitialNuLog u.val) ∧
    (∀ u : Fin cfg.rtuUnits,
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u).value ≠ 0) ∧
    (∀ u1 u2 : Fin cfg.rtuUnits, u1.val < u2.val →
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u2).value <
        numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u1).value) ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨0, by omega⟩).value = 3 / 2 ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨7, by omega⟩).value = -(5 / 2))

theorem agentV2Core_certified : AgentV2CoreCertified :=
  ⟨v2WireFactory_legal,
   v2WireFactory_trace_eq_csluOr2Or3,
   v2WireFactory_trace_eq_cslu_lt16,
   v2WireFactory_or3_injected_wiring_responsiveness_witness,
   fun w state percept =>
     ⟨v2WireFactory_envelope_stateBytes_sound w state,
      v2WireFactory_envelope_stepWork_sound w state percept⟩,
   fun W cfg seed adapter => v2Learner_meets_oneStream W cfg seed adapter,
   fun cfg s => ⟨v2ResumeState_roundtrip cfg s, v2Envelope_roundtrip cfg s,
     v2State_optionTrack_exclusive cfg s⟩,
   v2Envelope_exact,
   fun cfg rest => ⟨v2Envelope_refuses_preOr4Version cfg rest,
     v2Envelope_refuses_preOr4SchemaTag cfg rest,
     v2Envelope_refuses_preOr1Version cfg rest,
     v2Envelope_refuses_preOr1SchemaTag cfg rest,
     v2Envelope_refuses_preOr2Or3Version cfg rest,
     v2Envelope_refuses_preOr2Or3SchemaTag cfg rest,
     v2Envelope_refuses_preStage1BVersion cfg rest,
     v2Envelope_refuses_preStage1BSchemaTag cfg rest,
     v2Envelope_refuses_or2SchemaTag cfg rest,
     v2Envelope_refuses_or3SchemaTag cfg rest,
     v2Envelope_refuses_csluOr2Or3SchemaTag cfg rest,
     v2Envelope_refuses_csluSchemaTag cfg rest,
     v2Envelope_refuses_r2a2CapSchemaTag cfg rest⟩,
   fun cfg state obs reward mask signals =>
     ⟨v2StepCosted_within_linear cfg state obs reward mask signals,
      v2Step_backups_pos cfg state obs reward mask signals⟩,
   fun cfg _ _ hTok word => v2EncodeObs_token_nonBlind cfg hTok word,
   v2ForWire_paramCount,
   fun cfg seed _ _ hTok word => v2EncodeAndRtuLatent_token_sensitive cfg seed hTok word,
   v2WireStep_token_sensitive,
   v2OptionPolicy_zero_on_illegal,
   v2Step_action_seam_invariant,
   v2InitialRtu_multiTimescale⟩

end AcornVerif.V2.AgentV2Core
