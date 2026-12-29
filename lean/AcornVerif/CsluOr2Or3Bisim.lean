module

public import AcornVerif.CsluEquiv
public import AcornVerif.Or3WellFormed

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

private theorem csluOr2Or3Bind_val {α β : Type} (first : CostedWith CsluOr2Or3Site α)
    (next : α → CostedWith CsluOr2Or3Site β) :
    (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_val first next

private theorem csluBind_val {α β : Type} (first : CostedWith Acorn.Cslu.CsluSite α)
    (next : α → CostedWith Acorn.Cslu.CsluSite β) :
    (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_val first next

private theorem or3Bind_val {α β : Type} (first : CostedWith Or3Site α)
    (next : α → CostedWith Or3Site β) :
    (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_val first next

theorem csluStateEquiv_refl_of_wf (w : Acorn.Wire.WireInterface)
    (s : Acorn.Cslu.WireState w) (hWf : Acorn.Cslu.WellFormedState w s) :
    Acorn.Cslu.CsluStateEquiv w s s :=
  ⟨hWf.cfgEq, hWf.cfgEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   ⟨rfl, rfl, rfl, hWf.statsWf.unitAgeSize, hWf.statsWf.unitAgeSize, fun _ => rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hWf.recWf.recAgeSize, hWf.recWf.recAgeSize, fun _ => rfl,
    rfl, rfl, hWf.recWf.slotAgeSize, hWf.recWf.slotAgeSize, fun _ => rfl, rfl⟩,
   rfl, rfl⟩

theorem csluOr2Or3Step_eq_csluStep_lt16 (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state)
    (hOr2Lt : state.or2.base.stepIdx.toNat < Acorn.Or2.minEvalSeen)
    (hOr3Lt : state.or3.fifo.stepIdx.toNat < or3MinEvalSeen) :
    (csluOr2Or3Step w state percept).1 = (Acorn.Cslu.csluStep w state.cslu percept).1 ∧
    (csluOr2Or3Step w state percept).2.cslu = (Acorn.Cslu.csluStep w state.cslu percept).2 := by
  rw [← Acorn.Cslu.csluStepCosted_val, Acorn.Cslu.csluStepCosted_eq,
    Acorn.Cslu.csluStepCostedWith_eq]
  unfold csluOr2Or3Step csluOr2Or3StepCosted csluForwardStageCosted
    csluOr2Or3SelectStageCosted csluOr2Or3LearnStageCosted csluOr2Or3ComputeRewCtx
    Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.stepCoreUpdateCsluCosted
  simp only [csluOr2Or3Bind_val, csluBind_val, CostedWith.mapSite_val, CostedWith.op_val,
    CostedWith.ite_val, CostedWith.pure_val]
  have hOr2 := (Acorn.Or2.or2_idle_lt16 w state.or2 percept.obs
    (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps state.cslu
      (Acorn.R2A2Cap.encodeObsCosted
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
        state.cslu.cfg.baseCfg percept.obs).val
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state.cslu
        (Acorn.R2A2Cap.encodeObsCosted
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
          state.cslu.cfg.baseCfg percept.obs).val
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg state.cslu.mem
          (Acorn.R2A2Cap.encodeObsCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
            state.cslu.cfg.baseCfg percept.obs).val).val.2.2).val.1
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg state.cslu.mem
        (Acorn.R2A2Cap.encodeObsCosted
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
          state.cslu.cfg.baseCfg percept.obs).val).val.2.2).val
    false 0 Binary32.zero Binary32.zero
    hWf.or2Wf hOr2Lt).2.2.2.2.2.2.2.2.1
  rw [hOr2]
  cases hPrev : state.cslu.prev with
  | none =>
    have hOr3 := ((or3PrePlan_preserves_wf w state.or3
      (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) state.or2
        percept.obs).val.1.chan
      (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) state.or2
        percept.obs).val.1.prev.prevToks
      (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) state.or2
        percept.obs).val.2
      false 0 Binary32.zero
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps state.cslu
        (Acorn.R2A2Cap.encodeObsCosted
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
          state.cslu.cfg.baseCfg percept.obs).val
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state.cslu
          (Acorn.R2A2Cap.encodeObsCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
            state.cslu.cfg.baseCfg percept.obs).val
          (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg state.cslu.mem
            (Acorn.R2A2Cap.encodeObsCosted
              (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
              state.cslu.cfg.baseCfg percept.obs).val).val.2.2).val.1
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg state.cslu.mem
          (Acorn.R2A2Cap.encodeObsCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
            state.cslu.cfg.baseCfg percept.obs).val).val.2.2).val
      hWf.or3Wf).2.2.2.2.2.2 hOr3Lt).2.2.2.1
    dsimp only at hOr3 ⊢
    rw [hOr3]
    simp only [csluOr2Or3Bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.pure_val]
    exact ⟨trivial, trivial⟩
  | some pr =>
    have hOr3 := ((or3PrePlan_preserves_wf w state.or3
      (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) state.or2
        percept.obs).val.1.chan
      (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) state.or2
        percept.obs).val.1.prev.prevToks
      (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) state.or2
        percept.obs).val.2
      true pr.base.action.val
      (Acorn.R2A2Cap.applyRewNorm
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
        state.cslu.cfg.baseCfg state.cslu.sigmaR
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)).2
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps state.cslu
        (Acorn.R2A2Cap.encodeObsCosted
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
          state.cslu.cfg.baseCfg percept.obs).val
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state.cslu
          (Acorn.R2A2Cap.encodeObsCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
            state.cslu.cfg.baseCfg percept.obs).val
          (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg state.cslu.mem
            (Acorn.R2A2Cap.encodeObsCosted
              (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
              state.cslu.cfg.baseCfg percept.obs).val).val.2.2).val.1
        (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg state.cslu.mem
          (Acorn.R2A2Cap.encodeObsCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
            state.cslu.cfg.baseCfg percept.obs).val).val.2.2).val
      hWf.or3Wf).2.2.2.2.2.2 hOr3Lt).2.2.2.1
    dsimp only at hOr3 ⊢
    rw [hOr3]
    simp only [csluOr2Or3Bind_val, csluBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact ⟨trivial, trivial⟩

@[expose] def runCsluOr2Or3 (w : Acorn.Wire.WireInterface) :
    CsluOr2Or3State w → List (Acorn.Poly.PolyPercept w.iface) →
    List (Acorn.Poly.PolyAction w.iface) × CsluOr2Or3State w
  | st, [] => ([], st)
  | st, p :: ps =>
    let (a, st1) := csluOr2Or3Step w st p
    let (as, stEnd) := runCsluOr2Or3 w st1 ps
    (a :: as, stEnd)

@[expose] def runCslu (w : Acorn.Wire.WireInterface) :
    Acorn.Cslu.WireState w → List (Acorn.Poly.PolyPercept w.iface) →
    List (Acorn.Poly.PolyAction w.iface) × Acorn.Cslu.WireState w
  | st, [] => ([], st)
  | st, p :: ps =>
    let (a, st1) := Acorn.Cslu.csluStep w st p
    let (as, stEnd) := runCslu w st1 ps
    (a :: as, stEnd)

private theorem satIncU64_toNat_of_lt16 (x : UInt64) (hLt : x.toNat < 16) :
    (satIncU64 x).toNat = x.toNat + 1 := by
  have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
  have hNe : (x == or2U64Max) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    rw [heq, hMax] at hLt
    omega
  unfold satIncU64
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
  omega

private theorem runCslu_preserves_wf (w : Acorn.Wire.WireInterface) :
    ∀ (ps : List (Acorn.Poly.PolyPercept w.iface)) (s : Acorn.Cslu.WireState w),
      Acorn.Cslu.WellFormedState w s →
      Acorn.Cslu.WellFormedState w (runCslu w s ps).2
  | [], _, hWf => hWf
  | p :: ps, s, hWf =>
    runCslu_preserves_wf w ps (Acorn.Cslu.csluStep w s p).2
      (Acorn.Cslu.csluStep_preserves_wellFormed w s p hWf)

private theorem runCslu_respects_stateEquiv (w : Acorn.Wire.WireInterface) :
    ∀ (ps : List (Acorn.Poly.PolyPercept w.iface)) (s1 s2 : Acorn.Cslu.WireState w),
      Acorn.Cslu.CsluStateEquiv w s1 s2 →
      (runCslu w s1 ps).1 = (runCslu w s2 ps).1 ∧
      Acorn.Cslu.CsluStateEquiv w (runCslu w s1 ps).2 (runCslu w s2 ps).2
  | [], _, _, hEq => ⟨rfl, hEq⟩
  | p :: ps, s1, s2, hEq => by
    have h1 := Acorn.Cslu.csluStep_respects_stateEquiv w s1 s2 p hEq
    have hRest := runCslu_respects_stateEquiv w ps
      (Acorn.Cslu.csluStep w s1 p).2 (Acorn.Cslu.csluStep w s2 p).2 h1.2
    unfold runCslu
    dsimp only
    rw [h1.1, hRest.1]
    exact ⟨rfl, hRest.2⟩

theorem csluOr2Or3_prefix_bisim_cslu_lt16_from_eq (w : Acorn.Wire.WireInterface) :
    ∀ (ps : List (Acorn.Poly.PolyPercept w.iface)) (st : CsluOr2Or3State w),
      CsluOr2Or3WellFormed w st →
      st.or2.base.stepIdx.toNat + ps.length ≤ Acorn.Or2.minEvalSeen →
      st.or3.fifo.stepIdx.toNat + ps.length ≤ or3MinEvalSeen →
      (runCsluOr2Or3 w st ps).1 = (runCslu w st.cslu ps).1 ∧
      (runCsluOr2Or3 w st ps).2.cslu = (runCslu w st.cslu ps).2
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | p :: ps, st, hWf, hOr2Len, hOr3Len => by
    have hOr2Lt : st.or2.base.stepIdx.toNat < Acorn.Or2.minEvalSeen := by
      simp only [List.length_cons] at hOr2Len; omega
    have hOr3Lt : st.or3.fifo.stepIdx.toNat < or3MinEvalSeen := by
      simp only [List.length_cons] at hOr3Len; omega
    have hStep := csluOr2Or3Step_eq_csluStep_lt16 w st p hWf hOr2Lt hOr3Lt
    have hNextWf := csluOr2Or3Step_preserves_wf w st p hWf
    have hInc2 : (csluOr2Or3Step w st p).2.or2.base.stepIdx.toNat =
        st.or2.base.stepIdx.toNat + 1 := by
      rw [hNextWf.2.1]
      exact satIncU64_toNat_of_lt16 st.or2.base.stepIdx hOr2Lt
    have hInc3 : (csluOr2Or3Step w st p).2.or3.fifo.stepIdx.toNat =
        st.or3.fifo.stepIdx.toNat + 1 := by
      rw [hNextWf.2.2]
      exact satIncU64_toNat_of_lt16 st.or3.fifo.stepIdx hOr3Lt
    have hRest := csluOr2Or3_prefix_bisim_cslu_lt16_from_eq w ps
      (csluOr2Or3Step w st p).2 hNextWf.1
      (by simp only [List.length_cons] at hOr2Len; omega)
      (by simp only [List.length_cons] at hOr3Len; omega)
    unfold runCsluOr2Or3 runCslu
    dsimp only
    rw [hStep.2] at hRest
    rw [hStep.1, hRest.1]
    exact ⟨rfl, hRest.2⟩

theorem csluOr2Or3_prefix_bisim_cslu_lt16_from_equiv (w : Acorn.Wire.WireInterface)
    (st : CsluOr2Or3State w) (cslu0 : Acorn.Cslu.WireState w)
    (ps : List (Acorn.Poly.PolyPercept w.iface))
    (hWf : CsluOr2Or3WellFormed w st)
    (hEq : Acorn.Cslu.CsluStateEquiv w st.cslu cslu0)
    (hOr2Len : st.or2.base.stepIdx.toNat + ps.length ≤ Acorn.Or2.minEvalSeen)
    (hOr3Len : st.or3.fifo.stepIdx.toNat + ps.length ≤ or3MinEvalSeen) :
    (runCsluOr2Or3 w st ps).1 = (runCslu w cslu0 ps).1 ∧
    Acorn.Cslu.CsluStateEquiv w (runCsluOr2Or3 w st ps).2.cslu (runCslu w cslu0 ps).2 := by
  have h1 := csluOr2Or3_prefix_bisim_cslu_lt16_from_eq w ps st hWf hOr2Len hOr3Len
  have h2 := runCslu_respects_stateEquiv w ps st.cslu cslu0 hEq
  exact ⟨h1.1.trans h2.1, h1.2 ▸ h2.2⟩

private theorem csluOr2Or3Init_fields (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (csluOr2Or3Init w seed).cslu = Acorn.Cslu.csluWireFactory.init w seed ∧
    (csluOr2Or3Init w seed).or2.base.stepIdx = 0 ∧
    (csluOr2Or3Init w seed).or3.fifo.stepIdx = 0 := by
  unfold csluOr2Or3Init csluOr2Or3InitCosted
  simp only [csluOr2Or3Bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  refine ⟨?_, ?_, ?_⟩
  · trivial
  · unfold Acorn.Or2.or2InitCosted Acorn.Or2.or2InitBaseCosted
    simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]
  · unfold or3InitCosted or3InitFifoCosted
    simp only [or3Bind_val, CostedWith.op_val]

theorem csluOr2Or3_prefix_bisim_cslu_lt16 (w : Acorn.Wire.WireInterface) (seed : UInt64)
    (ps : List (Acorn.Poly.PolyPercept w.iface)) (hLen : ps.length ≤ or3MinEvalSeen) :
    (runCsluOr2Or3 w (csluOr2Or3Init w seed) ps).1 =
      (runCslu w (Acorn.Cslu.csluWireFactory.init w seed) ps).1 ∧
    (runCsluOr2Or3 w (csluOr2Or3Init w seed) ps).2.cslu =
      (runCslu w (Acorn.Cslu.csluWireFactory.init w seed) ps).2 ∧
    Acorn.Cslu.CsluStateEquiv w
      (runCsluOr2Or3 w (csluOr2Or3Init w seed) ps).2.cslu
      (runCslu w (Acorn.Cslu.csluWireFactory.init w seed) ps).2 := by
  have hInit := csluOr2Or3Init_fields w seed
  have hWf := csluOr2Or3Init_wellFormed w seed
  have h2Len : (csluOr2Or3Init w seed).or2.base.stepIdx.toNat + ps.length ≤
      Acorn.Or2.minEvalSeen := by
    rw [hInit.2.1]; change 0 + ps.length ≤ or3MinEvalSeen; omega
  have h3Len : (csluOr2Or3Init w seed).or3.fifo.stepIdx.toNat + ps.length ≤
      or3MinEvalSeen := by
    rw [hInit.2.2]; change 0 + ps.length ≤ or3MinEvalSeen; omega
  have hBis := csluOr2Or3_prefix_bisim_cslu_lt16_from_eq w ps (csluOr2Or3Init w seed)
    hWf h2Len h3Len
  rw [hInit.1] at hBis
  have hCsluWf := runCslu_preserves_wf w ps (Acorn.Cslu.csluWireFactory.init w seed)
    (Acorn.Cslu.csluWireInit_wellFormed w seed)
  exact ⟨hBis.1, hBis.2, hBis.2.symm ▸ csluStateEquiv_refl_of_wf w _ hCsluWf⟩

@[expose] def or3WitnessWire : Acorn.Wire.WireInterface where
  iface :=
    { maxActions := ⟨2, by decide⟩
      maxTokens := 1
      maxScalars := 0
      signalCount := 0 }
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

@[expose] def or3WitnessChanInfo : Or2ChanInfo :=
  { Or2ChanInfo.empty with chId := 1, gen := 1, valid := true }

@[expose] def or3WitnessChan : Or2ChanBank :=
  { chans := setChan (Array.replicate cMax Or2ChanInfo.empty) 0 or3WitnessChanInfo
    nChans := 1
    chMap := Array.replicate chMapSize chMapEmpty
    chCellTag := Array.replicate chPredCells 0
    chCellGen := Array.replicate chPredCells 0
    chCellLru := Array.replicate chPredCells 0
    chCellMu0 := Array.replicate chPredCells Binary32.zero
    chCellMus := #[]
    admittedChans := #[] }

@[expose] def or3WitnessCur (v : UInt64) : Or2StepCache :=
  { curFeats := #[]
    curToks := #[Or2PrevTok.mk 0 v]
    curScal := #[]
    curPresent := setBool (Array.replicate cMax false) 0 true
    curSlotVal := setU64 (Array.replicate cMax 0) 0 v }

@[expose] def or3WitnessMask : Acorn.Poly.ActionMask or3WitnessWire.iface.maxActions where
  allowed := ⟨#[true, true], by decide⟩
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

@[expose] def or3WitnessCurVal (n : Nat) : UInt64 :=
  if n % 3 == 2 then 200 else 100

@[expose] def or3WitnessAct (n : Nat) : Nat :=
  if n % 3 == 1 then 1 else 0

@[expose] def or3WitnessRew (n : Nat) : Binary32 :=
  if n == 33 then Binary32.one else Binary32.zero

@[expose] def or3WitnessQMf : Array Binary32 :=
  #[Binary32.zero, Binary32.zero]

@[expose] def or3WitnessPreAt (st : Or3State) (n : Nat) : Or3PrePlanOut :=
  let cfg := Or3Config.forWire or3WitnessWire
  let hasPrev := decide (0 < n)
  let prevToks := if hasPrev then #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] else #[]
  let pa := if hasPrev then or3WitnessAct (n - 1) else 0
  (or3PrePlanCosted cfg st or3WitnessChan prevToks (or3WitnessCur (or3WitnessCurVal n))
    hasPrev pa (or3WitnessRew n) or3WitnessQMf).val

@[expose] def or3WitnessStepAt (st : Or3State) (n : Nat) : Or3State :=
  let cfg := Or3Config.forWire or3WitnessWire
  let pre := or3WitnessPreAt st n
  (or3PostStepCosted cfg pre.state pre.qVals or3WitnessMask #[]
    pre.planActive pre.curNode (or3WitnessAct n)).val

@[expose] def or3WitnessRun : Nat → Or3State
  | 0 => or3Init or3WitnessWire
  | n + 1 => or3WitnessStepAt (or3WitnessRun n) n

private theorem or3FoldNatCosted_zero {α : Type} (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted 0 init f).val = init := by
  unfold or3FoldNatCosted or3FoldNatRecCosted; rw [CostedWith.op_val]

private theorem or3FoldNatCosted_of_eq_zero {α : Type} (n : Nat) (hn : n = 0) (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted n init f).val = init := by
  subst hn; exact or3FoldNatCosted_zero init f

private theorem or3FoldNatCosted_one {α : Type} (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted 1 init f).val = (f init 0).val := by
  unfold or3FoldNatCosted or3FoldNatRecCosted
  rw [CostedWith.charge_val, or3Bind_val]
  unfold or3FoldNatRecCosted; rw [CostedWith.op_val]

private theorem or3FoldNatCosted_of_eq_one {α : Type} (n : Nat) (hn : n = 1) (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted n init f).val = (f init 0).val := by
  subst hn; exact or3FoldNatCosted_one init f

private theorem or3FoldNatCosted_two {α : Type} (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted 2 init f).val = (f (f init 0).val 1).val := by
  unfold or3FoldNatCosted or3FoldNatRecCosted
  rw [CostedWith.charge_val, or3Bind_val]
  unfold or3FoldNatRecCosted
  rw [CostedWith.charge_val, or3Bind_val]
  unfold or3FoldNatRecCosted; rw [CostedWith.op_val]

private theorem or3FoldNatCosted_of_eq_two {α : Type} (n : Nat) (hn : n = 2) (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted n init f).val = (f (f init 0).val 1).val := by
  subst hn; exact or3FoldNatCosted_two init f

private theorem or3FoldNatRecCosted_const {α : Type} (f : α → Nat → CostedWith Or3Site α)
    (x : α) :
    ∀ (rem i : Nat), (∀ k, i ≤ k → k < i + rem → (f x k).val = x) →
      (or3FoldNatRecCosted rem i x f).val = x
  | 0, _, _ => by unfold or3FoldNatRecCosted; rw [CostedWith.op_val]
  | rem + 1, i, h => by
    unfold or3FoldNatRecCosted
    rw [CostedWith.charge_val, or3Bind_val, h i (Nat.le_refl _) (by omega)]
    exact or3FoldNatRecCosted_const f x rem (i + 1) (fun k hk1 hk2 => h k (by omega) (by omega))

private theorem natRec_const_shift {β : Type} (g : β → β) :
    ∀ (m : Nat) (y : β),
      @Nat.rec (fun _ => β) (g y) (fun _ acc => g acc) m =
      @Nat.rec (fun _ => β) y (fun _ acc => g acc) (m + 1)
  | 0, _ => rfl
  | m + 1, y => congrArg g (natRec_const_shift g m y)

private theorem or3FoldNatRecCosted_step_sim {α β : Type} (R : α → β → Prop)
    (f : α → Nat → CostedWith Or3Site α) (g : β → β) :
    ∀ (rem i : Nat) (a : α) (b : β),
      R a b → (∀ x y k, R x y → R (f x k).val (g y)) →
      R (or3FoldNatRecCosted rem i a f).val
        (@Nat.rec (fun _ => β) b (fun _ acc => g acc) rem)
  | 0, _, a, b, hR, _ => by unfold or3FoldNatRecCosted; rw [CostedWith.op_val]; exact hR
  | rem + 1, i, a, b, hR, hStep => by
    unfold or3FoldNatRecCosted
    rw [CostedWith.charge_val, or3Bind_val, ← natRec_const_shift g rem b]
    exact or3FoldNatRecCosted_step_sim R f g rem (i + 1) (f a i).val (g b)
      (hStep a b i hR) hStep

private theorem getU32_replicate_zero (n idx : Nat) :
    getU32 (Array.replicate n (0 : UInt32)) idx = 0 := by
  unfold getU32; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getU8_replicate_zero (n idx : Nat) :
    getU8 (Array.replicate n (0 : UInt8)) idx = 0 := by
  unfold getU8; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getU16_replicate_zero (n idx : Nat) :
    getU16 (Array.replicate n (0 : UInt16)) idx = 0 := by
  unfold getU16; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getU64_replicate_zero (n idx : Nat) :
    getU64 (Array.replicate n (0 : UInt64)) idx = 0 := by
  unfold getU64; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getB32_replicate_zero (n idx : Nat) :
    getB32 (Array.replicate n Binary32.zero) idx = Binary32.zero := by
  unfold getB32; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getCtrlChan_replicate_empty (n idx : Nat) :
    getCtrlChan (Array.replicate n Or3CtrlChan.empty) idx = Or3CtrlChan.empty := by
  unfold getCtrlChan; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getInEdge_replicate_empty (n idx : Nat) :
    getInEdge (Array.replicate n Or3InEdge.empty) idx = Or3InEdge.empty := by
  unfold getInEdge; split
  · simp only [Array.getElem_replicate]
  · rfl

private theorem getU8_set_self (arr : Array UInt8) (idx : Nat) (v : UInt8) (h : idx < arr.size) :
    getU8 (setU8 arr idx v) idx = v := by
  unfold getU8 setU8
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getU8_set_ne (arr : Array UInt8) (idx j : Nat) (v : UInt8) (hne : idx ≠ j) :
    getU8 (setU8 arr idx v) j = getU8 arr j := by
  unfold getU8 setU8
  split
  · rename_i h
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne h hj hne]
    · have hj' : ¬ j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem getU16_set_self (arr : Array UInt16) (idx : Nat) (v : UInt16)
    (h : idx < arr.size) : getU16 (setU16 arr idx v) idx = v := by
  unfold getU16 setU16
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getU16_set_ne (arr : Array UInt16) (idx j : Nat) (v : UInt16) (hne : idx ≠ j) :
    getU16 (setU16 arr idx v) j = getU16 arr j := by
  unfold getU16 setU16
  split
  · rename_i h
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne h hj hne]
    · have hj' : ¬ j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem getU32_set_self (arr : Array UInt32) (idx : Nat) (v : UInt32)
    (h : idx < arr.size) : getU32 (setU32 arr idx v) idx = v := by
  unfold getU32 setU32
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getU32_set_ne (arr : Array UInt32) (idx j : Nat) (v : UInt32) (hne : idx ≠ j) :
    getU32 (setU32 arr idx v) j = getU32 arr j := by
  unfold getU32 setU32
  split
  · rename_i h
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne h hj hne]
    · have hj' : ¬ j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem getU64_set_self (arr : Array UInt64) (idx : Nat) (v : UInt64)
    (h : idx < arr.size) : getU64 (setU64 arr idx v) idx = v := by
  unfold getU64 setU64
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getU64_set_ne (arr : Array UInt64) (idx j : Nat) (v : UInt64) (hne : idx ≠ j) :
    getU64 (setU64 arr idx v) j = getU64 arr j := by
  unfold getU64 setU64
  split
  · rename_i h
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne h hj hne]
    · have hj' : ¬ j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem getB32_set_self (arr : Array Binary32) (idx : Nat) (v : Binary32)
    (h : idx < arr.size) : getB32 (setB32 arr idx v) idx = v := by
  unfold getB32 setB32
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getB32_set_ne (arr : Array Binary32) (idx j : Nat) (v : Binary32)
    (hne : idx ≠ j) : getB32 (setB32 arr idx v) j = getB32 arr j := by
  unfold getB32 setB32
  split
  · rename_i h
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne h hj hne]
    · have hj' : ¬ j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem getCtrlChan_set_self (arr : Array Or3CtrlChan) (idx : Nat) (v : Or3CtrlChan)
    (h : idx < arr.size) : getCtrlChan (setCtrlChan arr idx v) idx = v := by
  unfold getCtrlChan setCtrlChan
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getInEdge_set_self (arr : Array Or3InEdge) (idx : Nat) (v : Or3InEdge)
    (h : idx < arr.size) : getInEdge (setInEdge arr idx v) idx = v := by
  unfold getInEdge setInEdge
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem getInEdge_set_ne (arr : Array Or3InEdge) (idx j : Nat) (v : Or3InEdge)
    (hne : idx ≠ j) : getInEdge (setInEdge arr idx v) j = getInEdge arr j := by
  unfold getInEdge setInEdge
  split
  · rename_i h
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte, Array.getElem_set_ne h hj hne]
    · have hj' : ¬ j < (arr.set idx v h).size := by rw [Array.size_set]; exact hj
      simp only [hj', hj, ↓reduceDIte]
  · rfl

private theorem getBool_set_self (arr : Array Bool) (idx : Nat) (v : Bool) (h : idx < arr.size) :
    getBool (setBool arr idx v) idx = v := by
  unfold getBool setBool
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem witness_chan0 :
    getChan or3WitnessChan.chans 0 = or3WitnessChanInfo := by
  unfold or3WitnessChan getChan setChan
  have h : 0 < (Array.replicate cMax Or2ChanInfo.empty).size := by
    rw [Array.size_replicate]; decide
  simp only [h, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private def witnessActiveHash : UInt64 := 13757245211066428519
private def witnessKeyA : UInt64 := 13709907299539395016
private def witnessKeyB : UInt64 := 7022403825443391540
private def witnessTau4 : Binary64 := ⟨4610177804445797704⟩

private theorem witness_hashes_exact :
    ((naCellHash 100 &&& (noActSets - 1).toUInt64).toNat = 60 ∧
     (naCellHash 100 >>> 32).toUInt32 = 2347598421) ∧
    ((naCellHash 200 &&& (noActSets - 1).toUInt64).toNat = 50 ∧
     (naCellHash 200 >>> 32).toUInt32 = 4120038537) ∧
    ((trCellHash 100 0 &&& (ctrlSets - 1).toUInt64).toNat = 40 ∧
     (trCellHash 100 0 >>> 32).toUInt32 = 2106061558) ∧
    ((trCellHash 100 1 &&& (ctrlSets - 1).toUInt64).toNat = 31 ∧
     (trCellHash 100 1 >>> 32).toUInt32 = 3344392799) ∧
    ((trCellHash 200 0 &&& (ctrlSets - 1).toUInt64).toNat = 7 ∧
     (trCellHash 200 0 >>> 32).toUInt32 = 2315029218) ∧
    ctrlChanHashPart 1 = witnessActiveHash ∧
    Acorn.Rng.mix64 ((0x517cc1b727220a95 ^^^ witnessActiveHash) ^^^ stateKeyChanPart 1 100) =
      witnessKeyA ∧
    Acorn.Rng.mix64 ((0x517cc1b727220a95 ^^^ witnessActiveHash) ^^^ stateKeyChanPart 1 200) =
      witnessKeyB ∧
    (witnessKeyA &&& (nSetsFor 2 - 1).toUInt64).toNat % max 1 (nSetsFor 2) * nWays = 1824 ∧
    (witnessKeyB &&& (nSetsFor 2 - 1).toUInt64).toNat % max 1 (nSetsFor 2) * nWays = 208 ∧
    bonferroniThreshold64 4 = witnessTau4 := by
  decide +kernel

private structure Or3DiscSnap where
  stepIdx : UInt64
  staySeen : UInt64
  stayM : Binary64
  stayS1 : Binary64
  persistent : Bool
  eval1 : UInt64
  m1 : Binary64
  s21 : Binary64
  s11 : Binary64
  w21 : Binary64
  z1 : Binary64
  fastCtrl : Bool
  inState : Bool
  activeSetHash : UInt64
  naLiveA : Bool
  naPredA : UInt64
  naLiveB : Bool
  naPredB : UInt64
  trLiveA0 : Bool
  trPredA0 : UInt64
  trLiveA1 : Bool
  trPredA1 : UInt64
  trLiveB0 : Bool
  trPredB0 : UInt64
  deriving DecidableEq

private def discSnapInit : Or3DiscSnap where
  stepIdx := 0
  staySeen := 0
  stayM := PortableTrig.zero64
  stayS1 := PortableTrig.zero64
  persistent := false
  eval1 := 0
  m1 := PortableTrig.zero64
  s21 := PortableTrig.zero64
  s11 := PortableTrig.zero64
  w21 := PortableTrig.zero64
  z1 := PortableTrig.zero64
  fastCtrl := false
  inState := false
  activeSetHash := 0
  naLiveA := false
  naPredA := 0
  naLiveB := false
  naPredB := 0
  trLiveA0 := false
  trPredA0 := 0
  trLiveA1 := false
  trPredA1 := 0
  trLiveB0 := false
  trPredB0 := 0

private def discStepSnap (ds : Or3DiscSnap) (n : Nat) : Or3DiscSnap × Bool :=
  let hasPrev := decide (0 < n)
  let doPrev := hasPrev && ds.stepIdx != 0
  if !doPrev then
    ({ ds with stepIdx := satIncU64 ds.stepIdx }, false)
  else
    let vPrev := or3WitnessCurVal (n - 1)
    let pa := or3WitnessAct (n - 1)
    let vCur := or3WitnessCurVal n
    let lu64 := or2Widen (or2AdmitNonneg32 or2LambdaU)
    let om64 := or2Sub64 PortableTrig.one64 lu64
    let changed := vCur != vPrev
    let stayed := if changed then PortableTrig.zero64 else PortableTrig.one64
    let stayM' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ds.stayM) (or2Mul64 lu64 stayed))
    let stayS1' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ds.stayS1) lu64)
    let staySeen' := satIncU64 ds.staySeen
    let naHit :=
      if vPrev == 100 then ds.naLiveA && ds.naPredA == vCur
      else ds.naLiveB && ds.naPredB == vCur
    let hitNoAct := (!changed) || naHit
    let trHit :=
      if vPrev == 100 then
        if pa == 0 then ds.trLiveA0 else ds.trLiveA1
      else ds.trLiveB0
    let trPred :=
      if vPrev == 100 then
        if pa == 0 then ds.trPredA0 else ds.trPredA1
      else ds.trPredB0
    let g1 :=
      if trHit then
        or2Sub64 (if trPred == vCur then PortableTrig.one64 else PortableTrig.zero64)
          (if hitNoAct then PortableTrig.one64 else PortableTrig.zero64)
      else PortableTrig.zero64
    let eval1' := if trHit then satIncU64 ds.eval1 else ds.eval1
    let zs := updateZStats g1 lu64 om64 ⟨ds.m1, ds.s21, ds.s11, ds.w21, ds.z1⟩ eval1'
    let stayHi64 := or2Widen or3DetThresh
    let stayLo64 := or2Widen or3EvtEps
    let persistent' :=
      if or3MinEvalSeen ≤ staySeen'.toNat && or3S1Min64.less stayS1' then
        let stayHat := or2Div64 stayM' stayS1'
        if !ds.persistent then stayHi64.less stayHat else stayLo64.less stayHat
      else ds.persistent
    let halfTau64 := or2Mul64 (or2Widen or3ItoKappa) witnessTau4
    let pass1 := decide (or3MinEvalSeen ≤ eval1'.toNat) && witnessTau4.less zs.z
    let hold1 := decide (or3MinEvalSeen ≤ eval1'.toNat) && halfTau64.less zs.z
    let fastCtrl' := if !ds.fastCtrl then pass1 else hold1
    let inState' := fastCtrl'
    let newHash := if inState' then witnessActiveHash else 0
    let hashChanged := newHash != ds.activeSetHash
    ({ stepIdx := satIncU64 ds.stepIdx
       staySeen := staySeen'
       stayM := stayM'
       stayS1 := stayS1'
       persistent := persistent'
       eval1 := eval1'
       m1 := zs.m
       s21 := zs.s2
       s11 := zs.s1
       w21 := zs.w2
       z1 := zs.z
       fastCtrl := fastCtrl'
       inState := inState'
       activeSetHash := newHash
       naLiveA := if vPrev == 100 then true else ds.naLiveA
       naPredA := if vPrev == 100 then vCur else ds.naPredA
       naLiveB := if vPrev == 100 then ds.naLiveB else true
       naPredB := if vPrev == 100 then ds.naPredB else vCur
       trLiveA0 := if vPrev == 100 && pa == 0 then true else ds.trLiveA0
       trPredA0 := if vPrev == 100 && pa == 0 then vCur else ds.trPredA0
       trLiveA1 := if vPrev == 100 && pa == 1 then true else ds.trLiveA1
       trPredA1 := if vPrev == 100 && pa == 1 then vCur else ds.trPredA1
       trLiveB0 := if vPrev != 100 then true else ds.trLiveB0
       trPredB0 := if vPrev != 100 then vCur else ds.trPredB0 },
     hashChanged)

private def discSnapRun : Nat → Or3DiscSnap
  | 0 => discSnapInit
  | n + 1 => (discStepSnap (discSnapRun n) n).1

private theorem discSnapRun_succ (n : Nat) :
    discSnapRun (n + 1) = (discStepSnap (discSnapRun n) n).1 := rfl

private def WitnessNoEvict (nodes : Or3GraphNodes) : Prop :=
  nodes.diagNodeEvictions = 0 ∧
  (getU32 nodes.nodeGen 1824 = 0 ∨ getU64 nodes.nodeKey 1824 = witnessKeyA) ∧
  (getU32 nodes.nodeGen 1825 = 0 ∧ getU32 nodes.nodeGen 1826 = 0 ∧ getU32 nodes.nodeGen 1827 = 0) ∧
  (getU32 nodes.nodeGen 208 = 0 ∨ getU64 nodes.nodeKey 208 = witnessKeyB) ∧
  (getU32 nodes.nodeGen 209 = 0 ∧ getU32 nodes.nodeGen 210 = 0 ∧ getU32 nodes.nodeGen 211 = 0)

private structure MatchesOr3Disc (st : Or3State) (ds : Or3DiscSnap) : Prop where
  wf : Or3WellFormed or3WitnessWire st
  stepIdx : st.fifo.stepIdx = ds.stepIdx
  everOverflowed : st.disc.everOverflowed = false
  activeHashOfIn : ds.inState = true → ds.activeSetHash = witnessActiveHash
  noEvict : WitnessNoEvict st.nodes
  gen0 : (getCtrlChan st.disc.ctrl 0).gen = 1
  staySeen : (getCtrlChan st.disc.ctrl 0).staySeen = ds.staySeen
  stayM : (getCtrlChan st.disc.ctrl 0).stayM = ds.stayM
  stayS1 : (getCtrlChan st.disc.ctrl 0).stayS1 = ds.stayS1
  persistent : (getCtrlChan st.disc.ctrl 0).persistent = ds.persistent
  eval1 : (getCtrlChan st.disc.ctrl 0).eval1 = ds.eval1
  m1 : (getCtrlChan st.disc.ctrl 0).m1 = ds.m1
  s21 : (getCtrlChan st.disc.ctrl 0).s21 = ds.s21
  s11 : (getCtrlChan st.disc.ctrl 0).s11 = ds.s11
  w21 : (getCtrlChan st.disc.ctrl 0).w21 = ds.w21
  z1 : (getCtrlChan st.disc.ctrl 0).z1 = ds.z1
  fastCtrl : (getCtrlChan st.disc.ctrl 0).fastCtrl = ds.fastCtrl
  inState : (getCtrlChan st.disc.ctrl 0).inState = ds.inState
  ctrlChans : st.disc.ctrlChans = if ds.inState then #[0] else #[]
  activeHash : st.disc.activeSetHash = ds.activeSetHash
  naA : (if ds.naLiveA then
           getU32 st.disc.naGen 240 = 1 ∧ getU32 st.disc.naTag 240 = 2347598421 ∧
           getU64 st.disc.naPred 240 = ds.naPredA
         else getU32 st.disc.naGen 240 = 0)
  naAOther : getU32 st.disc.naGen 241 = 0 ∧ getU32 st.disc.naGen 242 = 0 ∧
    getU32 st.disc.naGen 243 = 0
  naB : (if ds.naLiveB then
           getU32 st.disc.naGen 200 = 1 ∧ getU32 st.disc.naTag 200 = 4120038537 ∧
           getU64 st.disc.naPred 200 = ds.naPredB
         else getU32 st.disc.naGen 200 = 0)
  naBOther : getU32 st.disc.naGen 201 = 0 ∧ getU32 st.disc.naGen 202 = 0 ∧
    getU32 st.disc.naGen 203 = 0
  trA0 : (if ds.trLiveA0 then
            getU32 st.disc.trGen 80 = 1 ∧ getU32 st.disc.trTag 80 = 2106061558 ∧
            getU64 st.disc.trPred 80 = ds.trPredA0
          else getU32 st.disc.trGen 80 = 0)
  trA0Other : getU32 st.disc.trGen 81 = 0
  trA1 : (if ds.trLiveA1 then
            getU32 st.disc.trGen 62 = 1 ∧ getU32 st.disc.trTag 62 = 3344392799 ∧
            getU64 st.disc.trPred 62 = ds.trPredA1
          else getU32 st.disc.trGen 62 = 0)
  trA1Other : getU32 st.disc.trGen 63 = 0
  trB0 : (if ds.trLiveB0 then
            getU32 st.disc.trGen 14 = 1 ∧ getU32 st.disc.trTag 14 = 2315029218 ∧
            getU64 st.disc.trPred 14 = ds.trPredB0
          else getU32 st.disc.trGen 14 = 0)
  trB0Other : getU32 st.disc.trGen 15 = 0

private structure EdgeSnap where
  nxt : UInt16
  nxtGen : UInt32
  hasNext : UInt8
  detProb : Binary32
  visits : UInt8
  lastStep : UInt64
  r0 : Binary32
  rVar : Binary32
  q0 : Binary32
  deriving DecidableEq

private def edgeSnapEmpty : EdgeSnap where
  nxt := 0
  nxtGen := 0
  hasNext := 0
  detProb := Binary32.zero
  visits := 0
  lastStep := 0
  r0 := Binary32.zero
  rVar := Binary32.zero
  q0 := Binary32.zero

private structure NodeSnap where
  live : Bool
  vExp : Binary32
  rVar : Binary32
  inQ : UInt8
  inHead : UInt8
  in0 : Or3InEdge
  deriving DecidableEq

private def nodeSnapEmpty : NodeSnap where
  live := false
  vExp := Binary32.zero
  rVar := Binary32.zero
  inQ := 0
  inHead := 0
  in0 := Or3InEdge.empty

private structure FifoSnap where
  head : UInt32
  tail : UInt32
  count : UInt32
  q0 : UInt16
  q1 : UInt16
  deriving DecidableEq

private def fifoSnapEmpty : FifoSnap where
  head := 0
  tail := 0
  count := 0
  q0 := 0
  q1 := 0

private structure Or3GraphSnap where
  stepIdx : UInt64
  confirmedCtrlEvents : UInt64
  compositeControllable : Bool
  graphDetHit : Binary32
  graphDetSeen : UInt64
  diagPlanBackups : UInt64
  nodeA : NodeSnap
  nodeB : NodeSnap
  eA0 : EdgeSnap
  eA1 : EdgeSnap
  eB0 : EdgeSnap
  eB1 : EdgeSnap
  fifo : FifoSnap
  hasPrevNode : Bool
  prevNode : UInt16
  prevActPlan : UInt32
  deriving DecidableEq

private def graphSnap20 : Or3GraphSnap where
  stepIdx := 20
  confirmedCtrlEvents := 0
  compositeControllable := false
  graphDetHit := Binary32.one
  graphDetSeen := 0
  diagPlanBackups := 0
  nodeA := { live := true, vExp := Binary32.one, rVar := Binary32.zero,
             inQ := 0, inHead := 0, in0 := Or3InEdge.empty }
  nodeB := nodeSnapEmpty
  eA0 := edgeSnapEmpty
  eA1 := edgeSnapEmpty
  eB0 := edgeSnapEmpty
  eB1 := edgeSnapEmpty
  fifo := fifoSnapEmpty
  hasPrevNode := true
  prevNode := 1824
  prevActPlan := 1

private def getNodeSnap (gs : Or3GraphSnap) (u : UInt16) : NodeSnap :=
  if u == 1824 then gs.nodeA else gs.nodeB

private def setNodeSnap (gs : Or3GraphSnap) (u : UInt16) (ns : NodeSnap) : Or3GraphSnap :=
  if u == 1824 then { gs with nodeA := ns } else { gs with nodeB := ns }

private def getEdgeSnap (gs : Or3GraphSnap) (u : UInt16) (a : Nat) : EdgeSnap :=
  if u == 1824 then (if a == 0 then gs.eA0 else gs.eA1)
  else (if a == 0 then gs.eB0 else gs.eB1)

private def setEdgeSnap (gs : Or3GraphSnap) (u : UInt16) (a : Nat) (es : EdgeSnap) :
    Or3GraphSnap :=
  if u == 1824 then
    if a == 0 then { gs with eA0 := es } else { gs with eA1 := es }
  else
    if a == 0 then { gs with eB0 := es } else { gs with eB1 := es }

private def snapAllocNode (gs : Or3GraphSnap) (u : UInt16) : Or3GraphSnap :=
  let ns := getNodeSnap gs u
  if ns.live then gs
  else
    let gs1 := setNodeSnap gs u
      { live := true, vExp := Binary32.one, rVar := Binary32.zero,
        inQ := 0, inHead := 0, in0 := Or3InEdge.empty }
    setEdgeSnap (setEdgeSnap gs1 u 0 edgeSnapEmpty) u 1 edgeSnapEmpty

private def snapEvalEdgeExp (gs : Or3GraphSnap) (u : UInt16) (a : Nat) : Binary32 :=
  let es := getEdgeSnap gs u a
  let nov := evalEdgeNov es.visits gs.stepIdx es.lastStep
  let cont :=
    if es.hasNext != 0 && !es.detProb.less or3DetThresh then
      let nxt := es.nxt
      let nxtLive := (getNodeSnap gs nxt).live
      let nxtG : UInt32 := if nxtLive then 2 else 0
      if nxt != u && nxtG == es.nxtGen && (2 : UInt32) ≤ nxtG then
        or2AdmitNonneg32 (or2Mul32 or3Gamma (getNodeSnap gs nxt).vExp)
      else Binary32.zero
    else Binary32.zero
  if nov.less cont then cont else nov

private def snapRecomputeVExp (gs : Or3GraphSnap) (u : UInt16) : Binary32 :=
  let e0 := snapEvalEdgeExp gs u 0
  let b1 := if Binary32.zero.less e0 then e0 else Binary32.zero
  let e1 := snapEvalEdgeExp gs u 1
  if b1.less e1 then e1 else b1

private def snapBackupEdge (gs : Or3GraphSnap) (u : UInt16) (a : Nat) :
    Or3GraphSnap × Binary32 :=
  let es := getEdgeSnap gs u a
  let rel := rewardReliability es.rVar
  let r0Eff := or2Mul64 (or2Widen es.r0) rel
  let gam64 := or2Widen or3Gamma
  let cand := es.nxt
  let candLive := (getNodeSnap gs cand).live
  let candG : UInt32 := if candLive then 2 else 0
  let hasValidNext :=
    es.hasNext != 0 && !es.detProb.less or3DetThresh &&
    cand != u && candG == es.nxtGen && decide ((2 : UInt32) ≤ candG)
  let v0Next :=
    if hasValidNext then
      let q0 := (getEdgeSnap gs cand 0).q0
      let q1 := (getEdgeSnap gs cand 1).q0
      or2Widen (if q0.less q1 then q1 else q0)
    else PortableTrig.zero64
  let newQ0 :=
    (or2Admit32 (or2Narrow (or2Add64 r0Eff (or2Mul64 gam64 v0Next)))).project or3WeightBound
  let dQ0 := abs32 (or2Admit32 (or2Sub32 newQ0 es.q0))
  (setEdgeSnap gs u a { es with q0 := newQ0 }, dQ0)

private def snapPushFifo (gs : Or3GraphSnap) (u : UInt16) : Or3GraphSnap :=
  let ns := getNodeSnap gs u
  if ns.inQ != 0 || decide (qCap ≤ gs.fifo.count.toNat) then gs
  else
    let tailIdx := gs.fifo.tail.toNat % qCap
    let nextTail := ((tailIdx + 1) % qCap).toUInt32
    let ff' : FifoSnap :=
      { head := gs.fifo.head
        tail := nextTail
        count := gs.fifo.count + 1
        q0 := if gs.fifo.count == 0 then u else gs.fifo.q0
        q1 := if gs.fifo.count == 1 then u else gs.fifo.q1 }
    let gs1 := setNodeSnap gs u { ns with inQ := 1 }
    { gs1 with fifo := ff' }

private def snapFifoOnePop (gs : Or3GraphSnap) : Or3GraphSnap :=
  if gs.fifo.count == 0 then gs
  else
    let headIdx := gs.fifo.head.toNat % qCap
    let v := gs.fifo.q0
    let nextHead := ((headIdx + 1) % qCap).toUInt32
    let ff1 : FifoSnap :=
      { head := nextHead
        tail := gs.fifo.tail
        count := gs.fifo.count - 1
        q0 := gs.fifo.q1
        q1 := 0 }
    let vNs := getNodeSnap gs v
    let gs1 := { setNodeSnap gs v { vNs with inQ := 0 } with fifo := ff1 }
    if !vNs.live then gs1
    else
      let gs2 := { gs1 with diagPlanBackups := satIncU64 gs1.diagPlanBackups }
      let ie := vNs.in0
      let u := ie.src
      let uNs := getNodeSnap gs2 u
      let uEs := getEdgeSnap gs2 u ie.act.toNat
      let uG : UInt32 := if uNs.live then 2 else 0
      let valid :=
        ie.srcGen != 0 && decide ((2 : UInt32) ≤ ie.srcGen) && u != v &&
        uG == ie.srcGen && decide (ie.act.toNat < 2) &&
        uEs.hasNext != 0 && uEs.nxt == v && uEs.nxtGen == 2
      if !valid then gs2
      else
        let (gs3, md) := snapBackupEdge gs2 u ie.act.toNat
        let uNewE := snapRecomputeVExp gs3 u
        let uOldE := (getNodeSnap gs3 u).vExp
        let gs4 := setNodeSnap gs3 u { getNodeSnap gs3 u with vExp := uNewE }
        let duE := abs32 (or2Admit32 (or2Sub32 uNewE uOldE))
        if or3TieWindow.less md || or3TieWindow.less duE then snapPushFifo gs4 u
        else gs4

private def snapRunFifo (gs : Or3GraphSnap) : Or3GraphSnap :=
  Nat.rec gs (fun _ acc => snapFifoOnePop acc) kPlan

private def snapOverlay (gs : Or3GraphSnap) (curNode : UInt16) : Binary32 × Binary32 :=
  if !gs.compositeControllable then (Binary32.zero, Binary32.zero)
  else
    let q0 := (or2Admit32 (or2Narrow (or2Widen (getEdgeSnap gs curNode 0).q0))).project
      or3WeightBound
    let q1 := (or2Admit32 (or2Narrow (or2Widen (getEdgeSnap gs curNode 1).q0))).project
      or3WeightBound
    let vPlanMax := if q0.less q1 then q1 else q0
    let needExp := !or3EvtEps.less vPlanMax
    let markovRel := !or3EvtEps.less (or2AdmitNonneg32 (getNodeSnap gs curNode).rVar)
    let expScale :=
      if needExp then
        or2AdmitNonneg32 (or2Mul32 (or2AdmitNonneg32 or3BetaExp)
          (or2Add32 Binary32.one (or2AdmitNonneg32 (or2Sub32 Binary32.zero Binary32.zero))))
      else Binary32.zero
    let evalA (a : Nat) (qa : Binary32) : Binary32 :=
      let qp := if markovRel then qa else Binary32.zero
      let qe :=
        if needExp then or2AdmitNonneg32 (or2Mul32 expScale (snapEvalEdgeExp gs curNode a))
        else Binary32.zero
      or2Admit32 (or2Narrow (or2Add64 (or2Widen Binary32.zero) (or2Add64 (or2Widen qp) (or2Widen qe))))
    (evalA 0 q0, evalA 1 q1)

private def graphPreStepTail (gs5 : Or3GraphSnap) (prevNode : UInt16) (pa : Nat) : Or3GraphSnap :=
  let (gs6, md) := snapBackupEdge gs5 prevNode pa
  let newExp := snapRecomputeVExp gs6 prevNode
  let oldExp := (getNodeSnap gs6 prevNode).vExp
  let gs7 := setNodeSnap gs6 prevNode { getNodeSnap gs6 prevNode with vExp := newExp }
  let dExp := abs32 (or2Admit32 (or2Sub32 newExp oldExp))
  let gs8 := if or3TieWindow.less md || or3TieWindow.less dExp then snapPushFifo gs7 prevNode else gs7
  snapRunFifo gs8

private def graphPreStepMid (gs0 : Or3GraphSnap) (curNode : UInt16) (rewNorm : Binary32) :
    Or3GraphSnap :=
  let prevNode := gs0.prevNode
  let pa := gs0.prevActPlan.toNat
  let oldEs := getEdgeSnap gs0 prevNode pa
  let matchedNonSelf :=
    curNode != prevNode && oldEs.hasNext != 0 && oldEs.nxt == curNode && oldEs.nxtGen == 2
  let oa := if pa == 0 then 1 else 0
  let oEs := getEdgeSnap gs0 prevNode oa
  let hasDistinct :=
    oEs.hasNext != 0 && (oEs.nxt != curNode || oEs.nxtGen != 2)
  let gs1 :=
    if matchedNonSelf && hasDistinct then
      let cnt' := satIncU64 gs0.confirmedCtrlEvents
      { gs0 with
        confirmedCtrlEvents := cnt'
        compositeControllable :=
          gs0.compositeControllable || decide (confirmedCtrlThreshold ≤ cnt'.toNat) }
    else gs0
  let visits' := satIncVisit oldEs.visits
  let r0Old64 := or2Widen oldEs.r0
  let rew64 := or2Widen (or2Admit32 rewNorm)
  let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
  let ab64 := or2Widen or3AlphaInitBias
  let omAb64 := or2Sub64 PortableTrig.one64 ab64
  let fullErr := or2Sub64 rew64 (or2Add64 r0Old64 PortableTrig.zero64)
  let sqErr := or2Mul64 fullErr fullErr
  let oldERV := or2Widen (or2AdmitNonneg32 oldEs.rVar)
  let newERV := or2AdmitNonneg32
    (or2Narrow (or2Add64 (or2Mul64 omAb64 oldERV) (or2Mul64 ab64 sqErr)))
  let gs2 :=
    if 2 ≤ visits'.toNat then
      let pNs := getNodeSnap gs1 prevNode
      let oldNRV := or2Widen (or2AdmitNonneg32 pNs.rVar)
      let newNRV := or2AdmitNonneg32
        (or2Narrow (or2Add64 (or2Mul64 omAb64 oldNRV) (or2Mul64 ab64 sqErr)))
      setNodeSnap gs1 prevNode { pNs with rVar := newNRV }
    else gs1
  let newR0 :=
    (or2Admit32 (or2Narrow (or2Add64 r0Old64 (or2Mul64 ap64 (or2Sub64 rew64 r0Old64))))).project
      or3TdClip
  let es2 : EdgeSnap :=
    { oldEs with visits := visits', lastStep := gs2.stepIdx, r0 := newR0, rVar := newERV }
  let gs2' := setEdgeSnap gs2 prevNode pa es2
  let wasDetEdge := oldEs.hasNext == 2 && !oldEs.detProb.less or3DetThresh
  let edgeMatched := oldEs.hasNext != 0 && oldEs.nxt == curNode && oldEs.nxtGen == 2
  let detRate64 := or2Widen or3EtaLin
  let omDet64 := or2Sub64 PortableTrig.one64 detRate64
  let gs3 :=
    if wasDetEdge then
      let gUpd :=
        if edgeMatched then or2Add64 (or2Mul64 omDet64 (or2Widen gs2'.graphDetHit)) detRate64
        else or2Mul64 omDet64 (or2Widen gs2'.graphDetHit)
      { gs2' with
        graphDetHit := or2AdmitNonneg32 (or2Narrow gUpd)
        graphDetSeen := satIncU64 gs2'.graphDetSeen }
    else gs2'
  let trOut := stepEdgeTransition curNode 2 oldEs.nxt oldEs.nxtGen oldEs.hasNext oldEs.detProb
  let es3 : EdgeSnap :=
    { es2 with nxt := trOut.edgeNext, nxtGen := trOut.edgeNextGen,
               hasNext := trOut.edgeHasNext, detProb := trOut.edgeDetProb }
  let gs4 := setEdgeSnap gs3 prevNode pa es3
  if !trOut.edgeDetProb.less or3DetThresh && curNode != prevNode then
    let dstNs := getNodeSnap gs4 curNode
    let ie := dstNs.in0
    let exists0 := ie.src == prevNode && ie.srcGen == 2 && ie.act == pa.toUInt16
    if exists0 then gs4
    else setNodeSnap gs4 curNode { dstNs with inHead := 1, in0 := ⟨prevNode, pa.toUInt16, 2⟩ }
  else gs4

private def graphPreStepSnap (gs : Or3GraphSnap) (n : Nat) :
    Or3GraphSnap × (Binary32 × Binary32) × UInt16 :=
  let curNode : UInt16 := if or3WitnessCurVal n == 100 then 1824 else 208
  let gs0 := snapAllocNode gs curNode
  let gs5 := graphPreStepMid gs0 curNode (or3WitnessRew n)
  let gs9 := graphPreStepTail gs5 gs0.prevNode gs0.prevActPlan.toNat
  let qOut := snapOverlay gs9 curNode
  (gs9, qOut, curNode)

private def graphStepSnap (gs : Or3GraphSnap) (n : Nat) : Or3GraphSnap :=
  let (gsPre, _, curNode) := graphPreStepSnap gs n
  { gsPre with
    stepIdx := satIncU64 gsPre.stepIdx
    hasPrevNode := true
    prevNode := curNode
    prevActPlan := (or3WitnessAct n).toUInt32 }

private def graphSnapRun : Nat → Or3GraphSnap
  | 0 => graphSnap20
  | k + 1 => graphStepSnap (graphSnapRun k) (20 + k)

private def discStepSnapFast (lu64 om64 stayHi64 stayLo64 halfTau64 : Binary64)
    (ds : Or3DiscSnap) (n : Nat) : Or3DiscSnap × Bool :=
  let hasPrev := decide (0 < n)
  let doPrev := hasPrev && ds.stepIdx != 0
  if !doPrev then
    ({ ds with stepIdx := satIncU64 ds.stepIdx }, false)
  else
    let vPrev := or3WitnessCurVal (n - 1)
    let pa := or3WitnessAct (n - 1)
    let vCur := or3WitnessCurVal n
    let changed := vCur != vPrev
    let stayed := if changed then PortableTrig.zero64 else PortableTrig.one64
    let stayM' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ds.stayM) (or2Mul64 lu64 stayed))
    let stayS1' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ds.stayS1) lu64)
    let staySeen' := satIncU64 ds.staySeen
    let naHit :=
      if vPrev == 100 then ds.naLiveA && ds.naPredA == vCur
      else ds.naLiveB && ds.naPredB == vCur
    let hitNoAct := (!changed) || naHit
    let trHit :=
      if vPrev == 100 then
        if pa == 0 then ds.trLiveA0 else ds.trLiveA1
      else ds.trLiveB0
    let trPred :=
      if vPrev == 100 then
        if pa == 0 then ds.trPredA0 else ds.trPredA1
      else ds.trPredB0
    let g1 :=
      if trHit then
        or2Sub64 (if trPred == vCur then PortableTrig.one64 else PortableTrig.zero64)
          (if hitNoAct then PortableTrig.one64 else PortableTrig.zero64)
      else PortableTrig.zero64
    let eval1' := if trHit then satIncU64 ds.eval1 else ds.eval1
    let zs := updateZStats g1 lu64 om64 ⟨ds.m1, ds.s21, ds.s11, ds.w21, ds.z1⟩ eval1'
    let persistent' :=
      if or3MinEvalSeen ≤ staySeen'.toNat && or3S1Min64.less stayS1' then
        let stayHat := or2Div64 stayM' stayS1'
        if !ds.persistent then stayHi64.less stayHat else stayLo64.less stayHat
      else ds.persistent
    let pass1 := decide (or3MinEvalSeen ≤ eval1'.toNat) && witnessTau4.less zs.z
    let hold1 := decide (or3MinEvalSeen ≤ eval1'.toNat) && halfTau64.less zs.z
    let fastCtrl' := if !ds.fastCtrl then pass1 else hold1
    let inState' := fastCtrl'
    let newHash := if inState' then witnessActiveHash else 0
    let hashChanged := newHash != ds.activeSetHash
    ({ stepIdx := satIncU64 ds.stepIdx
       staySeen := staySeen'
       stayM := stayM'
       stayS1 := stayS1'
       persistent := persistent'
       eval1 := eval1'
       m1 := zs.m
       s21 := zs.s2
       s11 := zs.s1
       w21 := zs.w2
       z1 := zs.z
       fastCtrl := fastCtrl'
       inState := inState'
       activeSetHash := newHash
       naLiveA := if vPrev == 100 then true else ds.naLiveA
       naPredA := if vPrev == 100 then vCur else ds.naPredA
       naLiveB := if vPrev == 100 then ds.naLiveB else true
       naPredB := if vPrev == 100 then ds.naPredB else vCur
       trLiveA0 := if vPrev == 100 && pa == 0 then true else ds.trLiveA0
       trPredA0 := if vPrev == 100 && pa == 0 then vCur else ds.trPredA0
       trLiveA1 := if vPrev == 100 && pa == 1 then true else ds.trLiveA1
       trPredA1 := if vPrev == 100 && pa == 1 then vCur else ds.trPredA1
       trLiveB0 := if vPrev != 100 then true else ds.trLiveB0
       trPredB0 := if vPrev != 100 then vCur else ds.trPredB0 },
     hashChanged)

private theorem discStepSnapFast_eq (ds : Or3DiscSnap) (n : Nat) :
    discStepSnapFast
      (or2Widen (or2AdmitNonneg32 or2LambdaU))
      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU)))
      (or2Widen or3DetThresh)
      (or2Widen or3EvtEps)
      (or2Mul64 (or2Widen or3ItoKappa) witnessTau4) ds n = discStepSnap ds n := rfl

private def checkDiscStep (s s' : Or3DiscSnap) (hc : Bool) (i : Nat) : Bool :=
  (!s.persistent) &&
  (if decide (i ≤ 19) then (!s.inState) && (s.activeSetHash == 0) else true) &&
  (if decide (i ≤ 18) then !hc else true) &&
  (if i == 19 then (s.stepIdx == 19) && hc else true) &&
  (if i == 20 then s.inState && (s.activeSetHash == witnessActiveHash) else true) &&
  (if decide (20 ≤ i) && decide (i ≤ 33) then
    s.inState && (!hc) && s'.inState && (s'.activeSetHash == witnessActiveHash)
   else true)

private def checkDiscAllGo (lu64 om64 stayHi64 stayLo64 halfTau64 : Binary64)
    (s : Or3DiscSnap) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    let p := discStepSnapFast lu64 om64 stayHi64 stayLo64 halfTau64 s i
    checkDiscStep s p.1 p.2 i &&
      checkDiscAllGo lu64 om64 stayHi64 stayLo64 halfTau64 p.1 rem (i + 1)

private def checkDiscAll : Bool :=
  let lu64 := or2Widen (or2AdmitNonneg32 or2LambdaU)
  let om64 := or2Sub64 PortableTrig.one64 lu64
  let stayHi64 := or2Widen or3DetThresh
  let stayLo64 := or2Widen or3EvtEps
  let halfTau64 := or2Mul64 (or2Widen or3ItoKappa) witnessTau4
  checkDiscAllGo lu64 om64 stayHi64 stayLo64 halfTau64 (discSnapRun 0) 35 0

private theorem checkDiscAll_true : checkDiscAll = true := by
  decide +kernel

private theorem checkDiscAllGo_sound : ∀ rem i n,
    checkDiscAllGo
      (or2Widen (or2AdmitNonneg32 or2LambdaU))
      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU)))
      (or2Widen or3DetThresh) (or2Widen or3EvtEps)
      (or2Mul64 (or2Widen or3ItoKappa) witnessTau4)
      (discSnapRun i) rem i = true →
    i ≤ n → n < i + rem →
    checkDiscStep (discSnapRun n) (discStepSnap (discSnapRun n) n).1
      (discStepSnap (discSnapRun n) n).2 n = true
  | 0, _, _, _, _, hlt => by omega
  | rem + 1, i, n, hOk, hi, hlt => by
    unfold checkDiscAllGo at hOk
    dsimp only at hOk
    rw [discStepSnapFast_eq] at hOk
    have hPair := Bool.and_eq_true_iff.mp hOk
    by_cases heq : n = i
    · subst heq; exact hPair.1
    · exact checkDiscAllGo_sound rem (i + 1) n hPair.2 (by omega) (by omega)

private theorem checkDiscStep_at (n : Nat) (hn : n ≤ 34) :
    checkDiscStep (discSnapRun n) (discStepSnap (discSnapRun n) n).1
      (discStepSnap (discSnapRun n) n).2 n = true :=
  checkDiscAllGo_sound 35 0 n checkDiscAll_true (Nat.zero_le _) (by omega)

private theorem witness_disc_facts :
    (∀ n, n ≤ 34 → (discSnapRun n).persistent = false) ∧
    (∀ n, n ≤ 19 → (discSnapRun n).inState = false) ∧
    (∀ n, n ≤ 19 → (discSnapRun n).activeSetHash = 0) ∧
    (∀ n, n ≤ 18 → (discStepSnap (discSnapRun n) n).2 = false) ∧
    (discStepSnap (discSnapRun 19) 19).2 = true ∧
    (discSnapRun 20).inState = true ∧
    (∀ n, n ≤ 33 → 20 ≤ n → (discSnapRun n).inState = true ∧
      (discStepSnap (discSnapRun n) n).2 = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h := checkDiscStep_at n hn
    unfold checkDiscStep at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1
  · intro n hn
    have h := checkDiscStep_at n (by omega)
    unfold checkDiscStep at h
    have hLe : decide (n ≤ 19) = true := decide_eq_true hn
    simp only [hLe, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.2.1
  · intro n hn
    have h := checkDiscStep_at n (by omega)
    unfold checkDiscStep at h
    have hLe : decide (n ≤ 19) = true := decide_eq_true hn
    simp only [hLe, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.2.2
  · intro n hn
    have h := checkDiscStep_at n (by omega)
    unfold checkDiscStep at h
    have hLe : decide (n ≤ 18) = true := decide_eq_true hn
    simp only [hLe, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.2
  · have h := checkDiscStep_at 19 (by omega)
    unfold checkDiscStep at h
    have h19 : ((19 : Nat) == 19) = true := rfl
    simp only [h19, ↓reduceIte, Bool.and_eq_true] at h
    exact h.1.1.2.2
  · have h := checkDiscStep_at 20 (by omega)
    unfold checkDiscStep at h
    have h20 : ((20 : Nat) == 20) = true := rfl
    simp only [h20, ↓reduceIte, Bool.and_eq_true] at h
    exact h.1.2.1
  · intro n hnHi hnLo
    have h := checkDiscStep_at n (by omega)
    unfold checkDiscStep at h
    have hRg : (decide (20 ≤ n) && decide (n ≤ 33)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnLo, decide_eq_true hnHi⟩
    simp only [hRg, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.2.1.1.1, h.2.1.1.2⟩

private theorem witness_disc_facts_extra :
    (discSnapRun 19).stepIdx = 19 ∧
    (discSnapRun 20).activeSetHash = witnessActiveHash := by
  have h19 := checkDiscStep_at 19 (by omega)
  have h20 := checkDiscStep_at 20 (by omega)
  unfold checkDiscStep at h19 h20
  have h19Eq : ((19 : Nat) == 19) = true := rfl
  have h20Eq : ((20 : Nat) == 20) = true := rfl
  simp only [h19Eq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h19
  simp only [h20Eq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h20
  exact ⟨h19.1.1.2.1, h20.1.2.2⟩

private theorem graphStepSnap_eq (gs : Or3GraphSnap) (n : Nat) :
    graphStepSnap gs n =
      { (graphPreStepSnap gs n).1 with
        stepIdx := satIncU64 (graphPreStepSnap gs n).1.stepIdx
        hasPrevNode := true
        prevNode := (graphPreStepSnap gs n).2.2
        prevActPlan := (or3WitnessAct n).toUInt32 } := by
  unfold graphStepSnap
  cases hP : graphPreStepSnap gs n with
  | mk gsPre rest =>
    cases rest with
    | mk qOut curNode => rfl

private def checkGraphStep (gs : Or3GraphSnap)
    (pre : Or3GraphSnap × (Binary32 × Binary32) × UInt16) (k : Nat) : Bool :=
  decide (gs.graphDetSeen.toNat < tStale - 1) &&
  decide (gs.stepIdx.toNat = 20 + k) &&
  gs.hasPrevNode &&
  (gs.prevNode == (if or3WitnessCurVal (20 + k - 1) == 100 then 1824 else 208)) &&
  (gs.prevActPlan == (or3WitnessAct (20 + k - 1)).toUInt32) &&
  (getNodeSnap gs gs.prevNode).live &&
  (gs.nodeA.live || (gs.nodeA.inQ == 0)) &&
  (gs.nodeB.live || (gs.nodeB.inQ == 0)) &&
  (getNodeSnap pre.1 pre.2.2).live &&
  (if k == 12 then
    (pre.1.eA1.hasNext == 2) && pre.1.compositeControllable && (pre.2.1.2 == Binary32.one)
   else true) &&
  (if k == 13 then
    (gs.confirmedCtrlEvents == 4) && gs.compositeControllable && (gs.eA1.hasNext == 2) &&
    (pre.1.eA1.hasNext == 2) && decide (0 < pre.1.diagPlanBackups.toNat) &&
    or3EvtEps.less pre.1.eA1.q0 && (pre.1.nodeA.rVar == Binary32.zero) &&
    (pre.2.1.2 != Binary32.zero) && (pre.2.1.2 == pre.1.eA1.q0)
   else true)

private def checkGraphAll (gs : Or3GraphSnap) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    let pre := graphPreStepSnap gs (20 + k)
    let gs' : Or3GraphSnap :=
      { pre.1 with
        stepIdx := satIncU64 pre.1.stepIdx
        hasPrevNode := true
        prevNode := pre.2.2
        prevActPlan := (or3WitnessAct (20 + k)).toUInt32 }
    checkGraphStep gs pre k && checkGraphAll gs' rem (k + 1)

private theorem checkGraphAll_true : checkGraphAll (graphSnapRun 0) 14 0 = true := by
  decide +kernel

private theorem checkGraphAll_sound : ∀ rem k j,
    checkGraphAll (graphSnapRun k) rem k = true →
    k ≤ j → j < k + rem →
    checkGraphStep (graphSnapRun j) (graphPreStepSnap (graphSnapRun j) (20 + j)) j = true
  | 0, _, _, _, _, hlt => by omega
  | rem + 1, k, j, hOk, hk, hlt => by
    unfold checkGraphAll at hOk
    dsimp only at hOk
    have hStep : ({ (graphPreStepSnap (graphSnapRun k) (20 + k)).1 with
        stepIdx := satIncU64 (graphPreStepSnap (graphSnapRun k) (20 + k)).1.stepIdx
        hasPrevNode := true
        prevNode := (graphPreStepSnap (graphSnapRun k) (20 + k)).2.2
        prevActPlan := (or3WitnessAct (20 + k)).toUInt32 } : Or3GraphSnap) =
        graphSnapRun (k + 1) := (graphStepSnap_eq (graphSnapRun k) (20 + k)).symm
    rw [hStep] at hOk
    have hPair := Bool.and_eq_true_iff.mp hOk
    by_cases heq : j = k
    · subst heq; exact hPair.1
    · exact checkGraphAll_sound rem (k + 1) j hPair.2 (by omega) (by omega)

private theorem checkGraphStep_at (k : Nat) (hk : k ≤ 13) :
    checkGraphStep (graphSnapRun k) (graphPreStepSnap (graphSnapRun k) (20 + k)) k = true :=
  checkGraphAll_sound 14 0 k checkGraphAll_true (Nat.zero_le _) (by omega)

private theorem witness_graph_facts :
    (∀ k, k ≤ 13 → (graphSnapRun k).graphDetSeen.toNat < tStale - 1) ∧
    (∀ k, k ≤ 13 → (graphSnapRun k).stepIdx.toNat = 20 + k) ∧
    (∀ k, k ≤ 13 → (graphSnapRun k).hasPrevNode = true ∧
      (graphSnapRun k).prevNode = (if or3WitnessCurVal (20 + k - 1) == 100 then 1824 else 208) ∧
      (graphSnapRun k).prevActPlan = (or3WitnessAct (20 + k - 1)).toUInt32 ∧
      (getNodeSnap (graphSnapRun k) (graphSnapRun k).prevNode).live = true ∧
      ((graphSnapRun k).nodeA.live = false → (graphSnapRun k).nodeA.inQ = 0) ∧
      ((graphSnapRun k).nodeB.live = false → (graphSnapRun k).nodeB.inQ = 0) ∧
      (getNodeSnap (graphPreStepSnap (graphSnapRun k) (20 + k)).1
        (graphPreStepSnap (graphSnapRun k) (20 + k)).2.2).live = true) ∧
    (graphSnapRun 13).confirmedCtrlEvents = 4 ∧
    (graphSnapRun 13).compositeControllable = true ∧
    (graphSnapRun 13).eA1.hasNext = 2 ∧
    (graphPreStepSnap (graphSnapRun 12) 32).1.eA1.hasNext = 2 ∧
    (graphPreStepSnap (graphSnapRun 12) 32).1.compositeControllable = true ∧
    (graphPreStepSnap (graphSnapRun 12) 32).2.1.2 = Binary32.one ∧
    (graphPreStepSnap (graphSnapRun 13) 33).1.eA1.hasNext = 2 ∧
    0 < (graphPreStepSnap (graphSnapRun 13) 33).1.diagPlanBackups.toNat ∧
    or3EvtEps.less (graphPreStepSnap (graphSnapRun 13) 33).1.eA1.q0 = true ∧
    (graphPreStepSnap (graphSnapRun 13) 33).1.nodeA.rVar = Binary32.zero ∧
    (graphPreStepSnap (graphSnapRun 13) 33).2.1.2 ≠ Binary32.zero ∧
    (graphPreStepSnap (graphSnapRun 13) 33).2.1.2 =
      (graphPreStepSnap (graphSnapRun 13) 33).1.eA1.q0 := by
  have h12 := checkGraphStep_at 12 (by omega)
  have h13 := checkGraphStep_at 13 (by omega)
  have h32 : (20 : Nat) + 12 = 32 := rfl
  have h33 : (20 : Nat) + 13 = 33 := rfl
  rw [h32] at h12
  rw [h33] at h13
  unfold checkGraphStep at h12 h13
  have h12Eq : ((12 : Nat) == 12) = true := rfl
  have h12Ne13 : ((12 : Nat) == 13) = false := rfl
  have h13Ne12 : ((13 : Nat) == 12) = false := rfl
  have h13Eq : ((13 : Nat) == 13) = true := rfl
  simp only [h12Eq, h12Ne13, ↓reduceIte, Bool.false_eq_true, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at h12
  simp only [h13Eq, h13Ne12, ↓reduceIte, Bool.false_eq_true, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h13
  refine ⟨?_, ?_, ?_,
    h13.2.1.1.1.1.1.1.1.1, h13.2.1.1.1.1.1.1.1.2, h13.2.1.1.1.1.1.1.2,
    h12.2.1.1, h12.2.1.2, h12.2.2,
    h13.2.1.1.1.1.1.2, of_decide_eq_true h13.2.1.1.1.1.2, h13.2.1.1.1.2, h13.2.1.1.2,
    h13.2.1.2, h13.2.2⟩
  · intro k hk
    have h := checkGraphStep_at k hk
    unfold checkGraphStep at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1
  · intro k hk
    have h := checkGraphStep_at k hk
    unfold checkGraphStep at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.1.1.1.1.1.1.1.1.2
  · intro k hk
    have h := checkGraphStep_at k hk
    unfold checkGraphStep at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨h.1.1.1.1.1.1.1.1.2, beq_iff_eq.mp h.1.1.1.1.1.1.1.2,
      beq_iff_eq.mp h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, ?_, ?_, h.1.1.2⟩
    · intro hF
      rcases h.1.1.1.1.2 with hT | h0
      · rw [hF] at hT; cases hT
      · exact beq_iff_eq.mp h0
    · intro hF
      rcases h.1.1.1.2 with hT | h0
      · rw [hF] at hT; cases hT
      · exact beq_iff_eq.mp h0

private theorem inEdgeEmpty_beq : (Or3InEdge.empty == Or3InEdge.empty) = true :=
  beq_self_eq_true Or3InEdge.empty

private theorem witness_disc_ash_in (n : Nat) (hnLo : 20 ≤ n) (hnHi : n ≤ 33) :
    (discStepSnap (discSnapRun n) n).1.inState = true ∧
    (discStepSnap (discSnapRun n) n).1.activeSetHash = witnessActiveHash := by
  have h := checkDiscStep_at n (by omega)
  unfold checkDiscStep at h
  have hRg : (decide (20 ≤ n) && decide (n ≤ 33)) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnLo, decide_eq_true hnHi⟩
  simp only [hRg, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2.1.2, h.2.2⟩

private theorem inEdge_ne_empty_of_gen2 (src act : UInt16) :
    (Or3InEdge.mk src act 2 == Or3InEdge.empty) = false :=
  beq_eq_false_iff_ne.mpr (fun h => by cases h)

private theorem or3WitnessRun_succ (n : Nat) :
    or3WitnessRun (n + 1) = or3WitnessStepAt (or3WitnessRun n) n := rfl

private theorem witness_disc_init : MatchesOr3Disc (or3WitnessRun 0) (discSnapRun 0) := by
  have hWf := or3Init_wellFormed or3WitnessWire
  have hInitD : (or3Init or3WitnessWire).disc.ctrl = Array.replicate cMax Or3CtrlChan.empty ∧
      (or3Init or3WitnessWire).disc.ctrlChans = #[] ∧
      (or3Init or3WitnessWire).disc.activeSetHash = 0 ∧
      (or3Init or3WitnessWire).disc.everOverflowed = false ∧
      (or3Init or3WitnessWire).disc.naGen = Array.replicate naCells 0 ∧
      (or3Init or3WitnessWire).disc.trGen = Array.replicate trCells 0 ∧
      (or3Init or3WitnessWire).nodes.diagNodeEvictions = 0 ∧
      (or3Init or3WitnessWire).nodes.nodeGen = Array.replicate (nStatesFor 2) 0 ∧
      (or3Init or3WitnessWire).fifo.stepIdx = 0 := by
    unfold or3Init or3InitCosted or3InitDiscoverCosted or3InitNodesCosted or3InitFifoCosted
    repeat rw [or3Bind_val]
    repeat rw [or3ReplicateArrayCosted_val]
    repeat rw [CostedWith.op_val]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hC0 : getCtrlChan (or3WitnessRun 0).disc.ctrl 0 = Or3CtrlChan.empty := by
    change getCtrlChan (or3Init or3WitnessWire).disc.ctrl 0 = Or3CtrlChan.empty
    rw [hInitD.1]; exact getCtrlChan_replicate_empty cMax 0
  have hNa0 : ∀ i, getU32 (or3WitnessRun 0).disc.naGen i = 0 := fun i => by
    change getU32 (or3Init or3WitnessWire).disc.naGen i = 0
    rw [hInitD.2.2.2.2.1]; exact getU32_replicate_zero naCells i
  have hTr0 : ∀ i, getU32 (or3WitnessRun 0).disc.trGen i = 0 := fun i => by
    change getU32 (or3Init or3WitnessWire).disc.trGen i = 0
    rw [hInitD.2.2.2.2.2.1]; exact getU32_replicate_zero trCells i
  have hNG0 : ∀ i, getU32 (or3WitnessRun 0).nodes.nodeGen i = 0 := fun i => by
    change getU32 (or3Init or3WitnessWire).nodes.nodeGen i = 0
    rw [hInitD.2.2.2.2.2.2.2.1]; exact getU32_replicate_zero (nStatesFor 2) i
  dsimp only [discSnapRun, discSnapInit]
  refine ⟨hWf, hInitD.2.2.2.2.2.2.2.2, hInitD.2.2.2.1, (fun h => by cases h),
    ⟨hInitD.2.2.2.2.2.2.1, Or.inl (hNG0 1824), ⟨hNG0 1825, hNG0 1826, hNG0 1827⟩,
     Or.inl (hNG0 208), ⟨hNG0 209, hNG0 210, hNG0 211⟩⟩,
    by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl,
    by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl,
    by rw [hC0]; rfl, by rw [hC0]; rfl, by rw [hC0]; rfl,
    hInitD.2.1, hInitD.2.2.1, hNa0 240, ⟨hNa0 241, hNa0 242, hNa0 243⟩,
    hNa0 200, ⟨hNa0 201, hNa0 202, hNa0 203⟩,
    hTr0 80, hTr0 81, hTr0 62, hTr0 63, hTr0 14, hTr0 15⟩

private theorem or3Lookup4Way_way0 (tagArr genArr : Array UInt32) (lruArr : Array UInt64)
    (base : Nat) (tag : UInt32) (live : Bool)
    (h0 : if live then getU32 genArr base = 1 ∧ getU32 tagArr base = tag
          else getU32 genArr base = 0)
    (h1 : getU32 genArr (base + 1) = 0) (h2 : getU32 genArr (base + 2) = 0)
    (h3 : getU32 genArr (base + 3) = 0) :
    or3Lookup4Way tagArr genArr lruArr base 1 tag = ⟨live, 0⟩ := by
  have h01 : ((0 : UInt32) == 1) = false := by decide
  have hLtM : decide ((0 : UInt64) < or2U64Max) = true := by decide
  have hNotLt0 : decide ((0 : UInt64) < 0) = false := by decide
  unfold or3Lookup4Way
  cases live with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    simp only [Nat.add_zero, h0, h1, h2, h3, h01, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (0 : UInt64) < or2U64Max by decide, show ¬ ((0 : UInt64) < 0) by decide]
  | true =>
    simp only [↓reduceIte] at h0
    simp only [Nat.add_zero, h0.1, h0.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Bool.false_eq_true]

private theorem lookup2WayCell_way0 (tagArr genArr : Array UInt32) (lruArr : Array UInt64)
    (base : Nat) (tag : UInt32) (live : Bool)
    (h0 : if live then getU32 genArr base = 1 ∧ getU32 tagArr base = tag
          else getU32 genArr base = 0)
    (h1 : getU32 genArr (base + 1) = 0) :
    lookup2WayCell tagArr genArr lruArr base 1 tag = ⟨live, 0⟩ := by
  have h01 : ((0 : UInt32) == 1) = false := by decide
  unfold lookup2WayCell
  cases live with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    simp only [h0, h1, h01, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show ¬ ((0 : UInt64) < 0) by decide]
  | true =>
    simp only [↓reduceIte] at h0
    simp only [h0.1, h0.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private def Rule2SimPost (r2 : Rule2Out) (sn : Or3DiscSnap) : Prop :=
  r2.eval1 = sn.eval1 ∧ r2.zs.m = sn.m1 ∧ r2.zs.s2 = sn.s21 ∧ r2.zs.s1 = sn.s11 ∧
  r2.zs.w2 = sn.w21 ∧ r2.zs.z = sn.z1 ∧
  (if sn.naLiveA then
     getU32 r2.naGen 240 = 1 ∧ getU32 r2.naTag 240 = 2347598421 ∧
     getU64 r2.naPred 240 = sn.naPredA
   else getU32 r2.naGen 240 = 0) ∧
  (getU32 r2.naGen 241 = 0 ∧ getU32 r2.naGen 242 = 0 ∧ getU32 r2.naGen 243 = 0) ∧
  (if sn.naLiveB then
     getU32 r2.naGen 200 = 1 ∧ getU32 r2.naTag 200 = 4120038537 ∧
     getU64 r2.naPred 200 = sn.naPredB
   else getU32 r2.naGen 200 = 0) ∧
  (getU32 r2.naGen 201 = 0 ∧ getU32 r2.naGen 202 = 0 ∧ getU32 r2.naGen 203 = 0) ∧
  (if sn.trLiveA0 then
     getU32 r2.trGen 80 = 1 ∧ getU32 r2.trTag 80 = 2106061558 ∧
     getU64 r2.trPred 80 = sn.trPredA0
   else getU32 r2.trGen 80 = 0) ∧
  getU32 r2.trGen 81 = 0 ∧
  (if sn.trLiveA1 then
     getU32 r2.trGen 62 = 1 ∧ getU32 r2.trTag 62 = 3344392799 ∧
     getU64 r2.trPred 62 = sn.trPredA1
   else getU32 r2.trGen 62 = 0) ∧
  getU32 r2.trGen 63 = 0 ∧
  (if sn.trLiveB0 then
     getU32 r2.trGen 14 = 1 ∧ getU32 r2.trTag 14 = 2315029218 ∧
     getU64 r2.trPred 14 = sn.trPredB0
   else getU32 r2.trGen 14 = 0) ∧
  getU32 r2.trGen 15 = 0

private theorem discStepSnap_rule2_proj (ds : Or3DiscSnap) (n : Nat)
    (hDoPrev : (decide (0 < n) && ds.stepIdx != 0) = true) :
    let vPrev := or3WitnessCurVal (n - 1)
    let pa := or3WitnessAct (n - 1)
    let vCur := or3WitnessCurVal n
    let lu64 := or2Widen (or2AdmitNonneg32 or2LambdaU)
    let om64 := or2Sub64 PortableTrig.one64 lu64
    let changed := vCur != vPrev
    let naHit :=
      if vPrev == 100 then ds.naLiveA && ds.naPredA == vCur
      else ds.naLiveB && ds.naPredB == vCur
    let hitNoAct := (!changed) || naHit
    let trHit :=
      if vPrev == 100 then
        if pa == 0 then ds.trLiveA0 else ds.trLiveA1
      else ds.trLiveB0
    let trPred :=
      if vPrev == 100 then
        if pa == 0 then ds.trPredA0 else ds.trPredA1
      else ds.trPredB0
    let g1 :=
      if trHit then
        or2Sub64 (if trPred == vCur then PortableTrig.one64 else PortableTrig.zero64)
          (if hitNoAct then PortableTrig.one64 else PortableTrig.zero64)
      else PortableTrig.zero64
    let eval1' := if trHit then satIncU64 ds.eval1 else ds.eval1
    let zs := updateZStats g1 lu64 om64 ⟨ds.m1, ds.s21, ds.s11, ds.w21, ds.z1⟩ eval1'
    let sn := (discStepSnap ds n).1
    sn.eval1 = eval1' ∧ sn.m1 = zs.m ∧ sn.s21 = zs.s2 ∧ sn.s11 = zs.s1 ∧
    sn.w21 = zs.w2 ∧ sn.z1 = zs.z ∧
    sn.naLiveA = (if vPrev == 100 then true else ds.naLiveA) ∧
    sn.naPredA = (if vPrev == 100 then vCur else ds.naPredA) ∧
    sn.naLiveB = (if vPrev == 100 then ds.naLiveB else true) ∧
    sn.naPredB = (if vPrev == 100 then ds.naPredB else vCur) ∧
    sn.trLiveA0 = (if vPrev == 100 && pa == 0 then true else ds.trLiveA0) ∧
    sn.trPredA0 = (if vPrev == 100 && pa == 0 then vCur else ds.trPredA0) ∧
    sn.trLiveA1 = (if vPrev == 100 && pa == 1 then true else ds.trLiveA1) ∧
    sn.trPredA1 = (if vPrev == 100 && pa == 1 then vCur else ds.trPredA1) ∧
    sn.trLiveB0 = (if vPrev != 100 then true else ds.trLiveB0) ∧
    sn.trPredB0 = (if vPrev != 100 then vCur else ds.trPredB0) := by
  intro vPrev pa vCur lu64 om64 changed naHit hitNoAct trHit trPred g1 eval1' zs sn
  have hNotDo : (!((decide (0 < n) && ds.stepIdx != 0) : Bool)) = false := by rw [hDoPrev]; rfl
  dsimp only [sn]
  unfold discStepSnap
  simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_rule2_sim_A0 (st : Or3State) (ds : Or3DiscSnap) (n : Nat)
    (hM : MatchesOr3Disc st ds) (hDoPrev : (decide (0 < n) && ds.stepIdx != 0) = true)
    (hVP : or3WitnessCurVal (n - 1) = 100) (hPA : or3WitnessAct (n - 1) = 0)
    (hVC : or3WitnessCurVal n = 100) :
    Rule2SimPost
      (updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1),
          or2Widen (or2AdmitNonneg32 or2LambdaU),
          or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU))⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩)
      (discStepSnap ds n).1 := by
  unfold Rule2SimPost
  have hNaSz : st.disc.naTag.size = naCells ∧ st.disc.naGen.size = naCells ∧
      st.disc.naPred.size = naCells :=
    ⟨hM.wf.discWf.naTagSize, hM.wf.discWf.naGenSize, hM.wf.discWf.naPredSize⟩
  have hTrSz : st.disc.trTag.size = trCells ∧ st.disc.trGen.size = trCells ∧
      st.disc.trPred.size = trCells :=
    ⟨hM.wf.discWf.trTagSize, hM.wf.discWf.trGenSize, hM.wf.discWf.trPredSize⟩
  have hLtNa240 : 240 < naCells := by decide
  have hLtTr80 : 80 < trCells := by decide
  have hNA0 := hM.naA
  have hNB0 := hM.naB
  have hTA0 := hM.trA0
  have hTA1 := hM.trA1
  have hTB0 := hM.trB0
  have h100Eq100 : ((100 : UInt64) == 100) = true := rfl
  have h100Ne100 : ((100 : UInt64) != 100) = false := rfl
  have h0Eq0 : ((0 : Nat) == 0) = true := rfl
  have h0Eq1 : ((0 : Nat) == 1) = false := rfl
  have hProj := discStepSnap_rule2_proj ds n hDoPrev
  dsimp only at hProj
  rw [hVP, hPA, hVC] at hProj
  simp only [h100Eq100, h100Ne100, h0Eq0, h0Eq1, Bool.not_false, Bool.true_or,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hProj
  obtain ⟨hSnEval, hSnM, hSnS2, hSnS1, hSnW2, hSnZ, hSnNaLA, hSnNaPA, hSnNaLB, hSnNaPB,
    hSnTrLA0, hSnTrPA0, hSnTrLA1, hSnTrPA1, hSnTrLB0, hSnTrPB0⟩ := hProj
  generalize hLu : or2Widen (or2AdmitNonneg32 or2LambdaU) = lu64 at hSnM hSnS2 hSnS1 hSnW2 hSnZ ⊢
  generalize hOm : or2Sub64 PortableTrig.one64 lu64 = om64 at hSnM hSnS2 hSnS1 hSnW2 hSnZ ⊢
  let eval1' := if ds.trLiveA0 = true then satIncU64 ds.eval1 else ds.eval1
  let g1' := if ds.trLiveA0 = true then
    or2Sub64 (if ds.trPredA0 == 100 then PortableTrig.one64 else PortableTrig.zero64)
      PortableTrig.one64
    else PortableTrig.zero64
  let zs' := updateZStats g1' lu64 om64 ⟨ds.m1, ds.s21, ds.s11, ds.w21, ds.z1⟩ eval1'
  have hR2 :
      updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1), lu64, om64⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩ =
      { trTag := setU32 st.disc.trTag 80 2106061558
        trGen := setU32 st.disc.trGen 80 1
        trPred := setU64 st.disc.trPred 80 100
        trLru := setU64 st.disc.trLru 80 st.fifo.stepIdx
        naTag := setU32 st.disc.naTag 240 2347598421
        naGen := setU32 st.disc.naGen 240 1
        naPred := setU64 st.disc.naPred 240 100
        naLru := setU64 st.disc.naLru 240 st.fifo.stepIdx
        eval1 := eval1', zs := zs', trHit := ds.trLiveA0, revDetChg := false } := by
    rw [hVP, hPA, hVC]
    unfold updateSlotRule2
    dsimp only
    rw [witness_hashes_exact.1.1, witness_hashes_exact.1.2,
      witness_hashes_exact.2.2.1.1, witness_hashes_exact.2.2.1.2]
    have hNaBase : (0 * noActSets + 60) * noActWays = 240 := rfl
    have hTrBase : (0 * ctrlSets + 40) * ctrlWays = 80 := rfl
    rw [hNaBase, hTrBase]
    rw [or3Lookup4Way_way0 _ _ _ 240 2347598421 ds.naLiveA
      (by cases hL : ds.naLiveA <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hNA0 ⊢
          · exact hNA0
          · exact ⟨hNA0.1, hNA0.2.1⟩)
      hM.naAOther.1 hM.naAOther.2.1 hM.naAOther.2.2]
    rw [lookup2WayCell_way0 _ _ _ 80 2106061558 ds.trLiveA0
      (by cases hL : ds.trLiveA0 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTA0 ⊢
          · exact hTA0
          · exact ⟨hTA0.1, hTA0.2.1⟩)
      hM.trA0Other]
    dsimp only
    simp only [Nat.add_zero, hM.eval1, hM.m1, hM.s21, hM.s11, hM.w21, hM.z1,
      h100Ne100, Bool.not_false, Bool.true_or, Bool.false_and, ↓reduceIte]
    have hPredEq : (if ds.trLiveA0 = true then
        or2Sub64 (if getU64 st.disc.trPred 80 == 100 then PortableTrig.one64 else PortableTrig.zero64)
          PortableTrig.one64
      else PortableTrig.zero64) = g1' := by
      dsimp only [g1']
      cases hT : ds.trLiveA0
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [hT, ↓reduceIte] at hTA0 ⊢; rw [hTA0.2.2]
    rw [hPredEq]
  rw [hR2, hSnEval, hSnM, hSnS2, hSnS1, hSnW2, hSnZ, hSnNaLA, hSnNaPA, hSnNaLB, hSnNaPB,
    hSnTrLA0, hSnTrPA0, hSnTrLA1, hSnTrPA1, hSnTrLB0, hSnTrPB0]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨getU32_set_self _ 240 _ (by rw [hNaSz.2.1]; exact hLtNa240),
      getU32_set_self _ 240 _ (by rw [hNaSz.1]; exact hLtNa240),
      getU64_set_self _ 240 _ (by rw [hNaSz.2.2]; exact hLtNa240)⟩
  · exact ⟨by rw [getU32_set_ne _ 240 241 _ (by decide)]; exact hM.naAOther.1,
      by rw [getU32_set_ne _ 240 242 _ (by decide)]; exact hM.naAOther.2.1,
      by rw [getU32_set_ne _ 240 243 _ (by decide)]; exact hM.naAOther.2.2⟩
  · cases hL : ds.naLiveB <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hNB0 ⊢
    · rw [getU32_set_ne _ 240 200 _ (by decide)]; exact hNB0
    · exact ⟨by rw [getU32_set_ne _ 240 200 _ (by decide)]; exact hNB0.1,
        by rw [getU32_set_ne _ 240 200 _ (by decide)]; exact hNB0.2.1,
        by rw [getU64_set_ne _ 240 200 _ (by decide)]; exact hNB0.2.2⟩
  · exact ⟨by rw [getU32_set_ne _ 240 201 _ (by decide)]; exact hM.naBOther.1,
      by rw [getU32_set_ne _ 240 202 _ (by decide)]; exact hM.naBOther.2.1,
      by rw [getU32_set_ne _ 240 203 _ (by decide)]; exact hM.naBOther.2.2⟩
  · exact ⟨getU32_set_self _ 80 _ (by rw [hTrSz.2.1]; exact hLtTr80),
      getU32_set_self _ 80 _ (by rw [hTrSz.1]; exact hLtTr80),
      getU64_set_self _ 80 _ (by rw [hTrSz.2.2]; exact hLtTr80)⟩
  · rw [getU32_set_ne _ 80 81 _ (by decide)]; exact hM.trA0Other
  · cases hL : ds.trLiveA1 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTA1 ⊢
    · rw [getU32_set_ne _ 80 62 _ (by decide)]; exact hTA1
    · exact ⟨by rw [getU32_set_ne _ 80 62 _ (by decide)]; exact hTA1.1,
        by rw [getU32_set_ne _ 80 62 _ (by decide)]; exact hTA1.2.1,
        by rw [getU64_set_ne _ 80 62 _ (by decide)]; exact hTA1.2.2⟩
  · rw [getU32_set_ne _ 80 63 _ (by decide)]; exact hM.trA1Other
  · cases hL : ds.trLiveB0 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTB0 ⊢
    · rw [getU32_set_ne _ 80 14 _ (by decide)]; exact hTB0
    · exact ⟨by rw [getU32_set_ne _ 80 14 _ (by decide)]; exact hTB0.1,
        by rw [getU32_set_ne _ 80 14 _ (by decide)]; exact hTB0.2.1,
        by rw [getU64_set_ne _ 80 14 _ (by decide)]; exact hTB0.2.2⟩
  · rw [getU32_set_ne _ 80 15 _ (by decide)]; exact hM.trB0Other

private theorem witness_rule2_sim_A1 (st : Or3State) (ds : Or3DiscSnap) (n : Nat)
    (hM : MatchesOr3Disc st ds) (hDoPrev : (decide (0 < n) && ds.stepIdx != 0) = true)
    (hVP : or3WitnessCurVal (n - 1) = 100) (hPA : or3WitnessAct (n - 1) = 1)
    (hVC : or3WitnessCurVal n = 200) :
    Rule2SimPost
      (updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1),
          or2Widen (or2AdmitNonneg32 or2LambdaU),
          or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU))⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩)
      (discStepSnap ds n).1 := by
  unfold Rule2SimPost
  have hNaSz : st.disc.naTag.size = naCells ∧ st.disc.naGen.size = naCells ∧
      st.disc.naPred.size = naCells :=
    ⟨hM.wf.discWf.naTagSize, hM.wf.discWf.naGenSize, hM.wf.discWf.naPredSize⟩
  have hTrSz : st.disc.trTag.size = trCells ∧ st.disc.trGen.size = trCells ∧
      st.disc.trPred.size = trCells :=
    ⟨hM.wf.discWf.trTagSize, hM.wf.discWf.trGenSize, hM.wf.discWf.trPredSize⟩
  have hLtNa240 : 240 < naCells := by decide
  have hLtTr62 : 62 < trCells := by decide
  have hNA0 := hM.naA
  have hNB0 := hM.naB
  have hTA0 := hM.trA0
  have hTA1 := hM.trA1
  have hTB0 := hM.trB0
  have h100Eq100 : ((100 : UInt64) == 100) = true := rfl
  have h100Ne100 : ((100 : UInt64) != 100) = false := rfl
  have h200Ne100 : ((200 : UInt64) != 100) = true := rfl
  have h1Eq0 : ((1 : Nat) == 0) = false := rfl
  have h1Eq1 : ((1 : Nat) == 1) = true := rfl
  have hProj := discStepSnap_rule2_proj ds n hDoPrev
  dsimp only at hProj
  rw [hVP, hPA, hVC] at hProj
  simp only [h100Eq100, h200Ne100, h100Ne100, h1Eq0, h1Eq1, Bool.not_true, Bool.false_or,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hProj
  obtain ⟨hSnEval, hSnM, hSnS2, hSnS1, hSnW2, hSnZ, hSnNaLA, hSnNaPA, hSnNaLB, hSnNaPB,
    hSnTrLA0, hSnTrPA0, hSnTrLA1, hSnTrPA1, hSnTrLB0, hSnTrPB0⟩ := hProj
  generalize hLu : or2Widen (or2AdmitNonneg32 or2LambdaU) = lu64 at hSnM hSnS2 hSnS1 hSnW2 hSnZ ⊢
  generalize hOm : or2Sub64 PortableTrig.one64 lu64 = om64 at hSnM hSnS2 hSnS1 hSnW2 hSnZ ⊢
  let eval1' := if ds.trLiveA1 = true then satIncU64 ds.eval1 else ds.eval1
  let g1' := if ds.trLiveA1 = true then
    or2Sub64 (if ds.trPredA1 == 200 then PortableTrig.one64 else PortableTrig.zero64)
      (if (ds.naLiveA && ds.naPredA == 200) = true then PortableTrig.one64 else PortableTrig.zero64)
    else PortableTrig.zero64
  let zs' := updateZStats g1' lu64 om64 ⟨ds.m1, ds.s21, ds.s11, ds.w21, ds.z1⟩ eval1'
  have hR2 :
      updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1), lu64, om64⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩ =
      { trTag := setU32 st.disc.trTag 62 3344392799
        trGen := setU32 st.disc.trGen 62 1
        trPred := setU64 st.disc.trPred 62 200
        trLru := setU64 st.disc.trLru 62 st.fifo.stepIdx
        naTag := setU32 st.disc.naTag 240 2347598421
        naGen := setU32 st.disc.naGen 240 1
        naPred := setU64 st.disc.naPred 240 200
        naLru := setU64 st.disc.naLru 240 st.fifo.stepIdx
        eval1 := eval1', zs := zs', trHit := ds.trLiveA1,
        revDetChg := (ds.trLiveA1 && (getU64 st.disc.trPred 62 == 200)) } := by
    rw [hVP, hPA, hVC]
    unfold updateSlotRule2
    dsimp only
    rw [witness_hashes_exact.1.1, witness_hashes_exact.1.2,
      witness_hashes_exact.2.2.2.1.1, witness_hashes_exact.2.2.2.1.2]
    have hNaBase : (0 * noActSets + 60) * noActWays = 240 := rfl
    have hTrBase : (0 * ctrlSets + 31) * ctrlWays = 62 := rfl
    rw [hNaBase, hTrBase]
    rw [or3Lookup4Way_way0 _ _ _ 240 2347598421 ds.naLiveA
      (by cases hL : ds.naLiveA <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hNA0 ⊢
          · exact hNA0
          · exact ⟨hNA0.1, hNA0.2.1⟩)
      hM.naAOther.1 hM.naAOther.2.1 hM.naAOther.2.2]
    rw [lookup2WayCell_way0 _ _ _ 62 3344392799 ds.trLiveA1
      (by cases hL : ds.trLiveA1 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTA1 ⊢
          · exact hTA1
          · exact ⟨hTA1.1, hTA1.2.1⟩)
      hM.trA1Other]
    dsimp only
    simp only [Nat.add_zero, hM.eval1, hM.m1, hM.s21, hM.s11, hM.w21, hM.z1,
      h200Ne100, Bool.not_true, Bool.false_or, Bool.true_and]
    have hPredEq : (if ds.trLiveA1 = true then
        or2Sub64 (if getU64 st.disc.trPred 62 == 200 then PortableTrig.one64 else PortableTrig.zero64)
          (if (ds.naLiveA && getU64 st.disc.naPred 240 == 200) = true
           then PortableTrig.one64 else PortableTrig.zero64)
      else PortableTrig.zero64) = g1' := by
      dsimp only [g1']
      cases hT : ds.trLiveA1
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [hT, ↓reduceIte] at hTA1 ⊢
        rw [hTA1.2.2]
        cases hN : ds.naLiveA
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · simp only [hN, ↓reduceIte] at hNA0 ⊢; rw [hNA0.2.2]
    rw [hPredEq]
  rw [hR2, hSnEval, hSnM, hSnS2, hSnS1, hSnW2, hSnZ, hSnNaLA, hSnNaPA, hSnNaLB, hSnNaPB,
    hSnTrLA0, hSnTrPA0, hSnTrLA1, hSnTrPA1, hSnTrLB0, hSnTrPB0]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨getU32_set_self _ 240 _ (by rw [hNaSz.2.1]; exact hLtNa240),
      getU32_set_self _ 240 _ (by rw [hNaSz.1]; exact hLtNa240),
      getU64_set_self _ 240 _ (by rw [hNaSz.2.2]; exact hLtNa240)⟩
  · exact ⟨by rw [getU32_set_ne _ 240 241 _ (by decide)]; exact hM.naAOther.1,
      by rw [getU32_set_ne _ 240 242 _ (by decide)]; exact hM.naAOther.2.1,
      by rw [getU32_set_ne _ 240 243 _ (by decide)]; exact hM.naAOther.2.2⟩
  · cases hL : ds.naLiveB <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hNB0 ⊢
    · rw [getU32_set_ne _ 240 200 _ (by decide)]; exact hNB0
    · exact ⟨by rw [getU32_set_ne _ 240 200 _ (by decide)]; exact hNB0.1,
        by rw [getU32_set_ne _ 240 200 _ (by decide)]; exact hNB0.2.1,
        by rw [getU64_set_ne _ 240 200 _ (by decide)]; exact hNB0.2.2⟩
  · exact ⟨by rw [getU32_set_ne _ 240 201 _ (by decide)]; exact hM.naBOther.1,
      by rw [getU32_set_ne _ 240 202 _ (by decide)]; exact hM.naBOther.2.1,
      by rw [getU32_set_ne _ 240 203 _ (by decide)]; exact hM.naBOther.2.2⟩
  · cases hL : ds.trLiveA0 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTA0 ⊢
    · rw [getU32_set_ne _ 62 80 _ (by decide)]; exact hTA0
    · exact ⟨by rw [getU32_set_ne _ 62 80 _ (by decide)]; exact hTA0.1,
        by rw [getU32_set_ne _ 62 80 _ (by decide)]; exact hTA0.2.1,
        by rw [getU64_set_ne _ 62 80 _ (by decide)]; exact hTA0.2.2⟩
  · rw [getU32_set_ne _ 62 81 _ (by decide)]; exact hM.trA0Other
  · exact ⟨getU32_set_self _ 62 _ (by rw [hTrSz.2.1]; exact hLtTr62),
      getU32_set_self _ 62 _ (by rw [hTrSz.1]; exact hLtTr62),
      getU64_set_self _ 62 _ (by rw [hTrSz.2.2]; exact hLtTr62)⟩
  · rw [getU32_set_ne _ 62 63 _ (by decide)]; exact hM.trA1Other
  · cases hL : ds.trLiveB0 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTB0 ⊢
    · rw [getU32_set_ne _ 62 14 _ (by decide)]; exact hTB0
    · exact ⟨by rw [getU32_set_ne _ 62 14 _ (by decide)]; exact hTB0.1,
        by rw [getU32_set_ne _ 62 14 _ (by decide)]; exact hTB0.2.1,
        by rw [getU64_set_ne _ 62 14 _ (by decide)]; exact hTB0.2.2⟩
  · rw [getU32_set_ne _ 62 15 _ (by decide)]; exact hM.trB0Other

private theorem witness_rule2_sim_B0 (st : Or3State) (ds : Or3DiscSnap) (n : Nat)
    (hM : MatchesOr3Disc st ds) (hDoPrev : (decide (0 < n) && ds.stepIdx != 0) = true)
    (hVP : or3WitnessCurVal (n - 1) = 200) (hPA : or3WitnessAct (n - 1) = 0)
    (hVC : or3WitnessCurVal n = 100) :
    Rule2SimPost
      (updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1),
          or2Widen (or2AdmitNonneg32 or2LambdaU),
          or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU))⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩)
      (discStepSnap ds n).1 := by
  unfold Rule2SimPost
  have hNaSz : st.disc.naTag.size = naCells ∧ st.disc.naGen.size = naCells ∧
      st.disc.naPred.size = naCells :=
    ⟨hM.wf.discWf.naTagSize, hM.wf.discWf.naGenSize, hM.wf.discWf.naPredSize⟩
  have hTrSz : st.disc.trTag.size = trCells ∧ st.disc.trGen.size = trCells ∧
      st.disc.trPred.size = trCells :=
    ⟨hM.wf.discWf.trTagSize, hM.wf.discWf.trGenSize, hM.wf.discWf.trPredSize⟩
  have hLtNa200 : 200 < naCells := by decide
  have hLtTr14 : 14 < trCells := by decide
  have hNA0 := hM.naA
  have hNB0 := hM.naB
  have hTA0 := hM.trA0
  have hTA1 := hM.trA1
  have hTB0 := hM.trB0
  have h200Eq100 : ((200 : UInt64) == 100) = false := rfl
  have h200Ne100 : ((200 : UInt64) != 100) = true := rfl
  have h100Ne200 : ((100 : UInt64) != 200) = true := rfl
  have h0Eq0 : ((0 : Nat) == 0) = true := rfl
  have h0Eq1 : ((0 : Nat) == 1) = false := rfl
  have hProj := discStepSnap_rule2_proj ds n hDoPrev
  dsimp only at hProj
  rw [hVP, hPA, hVC] at hProj
  simp only [h200Eq100, h100Ne200, h200Ne100, h0Eq0, h0Eq1, Bool.not_true, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hProj
  obtain ⟨hSnEval, hSnM, hSnS2, hSnS1, hSnW2, hSnZ, hSnNaLA, hSnNaPA, hSnNaLB, hSnNaPB,
    hSnTrLA0, hSnTrPA0, hSnTrLA1, hSnTrPA1, hSnTrLB0, hSnTrPB0⟩ := hProj
  generalize hLu : or2Widen (or2AdmitNonneg32 or2LambdaU) = lu64 at hSnM hSnS2 hSnS1 hSnW2 hSnZ ⊢
  generalize hOm : or2Sub64 PortableTrig.one64 lu64 = om64 at hSnM hSnS2 hSnS1 hSnW2 hSnZ ⊢
  let eval1' := if ds.trLiveB0 = true then satIncU64 ds.eval1 else ds.eval1
  let g1' := if ds.trLiveB0 = true then
    or2Sub64 (if ds.trPredB0 == 100 then PortableTrig.one64 else PortableTrig.zero64)
      (if (ds.naLiveB && ds.naPredB == 100) = true then PortableTrig.one64 else PortableTrig.zero64)
    else PortableTrig.zero64
  let zs' := updateZStats g1' lu64 om64 ⟨ds.m1, ds.s21, ds.s11, ds.w21, ds.z1⟩ eval1'
  have hR2 :
      updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1), lu64, om64⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩ =
      { trTag := setU32 st.disc.trTag 14 2315029218
        trGen := setU32 st.disc.trGen 14 1
        trPred := setU64 st.disc.trPred 14 100
        trLru := setU64 st.disc.trLru 14 st.fifo.stepIdx
        naTag := setU32 st.disc.naTag 200 4120038537
        naGen := setU32 st.disc.naGen 200 1
        naPred := setU64 st.disc.naPred 200 100
        naLru := setU64 st.disc.naLru 200 st.fifo.stepIdx
        eval1 := eval1', zs := zs', trHit := ds.trLiveB0,
        revDetChg := (ds.trLiveB0 && (getU64 st.disc.trPred 14 == 100)) } := by
    rw [hVP, hPA, hVC]
    unfold updateSlotRule2
    dsimp only
    rw [witness_hashes_exact.2.1.1, witness_hashes_exact.2.1.2,
      witness_hashes_exact.2.2.2.2.1.1, witness_hashes_exact.2.2.2.2.1.2]
    have hNaBase : (0 * noActSets + 50) * noActWays = 200 := rfl
    have hTrBase : (0 * ctrlSets + 7) * ctrlWays = 14 := rfl
    rw [hNaBase, hTrBase]
    rw [or3Lookup4Way_way0 _ _ _ 200 4120038537 ds.naLiveB
      (by cases hL : ds.naLiveB <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hNB0 ⊢
          · exact hNB0
          · exact ⟨hNB0.1, hNB0.2.1⟩)
      hM.naBOther.1 hM.naBOther.2.1 hM.naBOther.2.2]
    rw [lookup2WayCell_way0 _ _ _ 14 2315029218 ds.trLiveB0
      (by cases hL : ds.trLiveB0 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTB0 ⊢
          · exact hTB0
          · exact ⟨hTB0.1, hTB0.2.1⟩)
      hM.trB0Other]
    dsimp only
    simp only [Nat.add_zero, hM.eval1, hM.m1, hM.s21, hM.s11, hM.w21, hM.z1,
      h100Ne200, Bool.not_true, Bool.false_or, Bool.true_and]
    have hPredEq : (if ds.trLiveB0 = true then
        or2Sub64 (if getU64 st.disc.trPred 14 == 100 then PortableTrig.one64 else PortableTrig.zero64)
          (if (ds.naLiveB && getU64 st.disc.naPred 200 == 100) = true
           then PortableTrig.one64 else PortableTrig.zero64)
      else PortableTrig.zero64) = g1' := by
      dsimp only [g1']
      cases hT : ds.trLiveB0
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [hT, ↓reduceIte] at hTB0 ⊢
        rw [hTB0.2.2]
        cases hN : ds.naLiveB
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · simp only [hN, ↓reduceIte] at hNB0 ⊢; rw [hNB0.2.2]
    rw [hPredEq]
  rw [hR2, hSnEval, hSnM, hSnS2, hSnS1, hSnW2, hSnZ, hSnNaLA, hSnNaPA, hSnNaLB, hSnNaPB,
    hSnTrLA0, hSnTrPA0, hSnTrLA1, hSnTrPA1, hSnTrLB0, hSnTrPB0]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hL : ds.naLiveA <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hNA0 ⊢
    · rw [getU32_set_ne _ 200 240 _ (by decide)]; exact hNA0
    · exact ⟨by rw [getU32_set_ne _ 200 240 _ (by decide)]; exact hNA0.1,
        by rw [getU32_set_ne _ 200 240 _ (by decide)]; exact hNA0.2.1,
        by rw [getU64_set_ne _ 200 240 _ (by decide)]; exact hNA0.2.2⟩
  · exact ⟨by rw [getU32_set_ne _ 200 241 _ (by decide)]; exact hM.naAOther.1,
      by rw [getU32_set_ne _ 200 242 _ (by decide)]; exact hM.naAOther.2.1,
      by rw [getU32_set_ne _ 200 243 _ (by decide)]; exact hM.naAOther.2.2⟩
  · exact ⟨getU32_set_self _ 200 _ (by rw [hNaSz.2.1]; exact hLtNa200),
      getU32_set_self _ 200 _ (by rw [hNaSz.1]; exact hLtNa200),
      getU64_set_self _ 200 _ (by rw [hNaSz.2.2]; exact hLtNa200)⟩
  · exact ⟨by rw [getU32_set_ne _ 200 201 _ (by decide)]; exact hM.naBOther.1,
      by rw [getU32_set_ne _ 200 202 _ (by decide)]; exact hM.naBOther.2.1,
      by rw [getU32_set_ne _ 200 203 _ (by decide)]; exact hM.naBOther.2.2⟩
  · cases hL : ds.trLiveA0 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTA0 ⊢
    · rw [getU32_set_ne _ 14 80 _ (by decide)]; exact hTA0
    · exact ⟨by rw [getU32_set_ne _ 14 80 _ (by decide)]; exact hTA0.1,
        by rw [getU32_set_ne _ 14 80 _ (by decide)]; exact hTA0.2.1,
        by rw [getU64_set_ne _ 14 80 _ (by decide)]; exact hTA0.2.2⟩
  · rw [getU32_set_ne _ 14 81 _ (by decide)]; exact hM.trA0Other
  · cases hL : ds.trLiveA1 <;> simp only [hL, ↓reduceIte, Bool.false_eq_true] at hTA1 ⊢
    · rw [getU32_set_ne _ 14 62 _ (by decide)]; exact hTA1
    · exact ⟨by rw [getU32_set_ne _ 14 62 _ (by decide)]; exact hTA1.1,
        by rw [getU32_set_ne _ 14 62 _ (by decide)]; exact hTA1.2.1,
        by rw [getU64_set_ne _ 14 62 _ (by decide)]; exact hTA1.2.2⟩
  · rw [getU32_set_ne _ 14 63 _ (by decide)]; exact hM.trA1Other
  · exact ⟨getU32_set_self _ 14 _ (by rw [hTrSz.2.1]; exact hLtTr14),
      getU32_set_self _ 14 _ (by rw [hTrSz.1]; exact hLtTr14),
      getU64_set_self _ 14 _ (by rw [hTrSz.2.2]; exact hLtTr14)⟩
  · rw [getU32_set_ne _ 14 15 _ (by decide)]; exact hM.trB0Other

private theorem witness_rule2_sim (st : Or3State) (ds : Or3DiscSnap) (n : Nat)
    (hM : MatchesOr3Disc st ds)
    (hDoPrev : (decide (0 < n) && ds.stepIdx != 0) = true) :
    Rule2SimPost
      (updateSlotRule2
        ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
          st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1),
          or2Widen (or2AdmitNonneg32 or2LambdaU),
          or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU))⟩
        (getCtrlChan st.disc.ctrl 0)
        ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
          st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩)
      (discStepSnap ds n).1 := by
  have hCases :
      (or3WitnessCurVal (n - 1) = 100 ∧ or3WitnessAct (n - 1) = 0 ∧
        or3WitnessCurVal n = 100) ∨
      (or3WitnessCurVal (n - 1) = 100 ∧ or3WitnessAct (n - 1) = 1 ∧
        or3WitnessCurVal n = 200) ∨
      (or3WitnessCurVal (n - 1) = 200 ∧ or3WitnessAct (n - 1) = 0 ∧
        or3WitnessCurVal n = 100) := by
    have hPos : 0 < n := of_decide_eq_true (Bool.and_eq_true_iff.mp hDoPrev).1
    unfold or3WitnessCurVal or3WitnessAct
    have hMod : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hMod with h0 | h1 | h2
    · left; refine ⟨by simp [h0], by simp [h0], ?_⟩
      have : n % 3 = 1 := by omega
      simp [this]
    · right; left; refine ⟨by simp [h1], by simp [h1], ?_⟩
      have : n % 3 = 2 := by omega
      simp [this]
    · right; right; refine ⟨by simp [h2], by simp [h2], ?_⟩
      have : n % 3 = 0 := by omega
      simp [this]
  rcases hCases with ⟨hVP, hPA, hVC⟩ | ⟨hVP, hPA, hVC⟩ | ⟨hVP, hPA, hVC⟩
  · exact witness_rule2_sim_A0 st ds n hM hDoPrev hVP hPA hVC
  · exact witness_rule2_sim_A1 st ds n hM hDoPrev hVP hPA hVC
  · exact witness_rule2_sim_B0 st ds n hM hDoPrev hVP hPA hVC

private theorem witness_updateStateChannels_sim (st : Or3State) (ds : Or3DiscSnap) (n : Nat)
    (hM : MatchesOr3Disc st ds)
    (hDoPrev : (decide (0 < n) && ds.stepIdx != 0) = true)
    (hPerNext : (discStepSnap ds n).1.persistent = false) :
    let cfg := Or3Config.forWire or3WitnessWire
    let prevToks := #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))]
    let curToks := #[Or2PrevTok.mk 0 (or3WitnessCurVal n)]
    let out := (updateStateChannelsCosted cfg or3WitnessChan.chans or3WitnessChan.nChans
      prevToks curToks st.fifo.stepIdx (or3WitnessAct (n - 1)) st.disc).val
    let snapOut := discStepSnap ds n
    out.2 = snapOut.2 ∧
    (getCtrlChan out.1.ctrl 0).gen = 1 ∧
    (getCtrlChan out.1.ctrl 0).staySeen = snapOut.1.staySeen ∧
    (getCtrlChan out.1.ctrl 0).stayM = snapOut.1.stayM ∧
    (getCtrlChan out.1.ctrl 0).stayS1 = snapOut.1.stayS1 ∧
    (getCtrlChan out.1.ctrl 0).persistent = snapOut.1.persistent ∧
    (getCtrlChan out.1.ctrl 0).eval1 = snapOut.1.eval1 ∧
    (getCtrlChan out.1.ctrl 0).m1 = snapOut.1.m1 ∧
    (getCtrlChan out.1.ctrl 0).s21 = snapOut.1.s21 ∧
    (getCtrlChan out.1.ctrl 0).s11 = snapOut.1.s11 ∧
    (getCtrlChan out.1.ctrl 0).w21 = snapOut.1.w21 ∧
    (getCtrlChan out.1.ctrl 0).z1 = snapOut.1.z1 ∧
    (getCtrlChan out.1.ctrl 0).fastCtrl = snapOut.1.fastCtrl ∧
    (getCtrlChan out.1.ctrl 0).inState = snapOut.1.inState ∧
    out.1.ctrlChans = (if snapOut.1.inState then #[0] else #[]) ∧
    out.1.activeSetHash = snapOut.1.activeSetHash ∧
    (if snapOut.1.naLiveA then
       getU32 out.1.naGen 240 = 1 ∧ getU32 out.1.naTag 240 = 2347598421 ∧
       getU64 out.1.naPred 240 = snapOut.1.naPredA
     else getU32 out.1.naGen 240 = 0) ∧
    (getU32 out.1.naGen 241 = 0 ∧ getU32 out.1.naGen 242 = 0 ∧
     getU32 out.1.naGen 243 = 0) ∧
    (if snapOut.1.naLiveB then
       getU32 out.1.naGen 200 = 1 ∧ getU32 out.1.naTag 200 = 4120038537 ∧
       getU64 out.1.naPred 200 = snapOut.1.naPredB
     else getU32 out.1.naGen 200 = 0) ∧
    (getU32 out.1.naGen 201 = 0 ∧ getU32 out.1.naGen 202 = 0 ∧
     getU32 out.1.naGen 203 = 0) ∧
    (if snapOut.1.trLiveA0 then
       getU32 out.1.trGen 80 = 1 ∧ getU32 out.1.trTag 80 = 2106061558 ∧
       getU64 out.1.trPred 80 = snapOut.1.trPredA0
     else getU32 out.1.trGen 80 = 0) ∧
    getU32 out.1.trGen 81 = 0 ∧
    (if snapOut.1.trLiveA1 then
       getU32 out.1.trGen 62 = 1 ∧ getU32 out.1.trTag 62 = 3344392799 ∧
       getU64 out.1.trPred 62 = snapOut.1.trPredA1
     else getU32 out.1.trGen 62 = 0) ∧
    getU32 out.1.trGen 63 = 0 ∧
    (if snapOut.1.trLiveB0 then
       getU32 out.1.trGen 14 = 1 ∧ getU32 out.1.trTag 14 = 2315029218 ∧
       getU64 out.1.trPred 14 = snapOut.1.trPredB0
     else getU32 out.1.trGen 14 = 0) ∧
    getU32 out.1.trGen 15 = 0 ∧
    out.1.everOverflowed = false := by
  dsimp only
  have hPaLt : or3WitnessAct (n - 1) < 2 := by unfold or3WitnessAct; split <;> decide
  unfold updateStateChannelsCosted
  rw [CostedWith.ite_val]
  have hSkipOuter : ((#[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] : Array Or2PrevTok).isEmpty ||
      (#[Or2PrevTok.mk 0 (or3WitnessCurVal n)] : Array Or2PrevTok).isEmpty ||
      decide ((Or3Config.forWire or3WitnessWire).actCount ≤ or3WitnessAct (n - 1))) = false := by
    have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
    rw [hAct2]
    have hF : decide (2 ≤ or3WitnessAct (n - 1)) = false := decide_eq_false (by omega)
    rw [hF]; rfl
  simp only [hSkipOuter, Bool.false_eq_true, ↓reduceIte, or3Bind_val]
  have hBuild : (buildPrevTokScratchCosted #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))]).val =
      { prevPresent := setBool (Array.replicate cMax false) 0 true
        prevTokVal := setU64 (Array.replicate cMax 0) 0 (or3WitnessCurVal (n - 1)) } := by
    unfold buildPrevTokScratchCosted
    simp only [or3Bind_val, or3ReplicateArrayCosted_val]
    rw [or3FoldNatCosted_of_eq_one
      (#[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] : Array Or2PrevTok).size rfl,
      CostedWith.op_val]
    rfl
  rw [hBuild, or3FoldNatCosted_of_eq_one
    (#[Or2PrevTok.mk 0 (or3WitnessCurVal n)] : Array Or2PrevTok).size rfl]
  have hGetCur0 : getTok #[Or2PrevTok.mk 0 (or3WitnessCurVal n)] 0 =
      Or2PrevTok.mk 0 (or3WitnessCurVal n) := rfl
  rw [hGetCur0]
  unfold updateOneStateChanCosted
  have hPres0 : getBool (setBool (Array.replicate cMax false) 0 true) 0 = true :=
    getBool_set_self _ 0 true (by rw [Array.size_replicate]; decide)
  have hVal0 : getU64 (setU64 (Array.replicate cMax 0) 0 (or3WitnessCurVal (n - 1))) 0 =
      or3WitnessCurVal (n - 1) :=
    getU64_set_self _ 0 _ (by rw [Array.size_replicate]; decide)
  rw [CostedWith.ite_val]
  have hSkipOne : (decide (cMax ≤ (0 : UInt16).toNat) ||
      decide ((Or3Config.forWire or3WitnessWire).actCount ≤ or3WitnessAct (n - 1)) ||
      !getBool (setBool (Array.replicate cMax false) 0 true) (0 : UInt16).toNat ||
      !(getChan or3WitnessChan.chans (0 : UInt16).toNat).valid ||
      (getChan or3WitnessChan.chans (0 : UInt16).toNat).gen == 0) = false := by
    have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
    have hPaF : decide (2 ≤ or3WitnessAct (n - 1)) = false := decide_eq_false (by omega)
    change (decide (cMax ≤ 0) ||
      decide ((Or3Config.forWire or3WitnessWire).actCount ≤ or3WitnessAct (n - 1)) ||
      !getBool (setBool (Array.replicate cMax false) 0 true) 0 ||
      !(getChan or3WitnessChan.chans 0).valid || (getChan or3WitnessChan.chans 0).gen == 0) = false
    rw [hAct2, hPaF, hPres0, witness_chan0]; decide
  simp only [hSkipOne, Bool.false_eq_true, ↓reduceIte]
  have hSlot0 : (0 : UInt16).toNat = 0 := rfl
  rw [hSlot0, hVal0, witness_chan0]
  have hNoReset : ((getCtrlChan st.disc.ctrl 0).gen != or3WitnessChanInfo.gen) = false := by
    rw [hM.gen0]; rfl
  simp only [or3Bind_val, CostedWith.ite_val, hNoReset, Bool.false_eq_true, ↓reduceIte,
    CostedWith.op_val]
  unfold rebuildCtrlChansCosted
  rw [or3Bind_val, CostedWith.op_val]
  have hNBound : min cMax or3WitnessChan.nChans.toNat = 1 := by decide
  have hTests4 : 2 * max 2 (min cMax or3WitnessChan.nChans.toNat) = 4 := by
    rw [hNBound]; decide
  rw [hTests4, witness_hashes_exact.2.2.2.2.2.2.2.2.2.2, hNBound, or3FoldNatCosted_one,
    witness_chan0]
  have hCtrl0Lt : 0 < st.disc.ctrl.size := by rw [hM.wf.discWf.ctrlSize]; decide
  dsimp only
  rw [getCtrlChan_set_self _ 0 _ hCtrl0Lt]
  have hValidT : (!or3WitnessChanInfo.valid || or3WitnessChanInfo.gen == 0) = false := rfl
  simp only [CostedWith.ite_val, hValidT, hNoReset, hM.everOverflowed,
    Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
  rw [getCtrlChan_set_self _ 0 _ (by rw [setCtrlChan_size]; exact hCtrl0Lt)]
  have hLamEq : (Or3Config.forWire or3WitnessWire).lambdaU = or2LambdaU := rfl
  have hGen1 : or3WitnessChanInfo.gen = 1 := rfl
  rw [hLamEq, hGen1]
  have hRule2Eq := witness_rule2_sim st ds n hM hDoPrev
  unfold Rule2SimPost at hRule2Eq
  generalize updateSlotRule2
    ⟨0, or3WitnessAct (n - 1), 1, or3WitnessCurVal (n - 1), or3WitnessCurVal n,
      st.fifo.stepIdx, or3WitnessCurVal n != or3WitnessCurVal (n - 1),
      or2Widen (or2AdmitNonneg32 or2LambdaU),
      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU))⟩
    (getCtrlChan st.disc.ctrl 0)
    ⟨st.disc.trTag, st.disc.trGen, st.disc.trPred, st.disc.trLru,
      st.disc.naTag, st.disc.naGen, st.disc.naPred, st.disc.naLru⟩ = r2 at hRule2Eq ⊢
  generalize (if (or3WitnessCurVal n != or3WitnessCurVal (n - 1)) = true then
    (updateSlotEvtCosted (Or3Config.forWire or3WitnessWire).actCount 0
      (or3WitnessAct (n - 1)) 1
      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU)))
      (getCtrlChan st.disc.ctrl 0).evalEvt (getCtrlChan st.disc.ctrl 0).evtL
      (EvtArrays.mk st.disc.evtO st.disc.evtE st.disc.evtGen) st.disc.prevPolicyPi).val
    else
      { evtO := st.disc.evtO, evtE := st.disc.evtE, evtGen := st.disc.evtGen,
        evalEvt := (getCtrlChan st.disc.ctrl 0).evalEvt,
        evtL := (getCtrlChan st.disc.ctrl 0).evtL }) = evOut
  have hNotDo : (!((decide (0 < n) && ds.stepIdx != 0) : Bool)) = false := by
    rw [hDoPrev]; rfl
  have hStaySeenEq : satIncU64 (getCtrlChan st.disc.ctrl 0).staySeen = (discStepSnap ds n).1.staySeen := by
    rw [hM.staySeen]; unfold discStepSnap; simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  have hStayMEq : or2AdmitNonneg64 (or2Add64
      (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU)))
        (getCtrlChan st.disc.ctrl 0).stayM)
      (or2Mul64 (or2Widen (or2AdmitNonneg32 or2LambdaU))
        (if or3WitnessCurVal n != or3WitnessCurVal (n - 1) then PortableTrig.zero64 else PortableTrig.one64))) =
      (discStepSnap ds n).1.stayM := by
    rw [hM.stayM]; unfold discStepSnap; simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  have hStayS1Eq : or2AdmitNonneg64 (or2Add64
      (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 or2LambdaU)))
        (getCtrlChan st.disc.ctrl 0).stayS1)
      (or2Widen (or2AdmitNonneg32 or2LambdaU))) =
      (discStepSnap ds n).1.stayS1 := by
    rw [hM.stayS1]; unfold discStepSnap; simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  rw [hStaySeenEq, hStayMEq, hStayS1Eq]
  have hFlagsEq :
      let c2 := updateCtrlChanFlags
        { getCtrlChan st.disc.ctrl 0 with
          staySeen := (discStepSnap ds n).1.staySeen
          stayM := (discStepSnap ds n).1.stayM
          stayS1 := (discStepSnap ds n).1.stayS1
          evalEvt := evOut.evalEvt
          evtL := evOut.evtL
          eval1 := r2.eval1
          m1 := r2.zs.m
          s21 := r2.zs.s2
          s11 := r2.zs.s1
          w21 := r2.zs.w2
          z1 := r2.zs.z }
        witnessTau4 (or2Mul64 witnessTau4 witnessTau4)
        (or2Mul64 (or2Widen or3ItoKappa) witnessTau4) (or2Widen or3DetThresh) (or2Widen or3EvtEps)
      let sn := (discStepSnap ds n).1
      c2.gen = 1 ∧ c2.staySeen = sn.staySeen ∧ c2.stayM = sn.stayM ∧ c2.stayS1 = sn.stayS1 ∧
      c2.persistent = sn.persistent ∧ c2.eval1 = sn.eval1 ∧ c2.m1 = sn.m1 ∧
      c2.s21 = sn.s21 ∧ c2.s11 = sn.s11 ∧ c2.w21 = sn.w21 ∧ c2.z1 = sn.z1 ∧
      c2.fastCtrl = sn.fastCtrl ∧ c2.inState = sn.inState := by
    dsimp only
    unfold updateCtrlChanFlags
    dsimp (config := { zetaHave := true }) only
    have hPerEq :
        (if or3MinEvalSeen ≤ (discStepSnap ds n).1.staySeen.toNat &&
            or3S1Min64.less (discStepSnap ds n).1.stayS1 then
          if !(getCtrlChan st.disc.ctrl 0).persistent then
            (or2Widen or3DetThresh).less (or2Div64 (discStepSnap ds n).1.stayM (discStepSnap ds n).1.stayS1)
          else
            (or2Widen or3EvtEps).less (or2Div64 (discStepSnap ds n).1.stayM (discStepSnap ds n).1.stayS1)
        else (getCtrlChan st.disc.ctrl 0).persistent) = (discStepSnap ds n).1.persistent := by
      rw [hM.persistent]; unfold discStepSnap; simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
    have hPerFalse := hPerEq.trans hPerNext
    have hFastEq :
        (if !(getCtrlChan st.disc.ctrl 0).fastCtrl then
          decide (or3MinEvalSeen ≤ (discStepSnap ds n).1.eval1.toNat) &&
            witnessTau4.less (discStepSnap ds n).1.z1
        else
          decide (or3MinEvalSeen ≤ (discStepSnap ds n).1.eval1.toNat) &&
            (or2Mul64 (or2Widen or3ItoKappa) witnessTau4).less (discStepSnap ds n).1.z1) =
        (discStepSnap ds n).1.fastCtrl := by
      rw [hM.fastCtrl]; unfold discStepSnap; simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hM.gen0, rfl, rfl, rfl, hPerEq, hRule2Eq.1, hRule2Eq.2.1, hRule2Eq.2.2.1,
      hRule2Eq.2.2.2.1, hRule2Eq.2.2.2.2.1, hRule2Eq.2.2.2.2.2.1, ?_, ?_⟩
    · rw [hRule2Eq.1, hRule2Eq.2.2.2.2.2.1]; exact hFastEq
    · rw [hPerFalse, Bool.false_and, Bool.false_or, hRule2Eq.1, hRule2Eq.2.2.2.2.2.1, hFastEq]
      unfold discStepSnap; simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  dsimp only at hFlagsEq
  have hHashEq :
      ((if (discStepSnap ds n).1.inState = true then 0 ^^^ ctrlChanHashPart 1 else 0) : UInt64) =
      (discStepSnap ds n).1.activeSetHash := by
    rw [witness_hashes_exact.2.2.2.2.2.1]
    have hXor0 : (0 : UInt64) ^^^ witnessActiveHash = witnessActiveHash := by decide
    rw [hXor0]
    unfold discStepSnap
    simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  have hArr : ∀ b : Bool,
      (if b = true then (Array.mkEmpty 1).push (Nat.toUInt16 0) else Array.mkEmpty 1) =
      if b = true then #[0] else #[] := fun b => by cases b <;> rfl
  have hChId1 : or3WitnessChanInfo.chId = 1 := rfl
  rw [hChId1]
  refine ⟨?_, hFlagsEq.1, hFlagsEq.2.1, hFlagsEq.2.2.1, hFlagsEq.2.2.2.1, hFlagsEq.2.2.2.2.1,
    hFlagsEq.2.2.2.2.2.1, hFlagsEq.2.2.2.2.2.2.1, hFlagsEq.2.2.2.2.2.2.2.1,
    hFlagsEq.2.2.2.2.2.2.2.2.1, hFlagsEq.2.2.2.2.2.2.2.2.2.1, hFlagsEq.2.2.2.2.2.2.2.2.2.2.1,
    hFlagsEq.2.2.2.2.2.2.2.2.2.2.2.1, hFlagsEq.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_,
    hRule2Eq.2.2.2.2.2.2.1, hRule2Eq.2.2.2.2.2.2.2.1, hRule2Eq.2.2.2.2.2.2.2.2.1,
    hRule2Eq.2.2.2.2.2.2.2.2.2.1, hRule2Eq.2.2.2.2.2.2.2.2.2.2.1,
    hRule2Eq.2.2.2.2.2.2.2.2.2.2.2.1, hRule2Eq.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hRule2Eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRule2Eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hRule2Eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, trivial⟩
  · rw [hFlagsEq.2.2.2.2.2.2.2.2.2.2.2.2, hHashEq, hM.activeHash]
    unfold discStepSnap
    simp only [hNotDo, Bool.false_eq_true, ↓reduceIte]
  · rw [hFlagsEq.2.2.2.2.2.2.2.2.2.2.2.2]; exact hArr _
  · rw [hFlagsEq.2.2.2.2.2.2.2.2.2.2.2.2]; exact hHashEq

private theorem witness_resetGraph_noEvict (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (hNE : WitnessNoEvict nodes)
    (hKSz : nodes.nodeKey.size = nStatesFor 2) :
    let rn := (resetGraphCosted (Or3Config.forWire or3WitnessWire) nodes edges fifo).val.nodes
    WitnessNoEvict rn ∧ rn.graphGen ≠ 0 ∧ rn.nodeKey.size = nStatesFor 2 := by
  dsimp only
  unfold resetGraphCosted
  rw [or3Bind_val, CostedWith.ite_val]
  split
  · simp only [or3Bind_val, CostedWith.op_val, or3ReplicateArrayCosted_val]
    have hZ : ∀ i, getU32 (Array.replicate (Or3Config.forWire or3WitnessWire).nStates (0 : UInt32)) i = 0 :=
      fun i => getU32_replicate_zero _ i
    exact ⟨⟨rfl, Or.inl (hZ 1824), ⟨hZ 1825, hZ 1826, hZ 1827⟩,
      Or.inl (hZ 208), ⟨hZ 209, hZ 210, hZ 211⟩⟩, by decide, hKSz⟩
  · rename_i hNeMax
    rw [CostedWith.op_val]
    refine ⟨⟨rfl, hNE.2.1, hNE.2.2.1, hNE.2.2.2.1, hNE.2.2.2.2⟩, ?_, hKSz⟩
    dsimp only
    intro h0
    apply hNeMax
    apply beq_iff_eq.mpr
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt
      (or3FoldNatCosted (Or3Config.forWire or3WitnessWire).nStates
        (ResetScanAcc.mk nodes.graphGen nodes.nodeInQ)
        (fun acc i =>
          let g := getU32 nodes.nodeGen i
          let maxG' := if acc.maxG < g then g else acc.maxG
          CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 })).val.maxG
    have hAdd : ((or3FoldNatCosted (Or3Config.forWire or3WitnessWire).nStates
        (ResetScanAcc.mk nodes.graphGen nodes.nodeInQ)
        (fun acc i =>
          let g := getU32 nodes.nodeGen i
          let maxG' := if acc.maxG < g then g else acc.maxG
          CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 })).val.maxG.toNat + 1) % 2 ^ 32 = 0 :=
      congrArg UInt32.toNat h0
    change _ = 4294967295
    omega

private theorem witness_findOrAlloc_noEvict (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (stepIdx key : UInt64)
    (hGNe : nodes.graphGen ≠ 0)
    (hKSz : nodes.nodeKey.size = nStatesFor 2)
    (hNE : WitnessNoEvict nodes)
    (hKey : key = witnessKeyA ∨ key = witnessKeyB) :
    WitnessNoEvict (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
      nodes edges stepIdx key).val.nodes := by
  have hNotLe0 : ¬ (nodes.graphGen ≤ (0 : UInt32)) := by
    intro hLe
    have hNat : nodes.graphGen.toNat ≤ (0 : UInt32).toNat := hLe
    have hEq0 : nodes.graphGen = 0 := UInt32.toNat_inj.mp (by simp at hNat ⊢; omega)
    exact hGNe hEq0
  unfold findOrAllocNodeCosted
  rcases hKey with rfl | rfl
  · have hBase : (witnessKeyA &&& (max 1 (Or3Config.forWire or3WitnessWire).nSets - 1).toUInt64).toNat %
        max 1 (Or3Config.forWire or3WitnessWire).nSets * nWays = 1824 :=
      witness_hashes_exact.2.2.2.2.2.2.2.2.1
    dsimp only
    rw [hBase]
    by_cases hGLe : nodes.graphGen ≤ getU32 nodes.nodeGen 1824
    · have hNe0 : getU32 nodes.nodeGen 1824 ≠ 0 := fun h0 => hNotLe0 (h0 ▸ hGLe)
      have hK1824 : getU64 nodes.nodeKey 1824 = witnessKeyA :=
        hNE.2.1.resolve_left hNe0
      have hScanHit : (scanNodeWays nodes 1824 witnessKeyA).hit = true := by
        unfold scanNodeWays
        simp only [Bool.false_eq_true, Nat.add_zero, hGLe, hK1824, beq_self_eq_true, ↓reduceIte]
      rw [CostedWith.ite_val, hScanHit]
      simp only [↓reduceIte, CostedWith.op_val]
      exact hNE
    · have hScan : scanNodeWays nodes 1824 witnessKeyA = ⟨false, 0, true, 0, 0, or2U64Max⟩ := by
        unfold scanNodeWays
        simp only [Bool.false_eq_true, Nat.add_zero, show (1824 : Nat) + 1 = 1825 from rfl,
          show (1824 : Nat) + 2 = 1826 from rfl, show (1824 : Nat) + 3 = 1827 from rfl,
          hNE.2.2.1.1, hNE.2.2.1.2.1, hNE.2.2.1.2.2,
          hGLe, hNotLe0, ↓reduceIte, Bool.not_false, Bool.not_true]
      rw [hScan, CostedWith.ite_val]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, or3Bind_val, CostedWith.op_val]
      exact ⟨hNE.1,
        Or.inr (getU64_set_self _ 1824 _ (by rw [hKSz]; decide)),
        ⟨by rw [getU32_set_ne _ 1824 1825 _ (by decide)]; exact hNE.2.2.1.1,
         by rw [getU32_set_ne _ 1824 1826 _ (by decide)]; exact hNE.2.2.1.2.1,
         by rw [getU32_set_ne _ 1824 1827 _ (by decide)]; exact hNE.2.2.1.2.2⟩,
        (by rcases hNE.2.2.2.1 with h0 | hK
            · exact Or.inl (by rw [getU32_set_ne _ 1824 208 _ (by decide)]; exact h0)
            · exact Or.inr (by rw [getU64_set_ne _ 1824 208 _ (by decide)]; exact hK)),
        ⟨by rw [getU32_set_ne _ 1824 209 _ (by decide)]; exact hNE.2.2.2.2.1,
         by rw [getU32_set_ne _ 1824 210 _ (by decide)]; exact hNE.2.2.2.2.2.1,
         by rw [getU32_set_ne _ 1824 211 _ (by decide)]; exact hNE.2.2.2.2.2.2⟩⟩
  · have hBase : (witnessKeyB &&& (max 1 (Or3Config.forWire or3WitnessWire).nSets - 1).toUInt64).toNat %
        max 1 (Or3Config.forWire or3WitnessWire).nSets * nWays = 208 :=
      witness_hashes_exact.2.2.2.2.2.2.2.2.2.1
    dsimp only
    rw [hBase]
    by_cases hGLe : nodes.graphGen ≤ getU32 nodes.nodeGen 208
    · have hNe0 : getU32 nodes.nodeGen 208 ≠ 0 := fun h0 => hNotLe0 (h0 ▸ hGLe)
      have hK208 : getU64 nodes.nodeKey 208 = witnessKeyB :=
        hNE.2.2.2.1.resolve_left hNe0
      have hScanHit : (scanNodeWays nodes 208 witnessKeyB).hit = true := by
        unfold scanNodeWays
        simp only [Bool.false_eq_true, Nat.add_zero, hGLe, hK208, beq_self_eq_true, ↓reduceIte]
      rw [CostedWith.ite_val, hScanHit]
      simp only [↓reduceIte, CostedWith.op_val]
      exact hNE
    · have hScan : scanNodeWays nodes 208 witnessKeyB = ⟨false, 0, true, 0, 0, or2U64Max⟩ := by
        unfold scanNodeWays
        simp only [Bool.false_eq_true, Nat.add_zero, show (208 : Nat) + 1 = 209 from rfl,
          show (208 : Nat) + 2 = 210 from rfl, show (208 : Nat) + 3 = 211 from rfl,
          hNE.2.2.2.2.1, hNE.2.2.2.2.2.1, hNE.2.2.2.2.2.2,
          hGLe, hNotLe0, ↓reduceIte, Bool.not_false, Bool.not_true]
      rw [hScan, CostedWith.ite_val]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, or3Bind_val, CostedWith.op_val]
      exact ⟨hNE.1,
        (by rcases hNE.2.1 with h0 | hK
            · exact Or.inl (by rw [getU32_set_ne _ 208 1824 _ (by decide)]; exact h0)
            · exact Or.inr (by rw [getU64_set_ne _ 208 1824 _ (by decide)]; exact hK)),
        ⟨by rw [getU32_set_ne _ 208 1825 _ (by decide)]; exact hNE.2.2.1.1,
         by rw [getU32_set_ne _ 208 1826 _ (by decide)]; exact hNE.2.2.1.2.1,
         by rw [getU32_set_ne _ 208 1827 _ (by decide)]; exact hNE.2.2.1.2.2⟩,
        Or.inr (getU64_set_self _ 208 _ (by rw [hKSz]; decide)),
        ⟨by rw [getU32_set_ne _ 208 209 _ (by decide)]; exact hNE.2.2.2.2.1,
         by rw [getU32_set_ne _ 208 210 _ (by decide)]; exact hNE.2.2.2.2.2.1,
         by rw [getU32_set_ne _ 208 211 _ (by decide)]; exact hNE.2.2.2.2.2.2⟩⟩

private theorem witness_updatePlanner_noEvict (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (curNode : UInt16) (rewNorm : Binary32)
    (hGNe : nodes.graphGen ≠ 0) (hKSz : nodes.nodeKey.size = nStatesFor 2)
    (hNE : WitnessNoEvict nodes) :
    let pn := (updatePlannerCosted (Or3Config.forWire or3WitnessWire)
      nodes edges fifo curNode rewNorm).val.nodes
    WitnessNoEvict pn ∧ pn.graphGen ≠ 0 ∧ pn.nodeKey.size = nStatesFor 2 := by
  have hCheck : ∀ n e u c a,
      let n' := (checkCompositeCtrlCosted (Or3Config.forWire or3WitnessWire) n e u c a).val
      n'.diagNodeEvictions = n.diagNodeEvictions ∧ n'.nodeGen = n.nodeGen ∧
      n'.nodeKey = n.nodeKey ∧ n'.graphGen = n.graphGen := by
    intro n e u c a
    unfold checkCompositeCtrlCosted
    rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [or3Bind_val]
      dsimp only
      split <;> (rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hRew : ∀ n e sb u ei s rw,
      let n' := (updatePlannerRewardCosted (Or3Config.forWire or3WitnessWire) n e sb u ei s rw).val.1
      n'.diagNodeEvictions = n.diagNodeEvictions ∧ n'.nodeGen = n.nodeGen ∧
      n'.nodeKey = n.nodeKey ∧ n'.graphGen = n.graphGen := by
    intro n e sb u ei s rw
    unfold updatePlannerRewardCosted
    rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [or3Bind_val, or3Bind_val, CostedWith.op_val]
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hRec : ∀ n d src sg a,
      let n' := (recordInEdgeCosted (Or3Config.forWire or3WitnessWire) n d src sg a).val
      n'.diagNodeEvictions = n.diagNodeEvictions ∧ n'.nodeGen = n.nodeGen ∧
      n'.nodeKey = n.nodeKey ∧ n'.graphGen = n.graphGen := by
    intro n d src sg a
    unfold recordInEdgeCosted
    rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [or3Bind_val, CostedWith.ite_val]
      split <;> (rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hPush : ∀ n f u,
      let n' := (pushFifoCosted (Or3Config.forWire or3WitnessWire) n f u).val.nodes
      n'.diagNodeEvictions = n.diagNodeEvictions ∧ n'.nodeGen = n.nodeGen ∧
      n'.nodeKey = n.nodeKey ∧ n'.graphGen = n.graphGen := by
    intro n f u
    unfold pushFifoCosted
    dsimp only
    split <;> (rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hRun : ∀ n e f,
      let n' := (runFifoBackupsCosted (Or3Config.forWire or3WitnessWire) n e f).val.nodes
      n'.diagNodeEvictions = n.diagNodeEvictions ∧ n'.nodeGen = n.nodeGen ∧
      n'.nodeKey = n.nodeKey ∧ n'.graphGen = n.graphGen := by
    intro n e f
    unfold runFifoBackupsCosted
    exact or3FoldNatCosted_const_inv
      (fun acc : Or3BackupAcc =>
        acc.nodes.diagNodeEvictions = n.diagNodeEvictions ∧
        acc.nodes.nodeGen = n.nodeGen ∧ acc.nodes.nodeKey = n.nodeKey ∧
        acc.nodes.graphGen = n.graphGen)
      kPlan _ _ ⟨rfl, rfl, rfl, rfl⟩
      (fun _ acc _ ⟨hEv, hNg, hNk, hGg⟩ => by
        rw [CostedWith.ite_val]
        split
        · rw [CostedWith.op_val]; exact ⟨hEv, hNg, hNk, hGg⟩
        · rw [CostedWith.ite_val]
          split
          · rw [CostedWith.op_val]; exact ⟨hEv, hNg, hNk, hGg⟩
          · exact or3FoldNatCosted_const_inv
              (fun acc2 : Or3BackupAcc =>
                acc2.nodes.diagNodeEvictions = n.diagNodeEvictions ∧
                acc2.nodes.nodeGen = n.nodeGen ∧ acc2.nodes.nodeKey = n.nodeKey ∧
                acc2.nodes.graphGen = n.graphGen)
              inDeg _ _ ⟨hEv, hNg, hNk, hGg⟩
              (fun i acc2 _ ⟨hE2, hG2, hK2, hGG2⟩ => by
                unfold backupOneInEdgeCosted
                rw [CostedWith.ite_val]
                split
                · rw [CostedWith.op_val]; exact ⟨hE2, hG2, hK2, hGG2⟩
                · rw [or3Bind_val, or3Bind_val, CostedWith.ite_val]
                  split
                  · rw [or3Bind_val, CostedWith.op_val]
                    let ie := getInEdge acc2.nodes.inEdges
                      ((getU16 acc.fifo.fifoQ (acc.fifo.fifoHead.toNat % qCap)).toNat * inDeg + i)
                    let nv := (recomputeNodeVExpCosted (Or3Config.forWire or3WitnessWire) acc2.nodes
                      (backupEdgeCosted (Or3Config.forWire or3WitnessWire) acc2.nodes acc2.edges
                        ie.src ie.act.toNat).val.edges
                      acc2.fifo.stepIdx ie.src).val
                    have hp := hPush
                      { acc2.nodes with nodeVExp := setB32 acc2.nodes.nodeVExp ie.src.toNat nv }
                      acc2.fifo ie.src
                    exact ⟨hp.1.trans hE2, hp.2.1.trans hG2, hp.2.2.1.trans hK2, hp.2.2.2.trans hGG2⟩
                  · rw [CostedWith.op_val]; exact ⟨hE2, hG2, hK2, hGG2⟩))
  have hFin : ∀ n e f pn pa,
      let n' := (finishPlannerBackupsCosted (Or3Config.forWire or3WitnessWire) n e f pn pa).val.nodes
      n'.diagNodeEvictions = n.diagNodeEvictions ∧ n'.nodeGen = n.nodeGen ∧
      n'.nodeKey = n.nodeKey ∧ n'.graphGen = n.graphGen := by
    intro n e f pn pa
    unfold finishPlannerBackupsCosted
    rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [or3Bind_val, or3Bind_val, or3Bind_val, or3Bind_val, CostedWith.op_val]
      let bOut := (backupEdgeCosted (Or3Config.forWire or3WitnessWire) n e pn pa).val
      let newExp := (recomputeNodeVExpCosted (Or3Config.forWire or3WitnessWire) n bOut.edges f.stepIdx pn).val
      let n1 : Or3GraphNodes := { n with nodeVExp := setB32 n.nodeVExp pn.toNat newExp }
      let dExp := abs32 (or2Admit32 (or2Sub32 newExp (getB32 n.nodeVExp pn.toNat)))
      let pushed := (CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less dExp)
        (fun _ => pushFifoCosted (Or3Config.forWire or3WitnessWire) n1 f pn)
        (fun _ => CostedWith.op .backup ⟨n1, f⟩)).val
      have hr := hRun pushed.nodes bOut.edges pushed.fifo
      have hp :
          pushed.nodes.diagNodeEvictions = n.diagNodeEvictions ∧ pushed.nodes.nodeGen = n.nodeGen ∧
          pushed.nodes.nodeKey = n.nodeKey ∧ pushed.nodes.graphGen = n.graphGen := by
        dsimp only [pushed]
        rw [CostedWith.ite_val]
        split
        · exact hPush n1 f pn
        · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.1.trans hp.2.2.1, hr.2.2.2.trans hp.2.2.2⟩
  have hPresOfEq : ∀ n1 n2,
      n2.diagNodeEvictions = n1.diagNodeEvictions → n2.nodeGen = n1.nodeGen →
      n2.nodeKey = n1.nodeKey → n2.graphGen = n1.graphGen →
      (WitnessNoEvict n1 ∧ n1.graphGen ≠ 0 ∧ n1.nodeKey.size = nStatesFor 2) →
      (WitnessNoEvict n2 ∧ n2.graphGen ≠ 0 ∧ n2.nodeKey.size = nStatesFor 2) :=
    fun n1 n2 h1 h2 h3 h4 ⟨hW, hG, hK⟩ => by
      refine ⟨?_, by rw [h4]; exact hG, by rw [h3]; exact hK⟩
      unfold WitnessNoEvict at hW ⊢
      rw [h1, h2, h3]; exact hW
  dsimp only
  unfold updatePlannerCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨hNE, hGNe, hKSz⟩
  · rw [or3Bind_val, or3Bind_val]
    let n1 := (checkCompositeCtrlCosted (Or3Config.forWire or3WitnessWire) nodes edges
      fifo.prevNode curNode fifo.prevActPlan.toNat).val
    let ei := fifo.prevNode.toNat * (Or3Config.forWire or3WitnessWire).actCount + fifo.prevActPlan.toNat
    have hc := hCheck nodes edges fifo.prevNode curNode fifo.prevActPlan.toNat
    have hr := hRew n1 edges fifo.prevScalBuf fifo.prevNode ei fifo.stepIdx rewNorm
    have hNE2 :
        let n2 := (updatePlannerRewardCosted (Or3Config.forWire or3WitnessWire)
          n1 edges fifo.prevScalBuf fifo.prevNode ei fifo.stepIdx rewNorm).val.1
        WitnessNoEvict n2 ∧ n2.graphGen ≠ 0 ∧ n2.nodeKey.size = nStatesFor 2 :=
      hPresOfEq nodes _ (hr.1.trans hc.1) (hr.2.1.trans hc.2.1) (hr.2.2.1.trans hc.2.2.1)
        (hr.2.2.2.trans hc.2.2.2) ⟨hNE, hGNe, hKSz⟩
    generalize (updatePlannerRewardCosted (Or3Config.forWire or3WitnessWire)
        n1 edges fifo.prevScalBuf fifo.prevNode ei fifo.stepIdx rewNorm).val = pr2 at hNE2 ⊢
    have hNE3 : ∀ (b : Bool) (gHit : Binary32) (gSeen : UInt64),
        let n3 := if b then { pr2.1 with graphDetHit := gHit, graphDetSeen := gSeen } else pr2.1
        WitnessNoEvict n3 ∧ n3.graphGen ≠ 0 ∧ n3.nodeKey.size = nStatesFor 2 := by
      intro b _ _; cases b <;> exact hNE2
    have hAfterDet : ∀ (nodes3 : Or3GraphNodes) (trig : Bool),
        (WitnessNoEvict nodes3 ∧ nodes3.graphGen ≠ 0 ∧ nodes3.nodeKey.size = nStatesFor 2) →
        let trOut := stepEdgeTransition curNode (getU32 pr2.1.nodeGen curNode.toNat)
          (getU16 pr2.2.edgeNext ei) (getU32 pr2.2.edgeNextGen ei)
          (getU8 pr2.2.edgeHasNext ei) (getB32 pr2.2.edgeDetProb ei)
        let e3 : Or3GraphEdges :=
          { pr2.2 with
            edgeNext := setU16 pr2.2.edgeNext ei trOut.edgeNext
            edgeNextGen := setU32 pr2.2.edgeNextGen ei trOut.edgeNextGen
            edgeHasNext := setU8 pr2.2.edgeHasNext ei trOut.edgeHasNext
            edgeDetProb := setB32 pr2.2.edgeDetProb ei trOut.edgeDetProb }
        let out := (CostedWith.ite trig
          (fun _ =>
            CostedWith.bind (resetGraphCosted (Or3Config.forWire or3WitnessWire) nodes3 pr2.2 fifo) fun rst =>
              CostedWith.op .graphReset ⟨rst.nodes, rst.edges, rst.fifo, true⟩)
          (fun _ =>
            CostedWith.bind
              (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
                (fun _ => recordInEdgeCosted (Or3Config.forWire or3WitnessWire) nodes3 curNode
                  fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16)
                (fun _ => CostedWith.op .edgeUpdate nodes3))
              fun nodes4 => finishPlannerBackupsCosted (Or3Config.forWire or3WitnessWire) nodes4 e3 fifo
                fifo.prevNode fifo.prevActPlan.toNat)).val
        WitnessNoEvict out.nodes ∧ out.nodes.graphGen ≠ 0 ∧ out.nodes.nodeKey.size = nStatesFor 2 := by
      intro nodes3 trig hN3
      dsimp only
      rw [CostedWith.ite_val]
      cases trig
      · simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val]
        let trOut := stepEdgeTransition curNode (getU32 pr2.1.nodeGen curNode.toNat)
          (getU16 pr2.2.edgeNext ei) (getU32 pr2.2.edgeNextGen ei)
          (getU8 pr2.2.edgeHasNext ei) (getB32 pr2.2.edgeDetProb ei)
        let e3 : Or3GraphEdges :=
          { pr2.2 with
            edgeNext := setU16 pr2.2.edgeNext ei trOut.edgeNext
            edgeNextGen := setU32 pr2.2.edgeNextGen ei trOut.edgeNextGen
            edgeHasNext := setU8 pr2.2.edgeHasNext ei trOut.edgeHasNext
            edgeDetProb := setB32 pr2.2.edgeDetProb ei trOut.edgeDetProb }
        let n4 := (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
          (fun _ => recordInEdgeCosted (Or3Config.forWire or3WitnessWire) nodes3 curNode
            fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16)
          (fun _ => CostedWith.op .edgeUpdate nodes3)).val
        have hN4 : WitnessNoEvict n4 ∧ n4.graphGen ≠ 0 ∧ n4.nodeKey.size = nStatesFor 2 := by
          dsimp only [n4]
          rw [CostedWith.ite_val]
          split
          · have hR := hRec nodes3 curNode fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16
            exact hPresOfEq nodes3 _ hR.1 hR.2.1 hR.2.2.1 hR.2.2.2 hN3
          · rw [CostedWith.op_val]; exact hN3
        have hF := hFin n4 e3 fifo fifo.prevNode fifo.prevActPlan.toNat
        exact hPresOfEq n4 _ hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hN4
      · simp only [↓reduceIte, or3Bind_val, CostedWith.op_val]
        exact witness_resetGraph_noEvict nodes3 pr2.2 fifo hN3.1 hN3.2.2
    refine hAfterDet _ _ ?_
    have hPair : ∀ (b : Bool) (gHit : Binary32) (gSeen : UInt64) (trig : Bool),
        let p := if b then ({ pr2.1 with graphDetHit := gHit, graphDetSeen := gSeen }, trig)
          else (pr2.1, false)
        WitnessNoEvict p.1 ∧ p.1.graphGen ≠ 0 ∧ p.1.nodeKey.size = nStatesFor 2 := by
      intro b gHit gSeen trig
      cases b
      · exact hNE2
      · exact hNE3 true gHit gSeen
    exact hPair _ _ _ _

private theorem witness_computeStateKey (st : Or3State) (v : UInt64)
    (hCh : st.disc.ctrlChans = #[0]) (hIn : (getCtrlChan st.disc.ctrl 0).inState = true)
    (hGen : (getCtrlChan st.disc.ctrl 0).gen = 1)
    (hAsh : st.disc.activeSetHash = witnessActiveHash)
    (hV : v = 100 ∨ v = 200) :
    (computeStateKeyCosted or3WitnessChan.chans st.disc.ctrl
      (or3WitnessCur v).curPresent (or3WitnessCur v).curSlotVal
      st.disc.ctrlChans st.disc.activeSetHash).val =
      if v == 100 then witnessKeyA else witnessKeyB := by
  unfold computeStateKeyCosted or3WitnessCur
  rw [or3Bind_val, CostedWith.op_val, hCh, hAsh]
  rw [or3FoldNatCosted_of_eq_one (#[(0 : UInt16)] : Array UInt16).size rfl, CostedWith.op_val]
  have hGet0 : (getU16 #[0] 0).toNat = 0 := rfl
  rw [hGet0, witness_chan0, hIn, hGen]
  have hPres0 : getBool (setBool (Array.replicate cMax false) 0 true) 0 = true :=
    getBool_set_self _ 0 true (by rw [Array.size_replicate]; decide)
  have hVal0 : getU64 (setU64 (Array.replicate cMax 0) 0 v) 0 = v :=
    getU64_set_self _ 0 v (by rw [Array.size_replicate]; decide)
  rw [hPres0, hVal0]
  have hCond : (decide (0 < cMax) && true && or3WitnessChanInfo.valid && true &&
      ((1 : UInt32) == or3WitnessChanInfo.gen)) = true := by decide
  rw [hCond]
  simp only [↓reduceIte]
  rcases hV with rfl | rfl
  · exact witness_hashes_exact.2.2.2.2.2.2.1
  · exact witness_hashes_exact.2.2.2.2.2.2.2.1

private theorem witness_disc_step_sim (st : Or3State) (ds : Or3DiscSnap) (n : Nat)
    (hM : MatchesOr3Disc st ds)
    (hPerNext : (discStepSnap ds n).1.persistent = false) :
    MatchesOr3Disc (or3WitnessStepAt st n) (discStepSnap ds n).1 := by
  have hPreWf := or3PrePlan_preserves_wf or3WitnessWire st or3WitnessChan
    (if decide (0 < n) then #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] else #[])
    (or3WitnessCur (or3WitnessCurVal n))
    (decide (0 < n)) (if decide (0 < n) then or3WitnessAct (n - 1) else 0)
    (or3WitnessRew n) or3WitnessQMf hM.wf
  have hIdlePost : (satIncU64 (or3WitnessPreAt st n).state.fifo.stepIdx).toNat ≤
      or3MinEvalSeen → (or3WitnessPreAt st n).planActive = false := by
    intro hLe
    have hStEq : (or3WitnessPreAt st n).state.fifo.stepIdx = st.fifo.stepIdx := hPreWf.2.2.2.2.1
    rw [hStEq] at hLe
    have hLt : st.fifo.stepIdx.toNat < or3MinEvalSeen := by
      have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
      have hM16 : or3MinEvalSeen = 16 := rfl
      by_cases hMx : st.fifo.stepIdx == or2U64Max
      · have hEq : satIncU64 st.fifo.stepIdx = or2U64Max := by
          unfold satIncU64; simp only [hMx, ↓reduceIte]; exact beq_iff_eq.mp hMx
        rw [hEq, hMax] at hLe; omega
      · have hInc : (satIncU64 st.fifo.stepIdx).toNat = st.fifo.stepIdx.toNat + 1 := by
          unfold satIncU64
          simp only [hMx, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
          have hNe : st.fifo.stepIdx.toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hMx (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by omega)))
          have := st.fifo.stepIdx.toNat_lt
          omega
        omega
    exact (hPreWf.2.2.2.2.2.2 hLt).2.2.1
  have hPostWf := or3PostStep_preserves_wf or3WitnessWire (or3WitnessPreAt st n).state
    (or3WitnessPreAt st n).qVals or3WitnessMask #[]
    (or3WitnessPreAt st n).planActive (or3WitnessPreAt st n).curNode (or3WitnessAct n)
    (by change Or3DiscoverWellFormed or3WitnessWire (satIncU64 (or3WitnessPreAt st n).state.fifo.stepIdx) _
        rw [show (or3WitnessPreAt st n).state.fifo.stepIdx = st.fifo.stepIdx from hPreWf.2.2.2.2.1]
        exact hPreWf.1)
    (by change Or3NodesWellFormed or3WitnessWire (satIncU64 (or3WitnessPreAt st n).state.fifo.stepIdx) _
        rw [show (or3WitnessPreAt st n).state.fifo.stepIdx = st.fifo.stepIdx from hPreWf.2.2.2.2.1]
        exact hPreWf.2.1)
    hPreWf.2.2.1 hPreWf.2.2.2.1 rfl (fun i hi => by simp at hi) hIdlePost
  have hPostPres : ∀ (pre : Or3PrePlanOut),
      (or3PostStepCosted (Or3Config.forWire or3WitnessWire) pre.state pre.qVals
        or3WitnessMask #[] pre.planActive pre.curNode (or3WitnessAct n)).val.disc =
      { pre.state.disc with
        prevPolicyPi := (recordPolicyPiCosted pre.qVals or3WitnessMask).val } ∧
      (or3PostStepCosted (Or3Config.forWire or3WitnessWire) pre.state pre.qVals
        or3WitnessMask #[] pre.planActive pre.curNode (or3WitnessAct n)).val.nodes =
      pre.state.nodes := fun pre => by
    unfold or3PostStepCosted; rw [or3Bind_val, CostedWith.op_val]; exact ⟨rfl, rfl⟩
  have hCurDom : or3WitnessCurVal n = 100 ∨ or3WitnessCurVal n = 200 := by
    unfold or3WitnessCurVal; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPreDiscOfSt1 :
      ∀ (d1 : Or3DiscoverState) (n1 : Or3GraphNodes) (e1 : Or3GraphEdges) (f1 : Or3FifoAndPrev)
        (doPrev : Bool) (rewNorm : Binary32),
      Or3NodesWellFormed or3WitnessWire (satIncU64 f1.stepIdx) n1 →
      Or3EdgesWellFormed or3WitnessWire e1 →
      Or3FifoWellFormed or3WitnessWire f1 →
      WitnessNoEvict n1 →
      (d1.ctrlChans.isEmpty = false →
        (computeStateKeyCosted or3WitnessChan.chans d1.ctrl
          (or3WitnessCur (or3WitnessCurVal n)).curPresent
          (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
          d1.ctrlChans d1.activeSetHash).val = witnessKeyA ∨
        (computeStateKeyCosted or3WitnessChan.chans d1.ctrl
          (or3WitnessCur (or3WitnessCurVal n)).curPresent
          (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
          d1.ctrlChans d1.activeSetHash).val = witnessKeyB) →
      let st1 := Or3State.mk d1 n1 e1 f1
      let out := (CostedWith.ite st1.disc.ctrlChans.isEmpty
        (fun _ => CostedWith.op .scalarOp (Or3PrePlanOut.mk st1 or3WitnessQMf false 0))
        (fun _ =>
          CostedWith.bind
            (computeStateKeyCosted or3WitnessChan.chans d1.ctrl
              (or3WitnessCur (or3WitnessCurVal n)).curPresent
              (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
              d1.ctrlChans d1.activeSetHash)
            fun zKey =>
              CostedWith.bind
                (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
                  n1 e1 f1.stepIdx zKey)
                fun na =>
                  let d1' :=
                    if !d1.everOverflowed && na.nodes.diagNodeEvictions != 0 then
                      { d1 with everOverflowed := true }
                    else d1
                  CostedWith.bind
                    (CostedWith.ite doPrev
                      (fun _ =>
                        CostedWith.bind
                          (updatePlannerCosted (Or3Config.forWire or3WitnessWire)
                            na.nodes na.edges f1 na.node rewNorm)
                          fun pl =>
                            CostedWith.ite pl.wasReset
                              (fun _ =>
                                CostedWith.bind
                                  (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
                                    pl.nodes pl.edges pl.fifo.stepIdx zKey)
                                  fun na2 =>
                                    let d2 :=
                                      if !d1'.everOverflowed && na2.nodes.diagNodeEvictions != 0 then
                                        { d1' with everOverflowed := true }
                                      else d1'
                                    CostedWith.op .scalarOp
                                      (Or3State.mk d2 na2.nodes na2.edges pl.fifo, na2.node))
                              (fun _ =>
                                CostedWith.op .scalarOp
                                  (Or3State.mk d1' pl.nodes pl.edges pl.fifo, na.node)))
                      (fun _ =>
                        CostedWith.op .scalarOp
                          (Or3State.mk d1' na.nodes na.edges f1, na.node)))
                    fun (st2, curNode) =>
                      CostedWith.bind
                        (overlayPlanAndExpCosted (Or3Config.forWire or3WitnessWire)
                          st2.nodes st2.edges st2.fifo.stepIdx curNode
                          (or3WitnessCur (or3WitnessCurVal n)).curScal or3WitnessQMf)
                        fun qOut =>
                          CostedWith.op .overlay (Or3PrePlanOut.mk st2 qOut true curNode))).val
      out.state.disc = d1 ∧ WitnessNoEvict out.state.nodes := by
    intro d1 n1 e1 f1 doPrev rewNorm hN1 hE1 _hF1 hNE1 hKeyDom
    dsimp only
    rw [CostedWith.ite_val]
    cases hEmp : d1.ctrlChans.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val, CostedWith.op_val]
      let zKey := (computeStateKeyCosted or3WitnessChan.chans d1.ctrl
        (or3WitnessCur (or3WitnessCurVal n)).curPresent
        (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
        d1.ctrlChans d1.activeSetHash).val
      let na := (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
        n1 e1 f1.stepIdx zKey).val
      have hKey : zKey = witnessKeyA ∨ zKey = witnessKeyB := hKeyDom hEmp
      have hNaNE : WitnessNoEvict na.nodes :=
        witness_findOrAlloc_noEvict n1 e1 f1.stepIdx zKey
          hN1.graphGenNe hN1.nodeKeySize hNE1 hKey
      have hNaWf := findOrAllocNode_preserves_wf or3WitnessWire (satIncU64 f1.stepIdx)
        f1.stepIdx n1 e1 zKey hN1 hE1
      have hNaEv0 : na.nodes.diagNodeEvictions = 0 := hNaNE.1
      rw [hNaEv0]
      simp only [show ((0 : UInt64) != 0) = false from rfl,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [CostedWith.ite_val]
      cases doPrev
      · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
        exact ⟨trivial, hNaNE⟩
      · simp only [↓reduceIte, or3Bind_val]
        rw [CostedWith.ite_val]
        let pl := (updatePlannerCosted (Or3Config.forWire or3WitnessWire)
          na.nodes na.edges f1 na.node rewNorm).val
        have hPlNE := witness_updatePlanner_noEvict na.nodes na.edges f1 na.node rewNorm
          hNaWf.1.graphGenNe hNaWf.1.nodeKeySize hNaNE
        cases pl.wasReset
        · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
          exact ⟨trivial, hPlNE.1⟩
        · simp only [↓reduceIte, or3Bind_val, CostedWith.op_val]
          let na2 := (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
            pl.nodes pl.edges pl.fifo.stepIdx zKey).val
          have hNa2NE : WitnessNoEvict na2.nodes :=
            witness_findOrAlloc_noEvict pl.nodes pl.edges pl.fifo.stepIdx zKey
              hPlNE.2.1 hPlNE.2.2 hPlNE.1 hKey
          have hNa2Ev0 : na2.nodes.diagNodeEvictions = 0 := hNa2NE.1
          rw [hNa2Ev0]
          simp only [show ((0 : UInt64) != 0) = false from rfl,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hNa2NE⟩
    · simp only [↓reduceIte, CostedWith.op_val]
      exact ⟨trivial, hNE1⟩
  have hStepOut : (or3WitnessStepAt st n).fifo.stepIdx = satIncU64 ds.stepIdx := by
    change (or3PostStepCosted _ _ _ _ _ _ _ _).val.fifo.stepIdx = _
    rw [hPostWf.2, show (or3WitnessPreAt st n).state.fifo.stepIdx = st.fifo.stepIdx from hPreWf.2.2.2.2.1,
      hM.stepIdx]
  have hPostOut := hPostPres (or3WitnessPreAt st n)
  cases hDo : (decide (0 < n) && ds.stepIdx != 0) with
  | false =>
    have hDoSt : (decide (0 < n) && st.fifo.stepIdx != 0) = false := by
      rw [hM.stepIdx]; exact hDo
    have hPrePair : (or3WitnessPreAt st n).state.disc = st.disc ∧
        WitnessNoEvict (or3WitnessPreAt st n).state.nodes := by
      unfold or3WitnessPreAt or3PrePlanCosted latchOverflowDisc
      dsimp only
      rw [or3Bind_val]
      have hSt1Eq :
          (CostedWith.ite (decide (0 < n) && st.fifo.stepIdx != 0)
            (fun _ =>
              CostedWith.bind
                (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
                  or3WitnessChan.chans or3WitnessChan.nChans
                  (if decide (0 < n) = true then #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] else #[])
                  (or3WitnessCur (or3WitnessCurVal n)).curToks
                  st.fifo.stepIdx (if decide (0 < n) = true then or3WitnessAct (n - 1) else 0) st.disc)
                fun (disc1, hashChanged) =>
                  CostedWith.ite hashChanged
                    (fun _ =>
                      CostedWith.bind (resetGraphCosted (Or3Config.forWire or3WitnessWire) st.nodes st.edges st.fifo)
                        fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                    (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
            (fun _ => CostedWith.op .scalarOp (Or3State.mk st.disc st.nodes st.edges st.fifo))).val =
          Or3State.mk st.disc st.nodes st.edges st.fifo := by
        rw [CostedWith.ite_val, hDoSt]
        simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
      rw [hSt1Eq, hDoSt]
      refine hPreDiscOfSt1 st.disc st.nodes st.edges st.fifo false (or3WitnessRew n)
        (nodes_wf_mono (satIncU64_le _) hM.wf.nodesWf) hM.wf.edgesWf hM.wf.fifoWf hM.noEvict ?_
      intro hNEmp
      have hInT : ds.inState = true := by
        cases hI : ds.inState
        · rw [hM.ctrlChans, hI] at hNEmp; cases hNEmp
        · rfl
      have hCh : st.disc.ctrlChans = #[0] := by rw [hM.ctrlChans, hInT]; rfl
      have hIn0 : (getCtrlChan st.disc.ctrl 0).inState = true := by rw [hM.inState, hInT]
      have hAsh : st.disc.activeSetHash = witnessActiveHash := by
        rw [hM.activeHash, hM.activeHashOfIn hInT]
      rw [witness_computeStateKey st (or3WitnessCurVal n) hCh hIn0 hM.gen0 hAsh hCurDom]
      rcases hCurDom with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hSnapEq : (discStepSnap ds n).1 = { ds with stepIdx := satIncU64 ds.stepIdx } := by
      unfold discStepSnap; simp only [hDo, Bool.not_false, ↓reduceIte]
    rw [hSnapEq]
    change MatchesOr3Disc (or3PostStepCosted _ _ _ _ _ _ _ _).val _
    refine ⟨hPostWf.1, hStepOut, ?_, hM.activeHashOfIn, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPostOut.1, hPrePair.1]; exact hM.everOverflowed
    · rw [hPostOut.2]; exact hPrePair.2
    all_goals rw [hPostOut.1, hPrePair.1]
    · exact hM.gen0
    · exact hM.staySeen
    · exact hM.stayM
    · exact hM.stayS1
    · exact hM.persistent
    · exact hM.eval1
    · exact hM.m1
    · exact hM.s21
    · exact hM.s11
    · exact hM.w21
    · exact hM.z1
    · exact hM.fastCtrl
    · exact hM.inState
    · exact hM.ctrlChans
    · exact hM.activeHash
    · exact hM.naA
    · exact hM.naAOther
    · exact hM.naB
    · exact hM.naBOther
    · exact hM.trA0
    · exact hM.trA0Other
    · exact hM.trA1
    · exact hM.trA1Other
    · exact hM.trB0
    · exact hM.trB0Other
  | true =>
    have hDoSt : (decide (0 < n) && st.fifo.stepIdx != 0) = true := by
      rw [hM.stepIdx]; exact hDo
    have hHasP : decide (0 < n) = true := (Bool.and_eq_true_iff.mp hDo).1
    have hUpd := witness_updateStateChannels_sim st ds n hM hDo hPerNext
    have hAshOfInNext : (discStepSnap ds n).1.inState = true →
        (discStepSnap ds n).1.activeSetHash = witnessActiveHash := by
      intro hIn
      have hNotDo : (!((decide (0 < n) && ds.stepIdx != 0) : Bool)) = false := by
        rw [hDo]; rfl
      unfold discStepSnap at hIn ⊢
      simp only [hNotDo, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
      rw [hIn]; rfl
    have hPrePair :
        (or3WitnessPreAt st n).state.disc =
          (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
            or3WitnessChan.chans or3WitnessChan.nChans
            #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))]
            #[Or2PrevTok.mk 0 (or3WitnessCurVal n)]
            st.fifo.stepIdx (or3WitnessAct (n - 1)) st.disc).val.1 ∧
        WitnessNoEvict (or3WitnessPreAt st n).state.nodes := by
      unfold or3WitnessPreAt or3PrePlanCosted latchOverflowDisc
      dsimp only
      rw [or3Bind_val]
      let upd := (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
        or3WitnessChan.chans or3WitnessChan.nChans
        #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))]
        #[Or2PrevTok.mk 0 (or3WitnessCurVal n)]
        st.fifo.stepIdx (or3WitnessAct (n - 1)) st.disc).val
      have hKeyOfUpd :
          upd.1.ctrlChans.isEmpty = false →
          (computeStateKeyCosted or3WitnessChan.chans upd.1.ctrl
            (or3WitnessCur (or3WitnessCurVal n)).curPresent
            (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
            upd.1.ctrlChans upd.1.activeSetHash).val = witnessKeyA ∨
          (computeStateKeyCosted or3WitnessChan.chans upd.1.ctrl
            (or3WitnessCur (or3WitnessCurVal n)).curPresent
            (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
            upd.1.ctrlChans upd.1.activeSetHash).val = witnessKeyB := by
        intro hNEmp
        have hInT : (discStepSnap ds n).1.inState = true := by
          cases hI : (discStepSnap ds n).1.inState
          · rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI] at hNEmp; cases hNEmp
          · rfl
        have hCh : upd.1.ctrlChans = #[0] := by rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hInT]; rfl
        have hIn0 : (getCtrlChan upd.1.ctrl 0).inState = true := by
          rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hInT]
        have hAsh : upd.1.activeSetHash = witnessActiveHash := by
          rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAshOfInNext hInT]
        rw [witness_computeStateKey { st with disc := upd.1 } (or3WitnessCurVal n)
          hCh hIn0 hUpd.2.1 hAsh hCurDom]
        rcases hCurDom with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr rfl
      cases hHCh : upd.2
      · have hSt1Eq :
            (CostedWith.ite (decide (0 < n) && st.fifo.stepIdx != 0)
              (fun _ =>
                CostedWith.bind
                  (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
                    or3WitnessChan.chans or3WitnessChan.nChans
                    (if decide (0 < n) = true then #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] else #[])
                    (or3WitnessCur (or3WitnessCurVal n)).curToks
                    st.fifo.stepIdx (if decide (0 < n) = true then or3WitnessAct (n - 1) else 0) st.disc)
                  fun (disc1, hashChanged) =>
                    CostedWith.ite hashChanged
                      (fun _ =>
                        CostedWith.bind (resetGraphCosted (Or3Config.forWire or3WitnessWire) st.nodes st.edges st.fifo)
                          fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                      (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
              (fun _ => CostedWith.op .scalarOp (Or3State.mk st.disc st.nodes st.edges st.fifo))).val =
            Or3State.mk upd.1 st.nodes st.edges st.fifo := by
          rw [CostedWith.ite_val, hDoSt]
          simp only [↓reduceIte, hHasP, or3Bind_val, CostedWith.ite_val]
          have hToksN : (or3WitnessCur (or3WitnessCurVal n)).curToks =
              #[Or2PrevTok.mk 0 (or3WitnessCurVal n)] := rfl
          rw [hToksN]
          change (if upd.2 = true then _ else _) = _
          rw [hHCh]
          simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
          rfl
        rw [hSt1Eq, hDoSt]
        exact hPreDiscOfSt1 upd.1 st.nodes st.edges st.fifo true (or3WitnessRew n)
          (nodes_wf_mono (satIncU64_le _) hM.wf.nodesWf) hM.wf.edgesWf hM.wf.fifoWf
          hM.noEvict hKeyOfUpd
      · let rst := (resetGraphCosted (Or3Config.forWire or3WitnessWire) st.nodes st.edges st.fifo).val
        have hSt1Eq :
            (CostedWith.ite (decide (0 < n) && st.fifo.stepIdx != 0)
              (fun _ =>
                CostedWith.bind
                  (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
                    or3WitnessChan.chans or3WitnessChan.nChans
                    (if decide (0 < n) = true then #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] else #[])
                    (or3WitnessCur (or3WitnessCurVal n)).curToks
                    st.fifo.stepIdx (if decide (0 < n) = true then or3WitnessAct (n - 1) else 0) st.disc)
                  fun (disc1, hashChanged) =>
                    CostedWith.ite hashChanged
                      (fun _ =>
                        CostedWith.bind (resetGraphCosted (Or3Config.forWire or3WitnessWire) st.nodes st.edges st.fifo)
                          fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                      (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
              (fun _ => CostedWith.op .scalarOp (Or3State.mk st.disc st.nodes st.edges st.fifo))).val =
            Or3State.mk upd.1 rst.nodes rst.edges rst.fifo := by
          rw [CostedWith.ite_val, hDoSt]
          simp only [↓reduceIte, hHasP, or3Bind_val, CostedWith.ite_val]
          have hToksN : (or3WitnessCur (or3WitnessCurVal n)).curToks =
              #[Or2PrevTok.mk 0 (or3WitnessCurVal n)] := rfl
          rw [hToksN]
          change (if upd.2 = true then _ else _) = _
          rw [hHCh]
          simp only [↓reduceIte, CostedWith.op_val]
          rfl
        have hRstWf := resetGraph_restores_invariants or3WitnessWire (satIncU64 st.fifo.stepIdx)
          st.nodes st.edges st.fifo
          (nodes_wf_mono (satIncU64_le _) hM.wf.nodesWf) hM.wf.edgesWf hM.wf.fifoWf
        have hRstNE := witness_resetGraph_noEvict st.nodes st.edges st.fifo hM.noEvict hM.wf.nodesWf.nodeKeySize
        have hRstStep : rst.fifo.stepIdx = st.fifo.stepIdx :=
          hRstWf.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hSt1Eq, hDoSt]
        exact hPreDiscOfSt1 upd.1 rst.nodes rst.edges rst.fifo true (or3WitnessRew n)
          (by rw [hRstStep]; exact hRstWf.1) hRstWf.2.1 hRstWf.2.2.1 hRstNE.1 hKeyOfUpd
    have hStepSnap : (discStepSnap ds n).1.stepIdx = satIncU64 ds.stepIdx := by
      unfold discStepSnap; simp only [hDo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change MatchesOr3Disc (or3PostStepCosted _ _ _ _ _ _ _ _).val _
    refine ⟨hPostWf.1, by rw [hStepSnap]; exact hStepOut, ?_, hAshOfInNext, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPostOut.1, hPrePair.1]; exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · rw [hPostOut.2]; exact hPrePair.2
    all_goals rw [hPostOut.1, hPrePair.1]
    · exact hUpd.2.1
    · exact hUpd.2.2.1
    · exact hUpd.2.2.2.1
    · exact hUpd.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem witness_disc_run_matches :
    ∀ n ≤ 34, MatchesOr3Disc (or3WitnessRun n) (discSnapRun n)
  | 0, _ => witness_disc_init
  | n + 1, hn =>
    witness_disc_step_sim (or3WitnessRun n) (discSnapRun n) n
      (witness_disc_run_matches n (by omega))
      (witness_disc_facts.1 (n + 1) hn)

private theorem witness_idle_graph_until19 :
    ∀ n ≤ 19,
      (or3WitnessRun n).nodes = (or3Init or3WitnessWire).nodes ∧
      (or3WitnessRun n).edges = (or3Init or3WitnessWire).edges
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, hn => by
    have ⟨hN, hE⟩ := witness_idle_graph_until19 n (by omega)
    have hM := witness_disc_run_matches n (by omega)
    have hInF : (discSnapRun n).inState = false := witness_disc_facts.2.1 n (by omega)
    have hNextInF : (discSnapRun (n + 1)).inState = false := witness_disc_facts.2.1 (n + 1) hn
    have hHC : (discStepSnap (discSnapRun n) n).2 = false :=
      witness_disc_facts.2.2.2.1 n (by omega)
    have hPreEq : (or3WitnessPreAt (or3WitnessRun n) n).state.nodes = (or3WitnessRun n).nodes ∧
        (or3WitnessPreAt (or3WitnessRun n) n).state.edges = (or3WitnessRun n).edges := by
      unfold or3WitnessPreAt or3PrePlanCosted latchOverflowDisc
      rw [or3Bind_val, CostedWith.ite_val]
      cases hDo : (decide (0 < n) && (or3WitnessRun n).fifo.stepIdx != 0) with
      | false =>
        simp only [Bool.false_eq_true, CostedWith.op_val]
        rw [CostedWith.ite_val]
        have hEmp : (or3WitnessRun n).disc.ctrlChans.isEmpty = true := by
          rw [hM.ctrlChans, hInF]; rfl
        simp only [hEmp, ↓reduceIte, CostedWith.op_val]
        refine ⟨?_, ?_⟩ <;> first | trivial | rfl
      | true =>
        have hDoD : (decide (0 < n) && (discSnapRun n).stepIdx != 0) = true := by
          rw [← hM.stepIdx]; exact hDo
        have hHasP : decide (0 < n) = true := (Bool.and_eq_true_iff.mp hDo).1
        simp only [hHasP, ↓reduceIte, or3Bind_val, CostedWith.ite_val]
        have hUpd := witness_updateStateChannels_sim (or3WitnessRun n) (discSnapRun n) n hM hDoD
          (witness_disc_facts.1 (n + 1) (by omega))
        have hHCF : (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
            or3WitnessChan.chans or3WitnessChan.nChans
            #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))]
            #[Or2PrevTok.mk 0 (or3WitnessCurVal n)]
            (or3WitnessRun n).fifo.stepIdx (or3WitnessAct (n - 1))
            (or3WitnessRun n).disc).val.2 = false := hUpd.1.trans hHC
        have hEmp : (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
            or3WitnessChan.chans or3WitnessChan.nChans
            #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))]
            #[Or2PrevTok.mk 0 (or3WitnessCurVal n)]
            (or3WitnessRun n).fifo.stepIdx (or3WitnessAct (n - 1))
            (or3WitnessRun n).disc).val.1.ctrlChans.isEmpty = true := by
          rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← discSnapRun_succ, hNextInF]; rfl
        have hToksN : (or3WitnessCur (or3WitnessCurVal n)).curToks =
            #[Or2PrevTok.mk 0 (or3WitnessCurVal n)] := rfl
        rw [hToksN, hHCF]
        simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val, hEmp]
        refine ⟨?_, ?_⟩ <;> first | trivial | rfl
    have hPostNE : ∀ pre : Or3PrePlanOut,
        (or3PostStepCosted (Or3Config.forWire or3WitnessWire) pre.state pre.qVals
          or3WitnessMask #[] pre.planActive pre.curNode (or3WitnessAct n)).val.nodes =
          pre.state.nodes ∧
        (or3PostStepCosted (Or3Config.forWire or3WitnessWire) pre.state pre.qVals
          or3WitnessMask #[] pre.planActive pre.curNode (or3WitnessAct n)).val.edges =
          pre.state.edges := fun pre => by
      unfold or3PostStepCosted; rw [or3Bind_val, CostedWith.op_val]; exact ⟨rfl, rfl⟩
    have hP := hPostNE (or3WitnessPreAt (or3WitnessRun n) n)
    exact ⟨hP.1.trans (hPreEq.1.trans hN), hP.2.trans (hPreEq.2.trans hE)⟩

private structure MatchesEdge (edges : Or3GraphEdges) (ei : Nat) (es : EdgeSnap) : Prop where
  nxt : getU16 edges.edgeNext ei = es.nxt
  nxtGen : getU32 edges.edgeNextGen ei = es.nxtGen
  hasNext : getU8 edges.edgeHasNext ei = es.hasNext
  detProb : getB32 edges.edgeDetProb ei = es.detProb
  visits : getU8 edges.edgeVisits ei = es.visits
  lastStep : getU64 edges.edgeLastStep ei = es.lastStep
  r0 : getB32 edges.edgeR0 ei = es.r0
  rVar : getB32 edges.edgeRVar ei = es.rVar
  q0 : getB32 edges.edgeQ0 ei = es.q0

private structure MatchesNode (nodes : Or3GraphNodes) (u : Nat) (key : UInt64)
    (ns : NodeSnap) : Prop where
  gen : getU32 nodes.nodeGen u = if ns.live then 2 else 0
  keyEq : ns.live = true → getU64 nodes.nodeKey u = key
  genOther : getU32 nodes.nodeGen (u + 1) = 0 ∧ getU32 nodes.nodeGen (u + 2) = 0 ∧
    getU32 nodes.nodeGen (u + 3) = 0
  vExp : getB32 nodes.nodeVExp u = ns.vExp
  rVar : getB32 nodes.nodeRVar u = ns.rVar
  inQ : getU8 nodes.nodeInQ u = ns.inQ
  inQDom : ns.inQ = 0 ∨ ns.inQ = 1
  inHead : getU8 nodes.nodeInHead u = ns.inHead
  inHeadEq : ns.inHead = if ns.in0 == Or3InEdge.empty then 0 else 1
  in0 : getInEdge nodes.inEdges (u * inDeg) = ns.in0
  inOther : ∀ k, 1 ≤ k → k < inDeg → getInEdge nodes.inEdges (u * inDeg + k) = Or3InEdge.empty

private structure MatchesFifo (fifo : Or3FifoAndPrev) (fs : FifoSnap)
    (inQA inQB : UInt8) : Prop where
  head : fifo.fifoHead = fs.head
  tail : fifo.fifoTail = fs.tail
  count : fifo.fifoCount = fs.count
  headLt : fs.head.toNat < qCap
  tailEq : fs.tail.toNat = (fs.head.toNat + fs.count.toNat) % qCap
  countEq : fs.count.toNat = inQA.toNat + inQB.toNat
  q0 : 1 ≤ fs.count.toNat → getU16 fifo.fifoQ (fs.head.toNat % qCap) = fs.q0
  q1 : 2 ≤ fs.count.toNat → getU16 fifo.fifoQ ((fs.head.toNat + 1) % qCap) = fs.q1
  q0Dom : 1 ≤ fs.count.toNat → (fs.q0 = 1824 ∨ fs.q0 = 208)
  q1Dom : 2 ≤ fs.count.toNat → (fs.q1 = 1824 ∨ fs.q1 = 208)
  q0InQ : 1 ≤ fs.count.toNat → (if fs.q0 == 1824 then inQA else inQB) = 1
  q1InQ : 2 ≤ fs.count.toNat →
    (if fs.q1 == 1824 then inQA else inQB) = 1 ∧ fs.q1 ≠ fs.q0

private structure MatchesOr3Graph (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (ff : Or3FifoAndPrev) (gs : Or3GraphSnap) : Prop where
  nWf : Or3NodesWellFormed or3WitnessWire (satIncU64 ff.stepIdx) nodes
  eWf : Or3EdgesWellFormed or3WitnessWire edges
  fWf : Or3FifoWellFormed or3WitnessWire ff
  stepIdx : ff.stepIdx = gs.stepIdx
  graphGen : nodes.graphGen = 2
  confirmed : nodes.confirmedCtrlEvents = gs.confirmedCtrlEvents
  comp : nodes.compositeControllable = gs.compositeControllable
  detHit : nodes.graphDetHit = gs.graphDetHit
  detSeen : nodes.graphDetSeen = gs.graphDetSeen
  evict0 : nodes.diagNodeEvictions = 0
  backups : nodes.diagPlanBackups = gs.diagPlanBackups
  nodeA : MatchesNode nodes 1824 witnessKeyA gs.nodeA
  nodeB : MatchesNode nodes 208 witnessKeyB gs.nodeB
  inADom : gs.nodeA.in0 = Or3InEdge.empty ∨ gs.nodeA.in0 = ⟨208, 0, 2⟩
  inBDom : gs.nodeB.in0 = Or3InEdge.empty ∨ gs.nodeB.in0 = ⟨1824, 1, 2⟩
  eA0 : MatchesEdge edges 3648 gs.eA0
  eA1 : MatchesEdge edges 3649 gs.eA1
  eB0 : MatchesEdge edges 416 gs.eB0
  eB1 : MatchesEdge edges 417 gs.eB1
  eNextDom :
    (gs.eA0.hasNext ≠ 0 → gs.eA0.nxt = 1824) ∧
    (gs.eA1.hasNext ≠ 0 → gs.eA1.nxt = 208) ∧
    (gs.eB0.hasNext ≠ 0 → gs.eB0.nxt = 1824) ∧
    (gs.eB1.hasNext = 0)
  fifo : MatchesFifo ff gs.fifo gs.nodeA.inQ gs.nodeB.inQ
  hasPrev : ff.hasPrevNode = gs.hasPrevNode
  prevNode : ff.prevNode = gs.prevNode
  prevNodeGen : gs.hasPrevNode = true → ff.prevNodeGen = 2
  prevNodeDom : gs.hasPrevNode = true → (gs.prevNode = 1824 ∨ gs.prevNode = 208)
  prevAct : ff.prevActPlan = gs.prevActPlan
  prevActLt : gs.prevActPlan.toNat < 2

private theorem scanNodeWays_way0 (nodes : Or3GraphNodes) (base : Nat) (key : UInt64)
    (live : Bool) (hGen : nodes.graphGen = 2)
    (h0 : getU32 nodes.nodeGen base = if live then 2 else 0)
    (hKey : live = true → getU64 nodes.nodeKey base = key)
    (hO : getU32 nodes.nodeGen (base + 1) = 0 ∧ getU32 nodes.nodeGen (base + 2) = 0 ∧
      getU32 nodes.nodeGen (base + 3) = 0) :
    scanNodeWays nodes base key =
      if live then ⟨true, 0, false, 0, 0, or2U64Max⟩
      else ⟨false, 0, true, 0, 0, or2U64Max⟩ := by
  unfold scanNodeWays
  cases live with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    simp only [Nat.add_zero, hGen, h0, hO.1, hO.2.1, hO.2.2,
      show ¬ ((2 : UInt32) ≤ 0) by decide, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
      Bool.not_true]
  | true =>
    simp only [↓reduceIte] at h0 ⊢
    simp only [Nat.add_zero, hGen, h0, hKey rfl, show ((2 : UInt32) ≤ 2) by decide,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]

private theorem clearNodeInEdges_props (inEdges : Array Or3InEdge) (u : Nat)
    (hSz : inEdges.size = nStatesFor 2 * inDeg) (hULt : u < nStatesFor 2) :
    let out := (clearNodeInEdgesCosted inEdges u).val
    out.size = nStatesFor 2 * inDeg ∧
    (∀ k, k < inDeg → getInEdge out (u * inDeg + k) = Or3InEdge.empty) ∧
    (∀ v k, v ≠ u → k < inDeg → getInEdge out (v * inDeg + k) = getInEdge inEdges (v * inDeg + k)) := by
  dsimp only
  unfold clearNodeInEdgesCosted
  have hInv := or3FoldNatCosted_inv
    (fun m (arr : Array Or3InEdge) =>
      arr.size = nStatesFor 2 * inDeg ∧
      (∀ k, k < m → getInEdge arr (u * inDeg + k) = Or3InEdge.empty) ∧
      (∀ v k, v ≠ u → k < inDeg →
        getInEdge arr (v * inDeg + k) = getInEdge inEdges (v * inDeg + k)))
    inDeg inEdges (fun cur k => CostedWith.op .nodeAlloc (setInEdge cur (u * inDeg + k) Or3InEdge.empty))
    ⟨hSz, fun k hk => by omega, fun _ _ _ _ => rfl⟩
    (fun m acc hm ⟨hS, hCle, hOth⟩ => by
      rw [CostedWith.op_val]
      have hIdxLt : u * inDeg + m < acc.size := by
        rw [hS]; have := Nat.mul_le_mul_right inDeg (Nat.le_sub_one_of_lt hULt); unfold inDeg at *; omega
      refine ⟨(setInEdge_size _ _ _).trans hS, ?_, ?_⟩
      · intro k hk
        by_cases hEq : k = m
        · subst hEq; exact getInEdge_set_self _ _ _ hIdxLt
        · rw [getInEdge_set_ne _ _ _ _ (by omega)]; exact hCle k (by omega)
      · intro v k hNe hk
        have hIdxNe : u * inDeg + m ≠ v * inDeg + k := by
          intro heq
          have hDiv := congrArg (· / inDeg) heq
          have h1 : (u * inDeg + m) / inDeg = u := by
            rw [Nat.mul_comm u inDeg, Nat.mul_add_div (by decide : 0 < inDeg),
              Nat.div_eq_of_lt hm, Nat.add_zero]
          have h2 : (v * inDeg + k) / inDeg = v := by
            rw [Nat.mul_comm v inDeg, Nat.mul_add_div (by decide : 0 < inDeg),
              Nat.div_eq_of_lt hk, Nat.add_zero]
          rw [h1, h2] at hDiv; exact hNe hDiv.symm
        rw [getInEdge_set_ne _ _ _ _ hIdxNe]; exact hOth v k hNe hk)
  exact hInv

private theorem clearNodeOutEdges_props (edges : Or3GraphEdges) (u : Nat)
    (hE : Or3EdgesWellFormed or3WitnessWire edges) (hULt : u < nStatesFor 2) :
    let out := (clearNodeOutEdgesCosted (Or3Config.forWire or3WitnessWire) edges u).val
    MatchesEdge out (u * 2) edgeSnapEmpty ∧
    MatchesEdge out (u * 2 + 1) edgeSnapEmpty ∧
    (∀ ei, ei ≠ u * 2 → ei ≠ u * 2 + 1 →
      ∀ es, MatchesEdge edges ei es → MatchesEdge out ei es) := by
  dsimp only
  unfold clearNodeOutEdgesCosted
  have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  have hScal0 : (Or3Config.forWire or3WitnessWire).scalCount = 0 := rfl
  rw [or3FoldNatCosted_of_eq_two _ hAct2]
  simp only [or3Bind_val, CostedWith.op_val, clearEdgeScalarsCosted,
    or3FoldNatCosted_of_eq_zero _ hScal0, hAct2, Nat.add_zero]
  have hLt0 : u * 2 < nEdgesFor 2 := by unfold nEdgesFor; omega
  have hLt1 : u * 2 + 1 < nEdgesFor 2 := by unfold nEdgesFor; omega
  have hNe01 : u * 2 + 1 ≠ u * 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getU16_set_ne _ _ _ _ hNe01, getU16_set_self _ _ _ (by rw [hE.edgeNextSize]; exact hLt0)]; rfl
    · rw [getU32_set_ne _ _ _ _ hNe01, getU32_set_self _ _ _ (by rw [hE.edgeNextGenSize]; exact hLt0)]; rfl
    · rw [getU8_set_ne _ _ _ _ hNe01, getU8_set_self _ _ _ (by rw [hE.edgeHasNextSize]; exact hLt0)]; rfl
    · rw [getB32_set_ne _ _ _ _ hNe01, getB32_set_self _ _ _ (by rw [hE.edgeDetProbSize]; exact hLt0)]; rfl
    · rw [getU8_set_ne _ _ _ _ hNe01, getU8_set_self _ _ _ (by rw [hE.edgeVisitsSize]; exact hLt0)]; rfl
    · rw [getU64_set_ne _ _ _ _ hNe01, getU64_set_self _ _ _ (by rw [hE.edgeLastStepSize]; exact hLt0)]; rfl
    · rw [getB32_set_ne _ _ _ _ hNe01, getB32_set_self _ _ _ (by rw [hE.edgeR0Size]; exact hLt0)]; rfl
    · rw [getB32_set_ne _ _ _ _ hNe01, getB32_set_self _ _ _ (by rw [hE.edgeRVarSize]; exact hLt0)]; rfl
    · rw [getB32_set_ne _ _ _ _ hNe01, getB32_set_self _ _ _ (by rw [hE.edgeQ0Size]; exact hLt0)]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact getU16_set_self _ _ _ (by rw [setU16_size, hE.edgeNextSize]; exact hLt1)
    · exact getU32_set_self _ _ _ (by rw [setU32_size, hE.edgeNextGenSize]; exact hLt1)
    · exact getU8_set_self _ _ _ (by rw [setU8_size, hE.edgeHasNextSize]; exact hLt1)
    · exact getB32_set_self _ _ _ (by rw [setB32_size, hE.edgeDetProbSize]; exact hLt1)
    · exact getU8_set_self _ _ _ (by rw [setU8_size, hE.edgeVisitsSize]; exact hLt1)
    · exact getU64_set_self _ _ _ (by rw [setU64_size, hE.edgeLastStepSize]; exact hLt1)
    · exact getB32_set_self _ _ _ (by rw [setB32_size, hE.edgeR0Size]; exact hLt1)
    · exact getB32_set_self _ _ _ (by rw [setB32_size, hE.edgeRVarSize]; exact hLt1)
    · exact getB32_set_self _ _ _ (by rw [setB32_size, hE.edgeQ0Size]; exact hLt1)
  · intro ei hne0 hne1 es hEs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getU16_set_ne _ _ _ _ (Ne.symm hne1), getU16_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.nxt
    · rw [getU32_set_ne _ _ _ _ (Ne.symm hne1), getU32_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.nxtGen
    · rw [getU8_set_ne _ _ _ _ (Ne.symm hne1), getU8_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.hasNext
    · rw [getB32_set_ne _ _ _ _ (Ne.symm hne1), getB32_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.detProb
    · rw [getU8_set_ne _ _ _ _ (Ne.symm hne1), getU8_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.visits
    · rw [getU64_set_ne _ _ _ _ (Ne.symm hne1), getU64_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.lastStep
    · rw [getB32_set_ne _ _ _ _ (Ne.symm hne1), getB32_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.r0
    · rw [getB32_set_ne _ _ _ _ (Ne.symm hne1), getB32_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.rVar
    · rw [getB32_set_ne _ _ _ _ (Ne.symm hne1), getB32_set_ne _ _ _ _ (Ne.symm hne0)]; exact hEs.q0

private theorem witness_reset_pristine (fifo : Or3FifoAndPrev)
    (_hF : Or3FifoWellFormed or3WitnessWire fifo) :
    let init := or3Init or3WitnessWire
    let rst := (resetGraphCosted (Or3Config.forWire or3WitnessWire) init.nodes init.edges fifo).val
    rst.nodes.graphGen = 2 ∧
    rst.nodes.confirmedCtrlEvents = 0 ∧
    rst.nodes.compositeControllable = false ∧
    rst.nodes.graphDetHit = Binary32.one ∧
    rst.nodes.graphDetSeen = 0 ∧
    rst.nodes.diagNodeEvictions = 0 ∧
    rst.nodes.diagPlanBackups = 0 ∧
    rst.nodes.nodeGen = Array.replicate (nStatesFor 2) (0 : UInt32) ∧
    rst.nodes.nodeVExp = Array.replicate (nStatesFor 2) Binary32.zero ∧
    rst.nodes.nodeRVar = Array.replicate (nStatesFor 2) Binary32.zero ∧
    rst.nodes.nodeInQ.size = nStatesFor 2 ∧
    Or2ArrayAll (· = (0 : UInt8)) rst.nodes.nodeInQ ∧
    rst.nodes.nodeInHead = Array.replicate (nStatesFor 2) (0 : UInt8) ∧
    rst.nodes.inEdges = Array.replicate (nStatesFor 2 * inDeg) Or3InEdge.empty ∧
    rst.edges = init.edges ∧
    rst.fifo = { fifo with fifoHead := 0, fifoTail := 0, fifoCount := 0, hasPrevNode := false } := by
  dsimp only
  have hInitNodes :
      (or3Init or3WitnessWire).nodes =
      { graphGen := 1, confirmedCtrlEvents := 0, compositeControllable := false,
        graphDetHit := Binary32.one, graphDetSeen := 0, diagNodeEvictions := 0,
        diagGraphResets := 0, diagPlanBackups := 0,
        nodeKey := Array.replicate (nStatesFor 2) (0 : UInt64),
        nodeGen := Array.replicate (nStatesFor 2) (0 : UInt32),
        nodeLru := Array.replicate (nStatesFor 2) (0 : UInt64),
        nodeVExp := Array.replicate (nStatesFor 2) Binary32.zero,
        nodeRVar := Array.replicate (nStatesFor 2) Binary32.zero,
        nodeInQ := Array.replicate (nStatesFor 2) (0 : UInt8),
        nodeInHead := Array.replicate (nStatesFor 2) (0 : UInt8),
        inEdges := Array.replicate (nStatesFor 2 * inDeg) Or3InEdge.empty } := by
    unfold or3Init or3InitCosted or3InitNodesCosted
    simp only [or3Bind_val, CostedWith.op_val, or3ReplicateArrayCosted_val]; rfl
  unfold resetGraphCosted
  rw [hInitNodes, or3Bind_val]
  have hScan :
      let sc := (or3FoldNatCosted (Or3Config.forWire or3WitnessWire).nStates
        (ResetScanAcc.mk 1 (Array.replicate (nStatesFor 2) (0 : UInt8)))
        (fun acc i =>
          let g := getU32 (Array.replicate (nStatesFor 2) (0 : UInt32)) i
          let maxG' := if acc.maxG < g then g else acc.maxG
          CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 })).val
      sc.maxG = 1 ∧ sc.nodeInQ.size = nStatesFor 2 ∧ Or2ArrayAll (· = (0 : UInt8)) sc.nodeInQ := by
    exact or3FoldNatCosted_const_inv
      (fun acc : ResetScanAcc =>
        acc.maxG = 1 ∧ acc.nodeInQ.size = nStatesFor 2 ∧ Or2ArrayAll (· = (0 : UInt8)) acc.nodeInQ)
      (Or3Config.forWire or3WitnessWire).nStates _ _
      ⟨rfl, Array.size_replicate, fun i hi => by rw [Array.getElem_replicate]⟩
      (fun k acc _ ⟨hM, hSz, hAll⟩ => by
        rw [CostedWith.op_val]
        have hG0 : getU32 (Array.replicate (nStatesFor 2) (0 : UInt32)) k = 0 := by
          unfold getU32; split <;> simp
        rw [hG0, hM]
        refine ⟨by dsimp only; decide, (setU8_size _ _ _).trans hSz, ?_⟩
        intro i hi
        by_cases hk : k < acc.nodeInQ.size
        · simp only [setU8, hk, ↓reduceDIte] at hi ⊢
          by_cases hEq : i = k
          · subst hEq; rw [Array.getElem_set_self]
          · rw [Array.getElem_set_ne hk (by rw [Array.size_set] at hi; exact hi) (Ne.symm hEq)]
            exact hAll i (by rw [Array.size_set] at hi; exact hi)
        · simp only [setU8, hk, ↓reduceDIte] at hi ⊢
          exact hAll i hi)
  dsimp only at hScan
  rw [CostedWith.ite_val]
  have hNotMax : ((or3FoldNatCosted (Or3Config.forWire or3WitnessWire).nStates
      (ResetScanAcc.mk 1 (Array.replicate (nStatesFor 2) (0 : UInt8)))
      (fun acc i =>
        let g := getU32 (Array.replicate (nStatesFor 2) (0 : UInt32)) i
        let maxG' := if acc.maxG < g then g else acc.maxG
        CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 })).val.maxG ==
      or2U32Max) = false := by
    rw [hScan.1]; decide
  rw [hNotMax]
  simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
  refine ⟨by rw [hScan.1]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hScan.2.1, hScan.2.2, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl

private theorem witness_step19_alloc (rst : Or3ResetOut)
    (hGen : rst.nodes.graphGen = 2)
    (hConf : rst.nodes.confirmedCtrlEvents = 0)
    (hComp : rst.nodes.compositeControllable = false)
    (hHit : rst.nodes.graphDetHit = Binary32.one)
    (hSeen : rst.nodes.graphDetSeen = 0)
    (hEv : rst.nodes.diagNodeEvictions = 0)
    (hBk : rst.nodes.diagPlanBackups = 0)
    (hNodeGen : rst.nodes.nodeGen = Array.replicate (nStatesFor 2) (0 : UInt32))
    (hVExp : rst.nodes.nodeVExp = Array.replicate (nStatesFor 2) Binary32.zero)
    (hRVar : rst.nodes.nodeRVar = Array.replicate (nStatesFor 2) Binary32.zero)
    (hInQSz : rst.nodes.nodeInQ.size = nStatesFor 2)
    (hInQAll : Or2ArrayAll (· = (0 : UInt8)) rst.nodes.nodeInQ)
    (hInHead : rst.nodes.nodeInHead = Array.replicate (nStatesFor 2) (0 : UInt8))
    (hInEdges : rst.nodes.inEdges = Array.replicate (nStatesFor 2 * inDeg) Or3InEdge.empty)
    (hEdges : rst.edges = (or3Init or3WitnessWire).edges)
    (hKeySz : rst.nodes.nodeKey.size = nStatesFor 2) :
    let na := (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
      rst.nodes rst.edges rst.fifo.stepIdx witnessKeyA).val
    na.node = 1824 ∧
    na.nodes.graphGen = 2 ∧
    na.nodes.confirmedCtrlEvents = 0 ∧
    na.nodes.compositeControllable = false ∧
    na.nodes.graphDetHit = Binary32.one ∧
    na.nodes.graphDetSeen = 0 ∧
    na.nodes.diagNodeEvictions = 0 ∧
    na.nodes.diagPlanBackups = 0 ∧
    MatchesNode na.nodes 1824 witnessKeyA graphSnap20.nodeA ∧
    MatchesNode na.nodes 208 witnessKeyB graphSnap20.nodeB ∧
    MatchesEdge na.edges 3648 edgeSnapEmpty ∧
    MatchesEdge na.edges 3649 edgeSnapEmpty ∧
    MatchesEdge na.edges 416 edgeSnapEmpty ∧
    MatchesEdge na.edges 417 edgeSnapEmpty := by
  dsimp only
  unfold findOrAllocNodeCosted
  have hBase1824 : (witnessKeyA &&& (max 1 (Or3Config.forWire or3WitnessWire).nSets - 1).toUInt64).toNat %
      max 1 (Or3Config.forWire or3WitnessWire).nSets * nWays = 1824 :=
    witness_hashes_exact.2.2.2.2.2.2.2.2.1
  dsimp only
  rw [hBase1824]
  have hScan := scanNodeWays_way0 rst.nodes 1824 witnessKeyA false hGen
    (by rw [hNodeGen]; exact getU32_replicate_zero _ _)
    (fun h => by cases h)
    ⟨by rw [hNodeGen]; exact getU32_replicate_zero _ _,
     by rw [hNodeGen]; exact getU32_replicate_zero _ _,
     by rw [hNodeGen]; exact getU32_replicate_zero _ _⟩
  rw [hScan, CostedWith.ite_val]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, or3Bind_val, CostedWith.op_val]
  have hBumped : (if rst.nodes.graphGen ≤ satIncU32 (getU32 rst.nodes.nodeGen 1824)
      then satIncU32 (getU32 rst.nodes.nodeGen 1824) else rst.nodes.graphGen) = 2 := by
    rw [hGen, hNodeGen, getU32_replicate_zero]; decide
  have hClrIn := clearNodeInEdges_props rst.nodes.inEdges 1824
    (by rw [hInEdges, Array.size_replicate]) (by decide)
  have hInitEWf := (or3Init_wellFormed or3WitnessWire).edgesWf
  have hClrOut := clearNodeOutEdges_props rst.edges 1824
    (by rw [hEdges]; exact hInitEWf) (by decide)
  have hInitEEmpty : ∀ ei, ei < nEdgesFor 2 → MatchesEdge rst.edges ei edgeSnapEmpty := by
    intro ei _
    rw [hEdges]
    unfold or3Init or3InitCosted or3InitEdgesCosted
    simp only [or3Bind_val, CostedWith.op_val, or3ReplicateArrayCosted_val]
    exact ⟨getU16_replicate_zero _ _, getU32_replicate_zero _ _, getU8_replicate_zero _ _,
      getB32_replicate_zero _ _, getU8_replicate_zero _ _, getU64_replicate_zero _ _,
      getB32_replicate_zero _ _, getB32_replicate_zero _ _, getB32_replicate_zero _ _⟩
  have hLtNs : 1824 < nStatesFor 2 := by decide
  refine ⟨rfl, hGen, hConf, hComp, hHit, hSeen, hEv, hBk, ?_, ?_, hClrOut.1, hClrOut.2.1,
    hClrOut.2.2 416 (by decide) (by decide) _ (hInitEEmpty 416 (by decide)),
    hClrOut.2.2 417 (by decide) (by decide) _ (hInitEEmpty 417 (by decide))⟩
  · refine ⟨by rw [getU32_set_self _ 1824 _ (by rw [hNodeGen, Array.size_replicate]; exact hLtNs), hBumped]; rfl,
      fun _ => getU64_set_self _ 1824 _ (by rw [hKeySz]; exact hLtNs),
      ⟨by rw [getU32_set_ne _ 1824 1825 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _,
       by rw [getU32_set_ne _ 1824 1826 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _,
       by rw [getU32_set_ne _ 1824 1827 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _⟩,
      getB32_set_self _ 1824 _ (by rw [hVExp, Array.size_replicate]; exact hLtNs),
      getB32_set_self _ 1824 _ (by rw [hRVar, Array.size_replicate]; exact hLtNs),
      getU8_set_self _ 1824 _ (by rw [hInQSz]; exact hLtNs),
      Or.inl rfl,
      getU8_set_self _ 1824 _ (by rw [hInHead, Array.size_replicate]; exact hLtNs),
      by change (0 : UInt8) = if (Or3InEdge.empty == Or3InEdge.empty) = true then 0 else 1; rw [inEdgeEmpty_beq]; rfl,
      hClrIn.2.1 0 (by decide), fun k _ hk => hClrIn.2.1 k hk⟩
  · have hInQ208 : getU8 rst.nodes.nodeInQ 208 = 0 := by
      unfold getU8
      have h208 : 208 < rst.nodes.nodeInQ.size := by rw [hInQSz]; decide
      simp only [h208, ↓reduceDIte]
      exact hInQAll 208 h208
    refine ⟨(by rw [getU32_set_ne _ 1824 208 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _),
      (fun h => by cases h),
      ⟨(by rw [getU32_set_ne _ 1824 209 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _),
       (by rw [getU32_set_ne _ 1824 210 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _),
       (by rw [getU32_set_ne _ 1824 211 _ (by decide), hNodeGen]; exact getU32_replicate_zero _ _)⟩,
      (by rw [getB32_set_ne _ 1824 208 _ (by decide), hVExp]; exact getB32_replicate_zero _ _),
      (by rw [getB32_set_ne _ 1824 208 _ (by decide), hRVar]; exact getB32_replicate_zero _ _),
      (by rw [getU8_set_ne _ 1824 208 _ (by decide)]; exact hInQ208),
      Or.inl rfl,
      (by rw [getU8_set_ne _ 1824 208 _ (by decide), hInHead]; exact getU8_replicate_zero _ _),
      by change (0 : UInt8) = if (Or3InEdge.empty == Or3InEdge.empty) = true then 0 else 1; rw [inEdgeEmpty_beq]; rfl,
      (by rw [show 208 * inDeg = 208 * inDeg + 0 by rfl, hClrIn.2.2 208 0 (by decide) (by decide),
          hInEdges]; exact getInEdge_replicate_empty _ _),
      (fun k _ hk => by
        rw [hClrIn.2.2 208 k (by decide) hk, hInEdges]
        exact getInEdge_replicate_empty _ _)⟩

private theorem witness_step19_pre (st19 : Or3State)
    (hM19 : MatchesOr3Disc st19 (discSnapRun 19))
    (initNodes : Or3GraphNodes) (initEdges : Or3GraphEdges)
    (hNE19 : st19.nodes = initNodes ∧ st19.edges = initEdges)
    (rst : Or3ResetOut)
    (hRstEq : (resetGraphCosted (Or3Config.forWire or3WitnessWire)
      initNodes initEdges st19.fifo).val = rst)
    (hRstFifo : rst.fifo.hasPrevNode = false)
    (na : Or3NodeAllocOut)
    (hNaEq : (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
      rst.nodes rst.edges rst.fifo.stepIdx witnessKeyA).val = na) :
    (or3WitnessPreAt st19 19).state.nodes = na.nodes ∧
    (or3WitnessPreAt st19 19).state.edges = na.edges ∧
    (or3WitnessPreAt st19 19).state.fifo = rst.fifo ∧
    (or3WitnessPreAt st19 19).planActive = true ∧
    (or3WitnessPreAt st19 19).curNode = na.node := by
  have hStep19 : st19.fifo.stepIdx = 19 := by
    rw [hM19.stepIdx]; exact witness_disc_facts_extra.1
  have hDo19 : (decide (0 < 19) && st19.fifo.stepIdx != 0) = true := by
    rw [hStep19]; decide
  have hDo19D : (decide (0 < 19) && (discSnapRun 19).stepIdx != 0) = true := by
    rw [← hM19.stepIdx]; exact hDo19
  have hUpd19 := witness_updateStateChannels_sim st19 (discSnapRun 19) 19
    hM19 hDo19D (by rw [← discSnapRun_succ]; exact witness_disc_facts.1 20 (by omega))
  dsimp only at hUpd19
  have hCur19 : or3WitnessCurVal 19 = 100 := by decide
  have hDec19 : decide (0 < 19) = true := by decide
  have hToks19 : (or3WitnessCur (or3WitnessCurVal 19)).curToks =
      #[Or2PrevTok.mk 0 (or3WitnessCurVal 19)] := rfl
  have h19m1 : 19 - 1 = 18 := rfl
  generalize hU : (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
      or3WitnessChan.chans or3WitnessChan.nChans
      #[Or2PrevTok.mk 0 (or3WitnessCurVal 18)] #[Or2PrevTok.mk 0 (or3WitnessCurVal 19)]
      st19.fifo.stepIdx (or3WitnessAct 18) st19.disc).val = u19 at hUpd19
  have hHC19 : u19.2 = true := hUpd19.1.trans witness_disc_facts.2.2.2.2.1
  have hCh19 : u19.1.ctrlChans = #[0] := by
    rw [hUpd19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← discSnapRun_succ, witness_disc_facts.2.2.2.2.2.1]; rfl
  have hIn19 : (getCtrlChan u19.1.ctrl 0).inState = true := by
    rw [hUpd19.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← discSnapRun_succ, witness_disc_facts.2.2.2.2.2.1]
  have hAsh19 : u19.1.activeSetHash = witnessActiveHash := by
    rw [hUpd19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← discSnapRun_succ]; exact witness_disc_facts_extra.2
  have hNotEmp : u19.1.ctrlChans.isEmpty = false := by rw [hCh19]; rfl
  have hZKey : (computeStateKeyCosted or3WitnessChan.chans u19.1.ctrl
      (or3WitnessCur (or3WitnessCurVal 19)).curPresent
      (or3WitnessCur (or3WitnessCurVal 19)).curSlotVal
      u19.1.ctrlChans u19.1.activeSetHash).val = witnessKeyA := by
    have hK := witness_computeStateKey { st19 with disc := u19.1 } 100 hCh19 hIn19
      hUpd19.2.1 hAsh19 (Or.inl rfl)
    have h100Eq : ((100 : UInt64) == 100) = true := rfl
    simpa only [hCur19, h100Eq, ↓reduceIte] using hK
  have hNoPrev : (updatePlannerCosted (Or3Config.forWire or3WitnessWire) na.nodes na.edges
      rst.fifo na.node (or3WitnessRew 19)).val = ⟨na.nodes, na.edges, rst.fifo, false⟩ := by
    unfold updatePlannerCosted
    rw [hRstFifo]
    simp only [Bool.not_false, Bool.true_or, CostedWith.ite_val, ↓reduceIte, CostedWith.op_val]
  have hPreEq : ∃ d' qOut, or3WitnessPreAt st19 19 =
      { state := { disc := d', nodes := na.nodes, edges := na.edges, fifo := rst.fifo }
        qVals := qOut
        planActive := true
        curNode := na.node } := by
    unfold or3WitnessPreAt or3PrePlanCosted latchOverflowDisc
    simp only [hDo19, ↓reduceIte, or3Bind_val, CostedWith.ite_val]
    simp only [hDec19, ↓reduceIte]
    rw [hToks19, h19m1, hU, hHC19]
    simp only [↓reduceIte, CostedWith.op_val, hNE19.1, hNE19.2]
    simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte]
    rw [hZKey, hRstEq, hNaEq, hNoPrev]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  obtain ⟨_, _, hPre⟩ := hPreEq
  rw [hPre]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_step19_graph_of (st19 : Or3State)
    (hM19 : MatchesOr3Disc st19 (discSnapRun 19))
    (hM20 : MatchesOr3Disc (or3WitnessStepAt st19 19) (discSnapRun 20))
    (hNE19 : st19.nodes = (or3Init or3WitnessWire).nodes ∧
      st19.edges = (or3Init or3WitnessWire).edges) :
    MatchesOr3Graph (or3WitnessStepAt st19 19).nodes (or3WitnessStepAt st19 19).edges
      (or3WitnessStepAt st19 19).fifo graphSnap20 := by
  have hStep19 : st19.fifo.stepIdx = 19 := by
    rw [hM19.stepIdx]; exact witness_disc_facts_extra.1
  have hAct19 : or3WitnessAct 19 = 1 := by decide
  have hRst := witness_reset_pristine st19.fifo hM19.wf.fifoWf
  dsimp only at hRst
  have hKeySz :
      (resetGraphCosted (Or3Config.forWire or3WitnessWire)
        (or3Init or3WitnessWire).nodes (or3Init or3WitnessWire).edges st19.fifo).val.nodes.nodeKey.size =
      nStatesFor 2 :=
    (resetGraph_restores_invariants or3WitnessWire (satIncU64 st19.fifo.stepIdx)
      (or3Init or3WitnessWire).nodes (or3Init or3WitnessWire).edges st19.fifo
      (nodes_wf_mono (by
        have hZ : (or3Init or3WitnessWire).fifo.stepIdx = 0 := by
          unfold or3Init or3InitCosted or3InitFifoCosted
          simp only [or3Bind_val, CostedWith.op_val]
        rw [hZ]; exact Nat.zero_le _)
        (or3Init_wellFormed or3WitnessWire).nodesWf)
      (or3Init_wellFormed or3WitnessWire).edgesWf hM19.wf.fifoWf).1.nodeKeySize
  generalize hRstEq : (resetGraphCosted (Or3Config.forWire or3WitnessWire)
    (or3Init or3WitnessWire).nodes (or3Init or3WitnessWire).edges st19.fifo).val = rst at hRst hKeySz
  have hNaAll := witness_step19_alloc rst
    hRst.1 hRst.2.1 hRst.2.2.1 hRst.2.2.2.1 hRst.2.2.2.2.1 hRst.2.2.2.2.2.1 hRst.2.2.2.2.2.2.1
    hRst.2.2.2.2.2.2.2.1 hRst.2.2.2.2.2.2.2.2.1 hRst.2.2.2.2.2.2.2.2.2.1
    hRst.2.2.2.2.2.2.2.2.2.2.1 hRst.2.2.2.2.2.2.2.2.2.2.2.1 hRst.2.2.2.2.2.2.2.2.2.2.2.2.1
    hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hKeySz
  dsimp only at hNaAll
  generalize hNaEq : (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
    rst.nodes rst.edges rst.fifo.stepIdx witnessKeyA).val = na at hNaAll
  have hPre19 := witness_step19_pre st19 hM19 (or3Init or3WitnessWire).nodes
    (or3Init or3WitnessWire).edges hNE19 rst hRstEq
    (by rw [hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]) na hNaEq
  have hPost20 :
      (or3WitnessStepAt st19 19).nodes = (or3WitnessPreAt st19 19).state.nodes ∧
      (or3WitnessStepAt st19 19).edges = (or3WitnessPreAt st19 19).state.edges ∧
      (or3WitnessStepAt st19 19).fifo =
        { (or3WitnessPreAt st19 19).state.fifo with
          stepIdx := 20, hasPrevNode := true, prevNode := 1824,
          prevNodeGen := 2, prevActPlan := 1, prevScalBuf := #[] } := by
    unfold or3WitnessStepAt or3PostStepCosted
    rw [or3Bind_val, CostedWith.op_val]
    dsimp only
    rw [hPre19.2.2.2.1, hPre19.2.2.2.2, hNaAll.1, hAct19]
    have hCan : (true && decide ((1824 : UInt16).toNat < (Or3Config.forWire or3WitnessWire).nStates) &&
        decide (1 < (Or3Config.forWire or3WitnessWire).actCount)) = true := by decide
    rw [hCan]
    simp only [↓reduceIte]
    have hGen1824 : getU32 (or3WitnessPreAt st19 19).state.nodes.nodeGen 1824 = 2 := by
      rw [hPre19.1]; exact hNaAll.2.2.2.2.2.2.2.2.1.gen
    have hInc19 : satIncU64 (or3WitnessPreAt st19 19).state.fifo.stepIdx = 20 := by
      rw [hPre19.2.2.1, hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hStep19]; decide
    have hU1824 : (1824 : UInt16).toNat = 1824 := rfl
    refine ⟨trivial, trivial, ?_⟩
    rw [hInc19, hU1824, hGen1824]; rfl
  obtain ⟨hP20N, hP20E, hP20F⟩ := hPost20
  obtain ⟨hPreN, hPreE, hPreF, _, _⟩ := hPre19
  obtain ⟨_, hNaGen, hNaConf, hNaComp, hNaHit, hNaSeen, hNaEv, hNaBk,
    hNaA, hNaB, hNaE0, hNaE1, hNaE2, hNaE3⟩ := hNaAll
  have hNWf20 := nodes_wf_mono (satIncU64_le _) hM20.wf.nodesWf
  have hEWf20 := hM20.wf.edgesWf
  have hFWf20 := hM20.wf.fifoWf
  rw [hP20N, hPreN] at hNWf20 ⊢
  rw [hP20E, hPreE] at hEWf20 ⊢
  rw [hP20F] at hNWf20 hFWf20 ⊢
  refine ⟨hNWf20, hEWf20, hFWf20, rfl,
    hNaGen, hNaConf, hNaComp, hNaHit, hNaSeen, hNaEv, hNaBk,
    hNaA, hNaB, Or.inl rfl, Or.inl rfl,
    hNaE0, hNaE1, hNaE2, hNaE3,
    ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, rfl⟩,
    ⟨by rw [hPreF, hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
     by rw [hPreF, hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
     by rw [hPreF, hRst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
     by decide, rfl, rfl, fun h => by simp [graphSnap20, fifoSnapEmpty] at h,
     fun h => by simp [graphSnap20, fifoSnapEmpty] at h,
     fun h => by simp [graphSnap20, fifoSnapEmpty] at h,
     fun h => by simp [graphSnap20, fifoSnapEmpty] at h,
     fun h => by simp [graphSnap20, fifoSnapEmpty] at h,
     fun h => by simp [graphSnap20, fifoSnapEmpty] at h⟩,
    rfl, rfl, fun _ => rfl, fun _ => Or.inl rfl, rfl, by decide⟩

private theorem witness_step19_graph :
    MatchesOr3Graph (or3WitnessRun 20).nodes (or3WitnessRun 20).edges
      (or3WitnessRun 20).fifo graphSnap20 := by
  rw [or3WitnessRun_succ 19]
  exact witness_step19_graph_of (or3WitnessRun 19)
    (witness_disc_run_matches 19 (by omega))
    (by rw [← or3WitnessRun_succ 19]; exact witness_disc_run_matches 20 (by omega))
    (witness_idle_graph_until19 19 (by omega))

private theorem matchesEdge_get (edges : Or3GraphEdges) (nodes : Or3GraphNodes)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (a : Nat)
    (hu : u = 1824 ∨ u = 208) (ha : a = 0 ∨ a = 1) :
    MatchesEdge edges (u.toNat * 2 + a) (getEdgeSnap gs u a) := by
  rcases hu with rfl | rfl <;> rcases ha with rfl | rfl
  · exact hG.eA0
  · exact hG.eA1
  · exact hG.eB0
  · exact hG.eB1

private theorem matchesNode_get (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (hu : u = 1824 ∨ u = 208) :
    MatchesNode nodes u.toNat (if u == 1824 then witnessKeyA else witnessKeyB)
      (getNodeSnap gs u) := by
  rcases hu with rfl | rfl
  · exact hG.nodeA
  · exact hG.nodeB

private theorem evalEdgeExp_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (a : Nat)
    (hu : u = 1824 ∨ u = 208) (ha : a = 0 ∨ a = 1) :
    evalEdgeExp (Or3Config.forWire or3WitnessWire) nodes edges fifo.stepIdx u a =
      snapEvalEdgeExp gs u a := by
  have hE := matchesEdge_get edges nodes fifo gs hG u a hu ha
  have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  have hInBounds :
      (decide ((Or3Config.forWire or3WitnessWire).nStates ≤ u.toNat) ||
        decide ((Or3Config.forWire or3WitnessWire).actCount ≤ a)) = false := by
    rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
  unfold evalEdgeExp snapEvalEdgeExp
  rw [hInBounds, hAct2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hE.visits, hE.lastStep, hG.stepIdx, hE.hasNext, hE.detProb]
  by_cases hH : (getEdgeSnap gs u a).hasNext != 0 && !(getEdgeSnap gs u a).detProb.less or3DetThresh
  · simp only [hH, ↓reduceIte, hE.nxt, hE.nxtGen, hG.graphGen]
    have hNxtDom : (getEdgeSnap gs u a).nxt = 1824 ∨ (getEdgeSnap gs u a).nxt = 208 := by
      have hNz : (getEdgeSnap gs u a).hasNext ≠ 0 :=
        bne_iff_ne.mp (Bool.and_eq_true_iff.mp hH).1
      rcases hu with rfl | rfl <;> rcases ha with rfl | rfl
      · exact Or.inl (hG.eNextDom.1 hNz)
      · exact Or.inr (hG.eNextDom.2.1 hNz)
      · exact Or.inl (hG.eNextDom.2.2.1 hNz)
      · exact absurd hG.eNextDom.2.2.2 hNz
    have hNxt := matchesNode_get nodes edges fifo gs hG (getEdgeSnap gs u a).nxt hNxtDom
    rw [hNxt.gen, hNxt.vExp]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]

private theorem recomputeNodeVExp_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (hu : u = 1824 ∨ u = 208) :
    (recomputeNodeVExpCosted (Or3Config.forWire or3WitnessWire) nodes edges fifo.stepIdx u).val =
      snapRecomputeVExp gs u := by
  unfold recomputeNodeVExpCosted snapRecomputeVExp
  rw [or3FoldNatCosted_of_eq_two _ (rfl : (Or3Config.forWire or3WitnessWire).actCount = 2),
    CostedWith.op_val, CostedWith.op_val,
    evalEdgeExp_sim nodes edges fifo gs hG u 0 hu (Or.inl rfl),
    evalEdgeExp_sim nodes edges fifo gs hG u 1 hu (Or.inr rfl)]

private theorem backupEdge_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (a : Nat)
    (hu : u = 1824 ∨ u = 208) (ha : a = 0 ∨ a = 1) :
    let out := (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes edges u a).val
    let snap := snapBackupEdge gs u a
    out.maxDiff = snap.2 ∧
    MatchesOr3Graph nodes out.edges fifo snap.1 := by
  dsimp only
  have hE := matchesEdge_get edges nodes fifo gs hG u a hu ha
  have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  have hScal0 : (Or3Config.forWire or3WitnessWire).scalCount = 0 := rfl
  have hInBounds :
      (decide ((Or3Config.forWire or3WitnessWire).nStates ≤ u.toNat) ||
        decide ((Or3Config.forWire or3WitnessWire).actCount ≤ a)) = false := by
    rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
  unfold backupEdgeCosted snapBackupEdge
  rw [CostedWith.ite_val, hInBounds, hAct2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hE.rVar, hE.r0, hE.nxt, hE.nxtGen, hE.hasNext, hE.detProb, hG.graphGen]
  have hCandEq :
      ((getEdgeSnap gs u a).hasNext != 0 && !(getEdgeSnap gs u a).detProb.less or3DetThresh &&
      (getEdgeSnap gs u a).nxt != u &&
      getU32 nodes.nodeGen (getEdgeSnap gs u a).nxt.toNat == (getEdgeSnap gs u a).nxtGen &&
      decide ((2 : UInt32) ≤ getU32 nodes.nodeGen (getEdgeSnap gs u a).nxt.toNat)) =
      ((getEdgeSnap gs u a).hasNext != 0 && !(getEdgeSnap gs u a).detProb.less or3DetThresh &&
      (getEdgeSnap gs u a).nxt != u &&
      (if (getNodeSnap gs (getEdgeSnap gs u a).nxt).live = true then (2 : UInt32) else 0) ==
        (getEdgeSnap gs u a).nxtGen &&
      decide ((2 : UInt32) ≤
        if (getNodeSnap gs (getEdgeSnap gs u a).nxt).live = true then (2 : UInt32) else 0)) := by
    by_cases hH : (getEdgeSnap gs u a).hasNext != 0
    · have hNz : (getEdgeSnap gs u a).hasNext ≠ 0 := bne_iff_ne.mp hH
      have hNxtDom : (getEdgeSnap gs u a).nxt = 1824 ∨ (getEdgeSnap gs u a).nxt = 208 := by
        rcases hu with rfl | rfl <;> rcases ha with rfl | rfl
        · exact Or.inl (hG.eNextDom.1 hNz)
        · exact Or.inr (hG.eNextDom.2.1 hNz)
        · exact Or.inl (hG.eNextDom.2.2.1 hNz)
        · exact absurd hG.eNextDom.2.2.2 hNz
      have hNxt := matchesNode_get nodes edges fifo gs hG (getEdgeSnap gs u a).nxt hNxtDom
      rw [hNxt.gen]
    · simp [hH]
  have hV0 :
      (CostedWith.ite
        ((getEdgeSnap gs u a).hasNext != 0 && !(getEdgeSnap gs u a).detProb.less or3DetThresh &&
         (getEdgeSnap gs u a).nxt != u &&
         getU32 nodes.nodeGen (getEdgeSnap gs u a).nxt.toNat == (getEdgeSnap gs u a).nxtGen &&
         decide ((2 : UInt32) ≤ getU32 nodes.nodeGen (getEdgeSnap gs u a).nxt.toNat))
        (fun _ =>
          CostedWith.bind (evalNodeV0Costed 2 edges (getEdgeSnap gs u a).nxt) fun v0 =>
            CostedWith.op .backup (or2Widen v0))
        (fun _ => CostedWith.op .backup PortableTrig.zero64)).val =
      if ((getEdgeSnap gs u a).hasNext != 0 && !(getEdgeSnap gs u a).detProb.less or3DetThresh &&
          (getEdgeSnap gs u a).nxt != u &&
          (if (getNodeSnap gs (getEdgeSnap gs u a).nxt).live = true then (2 : UInt32) else 0) ==
            (getEdgeSnap gs u a).nxtGen &&
          decide ((2 : UInt32) ≤
            if (getNodeSnap gs (getEdgeSnap gs u a).nxt).live = true then (2 : UInt32) else 0)) = true
      then
        let q0 := (getEdgeSnap gs (getEdgeSnap gs u a).nxt 0).q0
        let q1 := (getEdgeSnap gs (getEdgeSnap gs u a).nxt 1).q0
        or2Widen (if q0.less q1 then q1 else q0)
      else PortableTrig.zero64 := by
    rw [CostedWith.ite_val, hCandEq]
    cases hV : ((getEdgeSnap gs u a).hasNext != 0 && !(getEdgeSnap gs u a).detProb.less or3DetThresh &&
        (getEdgeSnap gs u a).nxt != u &&
        (if (getNodeSnap gs (getEdgeSnap gs u a).nxt).live = true then (2 : UInt32) else 0) ==
          (getEdgeSnap gs u a).nxtGen &&
        decide ((2 : UInt32) ≤
          if (getNodeSnap gs (getEdgeSnap gs u a).nxt).live = true then (2 : UInt32) else 0))
    · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
    · simp only [↓reduceIte]
      have hNz : (getEdgeSnap gs u a).hasNext ≠ 0 :=
        bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hV).1).1).1).1
      have hNxtDom : (getEdgeSnap gs u a).nxt = 1824 ∨ (getEdgeSnap gs u a).nxt = 208 := by
        rcases hu with rfl | rfl <;> rcases ha with rfl | rfl
        · exact Or.inl (hG.eNextDom.1 hNz)
        · exact Or.inr (hG.eNextDom.2.1 hNz)
        · exact Or.inl (hG.eNextDom.2.2.1 hNz)
        · exact absurd hG.eNextDom.2.2.2 hNz
      have hC0 := matchesEdge_get edges nodes fifo gs hG (getEdgeSnap gs u a).nxt 0 hNxtDom (Or.inl rfl)
      have hC1 := matchesEdge_get edges nodes fifo gs hG (getEdgeSnap gs u a).nxt 1 hNxtDom (Or.inr rfl)
      rw [or3Bind_val, CostedWith.op_val]
      unfold evalNodeV0Costed
      rw [or3FoldNatCosted_one, CostedWith.op_val]
      simp only [Nat.add_zero] at hC0
      rw [hC0.q0, hC1.q0]
  rw [or3Bind_val, hV0, or3Bind_val, CostedWith.op_val, hE.q0]
  unfold backupEdgeScalarsFieldsCosted
  rw [or3FoldNatCosted_of_eq_zero _ hScal0]
  refine ⟨rfl, ?_⟩
  have hQ0Sz : edges.edgeQ0.size = nEdgesFor 2 := hG.eWf.edgeQ0Size
  have hMod : ∀ newQ ei' es', MatchesEdge edges ei' es' → ei' ≠ u.toNat * 2 + a →
      MatchesEdge { edges with edgeQ0 := setB32 edges.edgeQ0 (u.toNat * 2 + a) newQ } ei' es' :=
    fun _ ei' es' hEs hne =>
      ⟨hEs.nxt, hEs.nxtGen, hEs.hasNext, hEs.detProb, hEs.visits, hEs.lastStep,
       hEs.r0, hEs.rVar, by rw [getB32_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.q0⟩
  have hModSelf : ∀ newQ, u.toNat * 2 + a < nEdgesFor 2 →
      MatchesEdge { edges with edgeQ0 := setB32 edges.edgeQ0 (u.toNat * 2 + a) newQ }
        (u.toNat * 2 + a) { getEdgeSnap gs u a with q0 := newQ } := fun newQ hlt =>
    ⟨hE.nxt, hE.nxtGen, hE.hasNext, hE.detProb, hE.visits, hE.lastStep,
     hE.r0, hE.rVar, getB32_set_self _ _ _ (by rw [hQ0Sz]; exact hlt)⟩
  have hEWfMod : ∀ newQ, newQ.Finite →
      Or3EdgesWellFormed or3WitnessWire
        { edges with edgeQ0 := setB32 edges.edgeQ0 (u.toNat * 2 + a) newQ } := fun _ hFin =>
    { hG.eWf with
      edgeQ0Size := (setB32_size _ _ _).trans hG.eWf.edgeQ0Size
      edgeQ0Finite := or2ArrayAll_setB32 hG.eWf.edgeQ0Finite _ hFin }
  rcases hu with rfl | rfl <;> rcases ha with rfl | rfl
  · exact { hG with
      eWf := hEWfMod _ (or3ProjectWeight_finite _)
      eA0 := hModSelf _ (by decide)
      eA1 := hMod _ 3649 _ hG.eA1 (by decide)
      eB0 := hMod _ 416 _ hG.eB0 (by decide)
      eB1 := hMod _ 417 _ hG.eB1 (by decide) }
  · exact { hG with
      eWf := hEWfMod _ (or3ProjectWeight_finite _)
      eA0 := hMod _ 3648 _ hG.eA0 (by decide)
      eA1 := hModSelf _ (by decide)
      eB0 := hMod _ 416 _ hG.eB0 (by decide)
      eB1 := hMod _ 417 _ hG.eB1 (by decide) }
  · exact { hG with
      eWf := hEWfMod _ (or3ProjectWeight_finite _)
      eA0 := hMod _ 3648 _ hG.eA0 (by decide)
      eA1 := hMod _ 3649 _ hG.eA1 (by decide)
      eB0 := hModSelf _ (by decide)
      eB1 := hMod _ 417 _ hG.eB1 (by decide) }
  · exact { hG with
      eWf := hEWfMod _ (or3ProjectWeight_finite _)
      eA0 := hMod _ 3648 _ hG.eA0 (by decide)
      eA1 := hMod _ 3649 _ hG.eA1 (by decide)
      eB0 := hMod _ 416 _ hG.eB0 (by decide)
      eB1 := hModSelf _ (by decide) }

private theorem setNodeVExp_preserves_graph (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (hu : u = 1824 ∨ u = 208)
    (vNew : Binary32) (hv : Nonneg32 vNew) :
    MatchesOr3Graph { nodes with nodeVExp := setB32 nodes.nodeVExp u.toNat vNew }
      edges fifo (setNodeSnap gs u { getNodeSnap gs u with vExp := vNew }) := by
  have hNWf' : Or3NodesWellFormed or3WitnessWire (satIncU64 fifo.stepIdx)
      { nodes with nodeVExp := setB32 nodes.nodeVExp u.toNat vNew } :=
    { hG.nWf with
      nodeVExpSize := (setB32_size _ _ _).trans hG.nWf.nodeVExpSize
      nodeVExpNonneg := or2ArrayAll_setB32 hG.nWf.nodeVExpNonneg _ hv }
  rcases hu with rfl | rfl
  · exact { hG with
      nWf := hNWf'
      nodeA := { hG.nodeA with
        vExp := getB32_set_self _ 1824 _ (by rw [hG.nWf.nodeVExpSize]; decide) }
      nodeB := { hG.nodeB with
        vExp := by
          change getB32 (setB32 nodes.nodeVExp 1824 vNew) 208 = _
          rw [getB32_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.vExp } }
  · exact { hG with
      nWf := hNWf'
      nodeA := { hG.nodeA with
        vExp := by
          change getB32 (setB32 nodes.nodeVExp 208 vNew) 1824 = _
          rw [getB32_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.vExp }
      nodeB := { hG.nodeB with
        vExp := getB32_set_self _ 208 _ (by rw [hG.nWf.nodeVExpSize]; decide) } }

private theorem pushFifo_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16) (hu : u = 1824 ∨ u = 208) :
    let out := (pushFifoCosted (Or3Config.forWire or3WitnessWire) nodes fifo u).val
    MatchesOr3Graph out.nodes edges out.fifo (snapPushFifo gs u) := by
  dsimp only
  have hP := pushFifo_preserves_wf or3WitnessWire (satIncU64 fifo.stepIdx) nodes fifo u hG.nWf hG.fWf
  have hN := matchesNode_get nodes edges fifo gs hG u hu
  have hULt : decide ((Or3Config.forWire or3WitnessWire).nStates ≤ u.toNat) = false := by
    rcases hu with rfl | rfl <;> decide
  unfold pushFifoCosted snapPushFifo
  rw [hULt, hN.inQ, hG.fifo.count]
  simp only [Bool.false_or]
  split
  · rw [CostedWith.op_val]; exact hG
  · rename_i hNoSkip
    have hP' : Or3NodesWellFormed or3WitnessWire (satIncU64 fifo.stepIdx)
          { nodes with nodeInQ := setU8 nodes.nodeInQ u.toNat 1 } ∧
        Or3FifoWellFormed or3WitnessWire
          { fifo with
            fifoQ := setU16 fifo.fifoQ (fifo.fifoTail.toNat % qCap) u
            fifoTail := ((fifo.fifoTail.toNat % qCap + 1) % qCap).toUInt32
            fifoCount := fifo.fifoCount + 1 } := by
      dsimp only at hP
      unfold pushFifoCosted at hP
      rw [hULt, hN.inQ, hG.fifo.count] at hP
      simp only [Bool.false_or] at hP
      rw [ite_eq_right hNoSkip, CostedWith.op_val] at hP
      exact ⟨hP.1, hP.2.1⟩
    rw [CostedWith.op_val]
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Classical.not_not,
      Nat.not_le] at hNoSkip
    obtain ⟨hInQ0, hCntLt⟩ := hNoSkip
    have hInQSum : gs.fifo.count.toNat = gs.nodeA.inQ.toNat + gs.nodeB.inQ.toNat := hG.fifo.countEq
    have hCntLe1 : gs.fifo.count.toNat ≤ 1 := by
      rcases hu with rfl | rfl
      · change gs.nodeA.inQ = 0 at hInQ0
        rcases hG.nodeB.inQDom with hB | hB <;> rw [hInQ0, hB] at hInQSum <;> simp at hInQSum <;> omega
      · change gs.nodeB.inQ = 0 at hInQ0
        rcases hG.nodeA.inQDom with hA | hA <;> rw [hInQ0, hA] at hInQSum <;> simp at hInQSum <;> omega
    have hCntAdd : (gs.fifo.count + 1).toNat = gs.fifo.count.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]; omega
    have hTailLt : gs.fifo.tail.toNat % qCap < fifo.fifoQ.size := by
      rw [hG.fWf.fifoQSize]; exact Nat.mod_lt _ (by decide)
    have hTailMod : gs.fifo.tail.toNat % qCap = (gs.fifo.head.toNat + gs.fifo.count.toNat) % qCap := by
      rw [hG.fifo.tailEq, Nat.mod_mod]
    have hNewTail : (((gs.fifo.tail.toNat % qCap + 1) % qCap).toUInt32).toNat =
        (gs.fifo.head.toNat + (gs.fifo.count + 1).toNat) % qCap := by
      rw [Nat.toUInt32, UInt32.toNat_ofNat', hCntAdd]
      have hModLt : (gs.fifo.tail.toNat % qCap + 1) % qCap < 2 ^ 32 :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt hModLt, hTailMod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hFifoMatch : ∀ inQA' inQB',
        (gs.fifo.count + 1).toNat = inQA'.toNat + inQB'.toNat →
        (if u == 1824 then inQA' = 1 ∧ inQB' = gs.nodeB.inQ
         else inQA' = gs.nodeA.inQ ∧ inQB' = 1) →
        MatchesFifo
          { fifo with
            fifoQ := setU16 fifo.fifoQ (fifo.fifoTail.toNat % qCap) u
            fifoTail := ((fifo.fifoTail.toNat % qCap + 1) % qCap).toUInt32
            fifoCount := fifo.fifoCount + 1 }
          { head := gs.fifo.head
            tail := ((gs.fifo.tail.toNat % qCap + 1) % qCap).toUInt32
            count := gs.fifo.count + 1
            q0 := if gs.fifo.count == 0 then u else gs.fifo.q0
            q1 := if gs.fifo.count == 1 then u else gs.fifo.q1 }
          inQA' inQB' := fun inQA' inQB' hSum' hUpdInQ => by
      rw [hG.fifo.tail, hG.fifo.count]
      refine ⟨hG.fifo.head, rfl, rfl, hG.fifo.headLt, hNewTail, hSum', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        by_cases hC0 : gs.fifo.count == 0
        · simp only [hC0, ↓reduceIte]
          have hC0N : gs.fifo.count.toNat = 0 := by rw [beq_iff_eq.mp hC0]; rfl
          have hHeadEqTail : gs.fifo.head.toNat % qCap = gs.fifo.tail.toNat % qCap := by
            rw [hTailMod, hC0N, Nat.add_zero]
          rw [← hHeadEqTail]
          exact getU16_set_self _ _ _ (by rw [hHeadEqTail]; exact hTailLt)
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte]
          have hC1N : gs.fifo.count.toNat = 1 := by
            have hNe0 : gs.fifo.count.toNat ≠ 0 := fun h0 =>
              hC0 (beq_iff_eq.mpr (UInt32.toNat_inj.mp h0))
            omega
          have hNeIdx : gs.fifo.tail.toNat % qCap ≠ gs.fifo.head.toNat % qCap := by
            rw [hTailMod, hC1N]
            have hHLt := hG.fifo.headLt
            unfold qCap at *; omega
          rw [getU16_set_ne _ _ _ _ hNeIdx]
          exact hG.fifo.q0 (by omega)
      · intro hGe2
        dsimp only at hGe2
        have hC1N : gs.fifo.count.toNat = 1 := by omega
        have hC1 : gs.fifo.count == 1 := beq_iff_eq.mpr (UInt32.toNat_inj.mp hC1N)
        simp only [hC1, ↓reduceIte]
        rw [hTailMod, hC1N]
        exact getU16_set_self _ _ _ (by rw [← hC1N, ← hTailMod]; exact hTailLt)
      · intro _
        by_cases hC0 : gs.fifo.count == 0
        · simp only [hC0, ↓reduceIte]; exact hu
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte]
          have hNe0 : gs.fifo.count.toNat ≠ 0 := fun h0 =>
            hC0 (beq_iff_eq.mpr (UInt32.toNat_inj.mp h0))
          exact hG.fifo.q0Dom (by omega)
      · intro hGe2
        dsimp only at hGe2
        have hC1N : gs.fifo.count.toNat = 1 := by omega
        have hC1 : gs.fifo.count == 1 := beq_iff_eq.mpr (UInt32.toNat_inj.mp hC1N)
        simp only [hC1, ↓reduceIte]; exact hu
      · intro _
        by_cases hC0 : gs.fifo.count == 0
        · simp only [hC0, ↓reduceIte]
          rcases hu with rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte] at hUpdInQ ⊢
            exact hUpdInQ.1
          · have hNe : ((208 : UInt16) == 1824) = false := rfl
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hUpdInQ ⊢
            exact hUpdInQ.2
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte]
          have hC1N : gs.fifo.count.toNat = 1 := by
            have hNe0 : gs.fifo.count.toNat ≠ 0 := fun h0 =>
              hC0 (beq_iff_eq.mpr (UInt32.toNat_inj.mp h0))
            omega
          have hOld := hG.fifo.q0InQ (by omega)
          rcases hu with rfl | rfl
          · change gs.nodeA.inQ = 0 at hInQ0
            simp only [beq_self_eq_true, ↓reduceIte] at hUpdInQ
            rcases hG.fifo.q0Dom (by omega) with hQ | hQ
            · rw [hQ] at hOld; simp [hInQ0] at hOld
            · rw [hQ] at hOld ⊢
              have hNe : ((208 : UInt16) == 1824) = false := rfl
              simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hOld ⊢
              exact hUpdInQ.2.trans hOld
          · change gs.nodeB.inQ = 0 at hInQ0
            have hNe : ((208 : UInt16) == 1824) = false := rfl
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hUpdInQ
            rcases hG.fifo.q0Dom (by omega) with hQ | hQ
            · rw [hQ] at hOld ⊢
              simp only [beq_self_eq_true, ↓reduceIte] at hOld ⊢
              exact hUpdInQ.1.trans hOld
            · rw [hQ] at hOld; simp [hInQ0] at hOld
      · intro hGe2
        dsimp only at hGe2
        have hC1N : gs.fifo.count.toNat = 1 := by omega
        have hC1 : gs.fifo.count == 1 := beq_iff_eq.mpr (UInt32.toNat_inj.mp hC1N)
        simp only [hC1, ↓reduceIte]
        have hNotC0 : (gs.fifo.count == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hC1N; cases hC1N
        simp only [hNotC0, Bool.false_eq_true, ↓reduceIte]
        have hOld := hG.fifo.q0InQ (by omega)
        rcases hu with rfl | rfl
        · change gs.nodeA.inQ = 0 at hInQ0
          have hNeQ0 : (1824 : UInt16) ≠ gs.fifo.q0 := by
            intro heq; rw [← heq] at hOld; simp [hInQ0] at hOld
          refine ⟨?_, hNeQ0⟩
          simp only [beq_self_eq_true, ↓reduceIte] at hUpdInQ ⊢
          exact hUpdInQ.1
        · change gs.nodeB.inQ = 0 at hInQ0
          have hNeQ0 : (208 : UInt16) ≠ gs.fifo.q0 := by
            intro heq; rw [← heq] at hOld; simp [hInQ0] at hOld
          refine ⟨?_, hNeQ0⟩
          have hNe : ((208 : UInt16) == 1824) = false := rfl
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hUpdInQ ⊢
          exact hUpdInQ.2
    rcases hu with rfl | rfl
    · change gs.nodeA.inQ = 0 at hInQ0
      refine { hG with
        nWf := hP'.1
        fWf := hP'.2
        nodeA := { hG.nodeA with
          inQ := getU8_set_self _ 1824 _ (by rw [hG.nWf.nodeInQSize]; decide)
          inQDom := Or.inr rfl }
        nodeB := { hG.nodeB with
          inQ := by
            change getU8 (setU8 nodes.nodeInQ 1824 1) 208 = gs.nodeB.inQ
            rw [getU8_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.inQ }
        fifo := hFifoMatch 1 gs.nodeB.inQ (by rw [hCntAdd, hInQSum, hInQ0]; simp [Nat.add_comm])
          ⟨rfl, rfl⟩ }
    · change gs.nodeB.inQ = 0 at hInQ0
      refine { hG with
        nWf := hP'.1
        fWf := hP'.2
        nodeA := { hG.nodeA with
          inQ := by
            change getU8 (setU8 nodes.nodeInQ 208 1) 1824 = gs.nodeA.inQ
            rw [getU8_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.inQ }
        nodeB := { hG.nodeB with
          inQ := getU8_set_self _ 208 _ (by rw [hG.nWf.nodeInQSize]; decide)
          inQDom := Or.inr rfl }
        fifo := hFifoMatch gs.nodeA.inQ 1 (by rw [hCntAdd, hInQSum, hInQ0]; simp)
          ⟨rfl, rfl⟩ }

private theorem fifoOnePop_sim (acc : Or3BackupAcc) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph acc.nodes acc.edges acc.fifo gs) :
    let stepF : Or3BackupAcc → CostedWith Or3Site Or3BackupAcc := fun a =>
      CostedWith.ite (a.fifo.fifoCount == 0)
        (fun _ => CostedWith.op .backup a)
        (fun _ =>
          let { nodes := nd, edges := ed, fifo := ff } := a
          let headIdx := ff.fifoHead.toNat % qCap
          let v := getU16 ff.fifoQ headIdx
          let nextHead := ((headIdx + 1) % qCap).toUInt32
          let ff1 : Or3FifoAndPrev :=
            { ff with fifoHead := nextHead, fifoCount := ff.fifoCount - 1 }
          let nd1 : Or3GraphNodes := { nd with nodeInQ := setU8 nd.nodeInQ v.toNat 0 }
          let vGen := getU32 nd1.nodeGen v.toNat
          CostedWith.ite
            (decide ((Or3Config.forWire or3WitnessWire).nStates ≤ v.toNat) ||
              decide (vGen < nd1.graphGen))
            (fun _ => CostedWith.op .backup ⟨nd1, ed, ff1⟩)
            (fun _ =>
              let nd2 := { nd1 with diagPlanBackups := satIncU64 nd1.diagPlanBackups }
              or3FoldNatCosted inDeg (Or3BackupAcc.mk nd2 ed ff1) fun innerAcc i =>
                backupOneInEdgeCosted (Or3Config.forWire or3WitnessWire) v vGen innerAcc i))
    let out := (stepF acc).val
    MatchesOr3Graph out.nodes out.edges out.fifo (snapFifoOnePop gs) := by
  dsimp only
  unfold snapFifoOnePop
  rw [CostedWith.ite_val, hG.fifo.count]
  cases hC0 : (gs.fifo.count == 0) with
  | true =>
    simp only [↓reduceIte, CostedWith.op_val]
    exact hG
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hGe1 : 1 ≤ gs.fifo.count.toNat := by
      have hNe0 : gs.fifo.count.toNat ≠ 0 := fun h => by
        rw [beq_iff_eq.mpr (UInt32.toNat_inj.mp h)] at hC0; cases hC0
      omega
    have hCntLe2 : gs.fifo.count.toNat ≤ 2 := by
      have hS := hG.fifo.countEq
      rcases hG.nodeA.inQDom with hA | hA <;> rcases hG.nodeB.inQDom with hB | hB <;>
        rw [hA, hB] at hS <;> simp at hS <;> omega
    have hV : getU16 acc.fifo.fifoQ (acc.fifo.fifoHead.toNat % qCap) = gs.fifo.q0 := by
      rw [hG.fifo.head]; exact hG.fifo.q0 hGe1
    have hVDom : gs.fifo.q0 = 1824 ∨ gs.fifo.q0 = 208 := hG.fifo.q0Dom hGe1
    have hVLt : decide ((Or3Config.forWire or3WitnessWire).nStates ≤ gs.fifo.q0.toNat) = false := by
      rcases hVDom with h | h <;> rw [h] <;> decide
    have hVN := matchesNode_get acc.nodes acc.edges acc.fifo gs hG gs.fifo.q0 hVDom
    have hVInQ : (if gs.fifo.q0 == 1824 then gs.nodeA.inQ else gs.nodeB.inQ) = 1 :=
      hG.fifo.q0InQ hGe1
    have hCntSub : (gs.fifo.count - 1).toNat = gs.fifo.count.toNat - 1 := by
      have h1Le : (1 : UInt32) ≤ gs.fifo.count := UInt32.le_iff_toNat_le.mpr hGe1
      rw [UInt32.toNat_sub_of_le _ _ h1Le, UInt32.toNat_one]
    have hNextHeadVal : (((gs.fifo.head.toNat % qCap + 1) % qCap).toUInt32).toNat =
        (gs.fifo.head.toNat + 1) % qCap := by
      rw [Nat.toUInt32, UInt32.toNat_ofNat']
      have hModLt : (gs.fifo.head.toNat % qCap + 1) % qCap < 2 ^ 32 :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt hModLt, Nat.mod_eq_of_lt hG.fifo.headLt]
    have hNextHeadLt : (((gs.fifo.head.toNat % qCap + 1) % qCap).toUInt32).toNat < qCap := by
      rw [hNextHeadVal]; exact Nat.mod_lt _ (by decide)
    have hNewTail : gs.fifo.tail.toNat =
        ((((gs.fifo.head.toNat % qCap + 1) % qCap).toUInt32).toNat +
          (gs.fifo.count - 1).toNat) % qCap := by
      rw [hNextHeadVal, hCntSub, hG.fifo.tailEq, Nat.mod_add_mod]
      congr 1; omega
    let ff1 : Or3FifoAndPrev :=
      { acc.fifo with
        fifoHead := ((acc.fifo.fifoHead.toNat % qCap + 1) % qCap).toUInt32
        fifoCount := acc.fifo.fifoCount - 1 }
    let nd1 : Or3GraphNodes :=
      { acc.nodes with nodeInQ := setU8 acc.nodes.nodeInQ gs.fifo.q0.toNat 0 }
    let ffSnap1 : FifoSnap :=
      { head := ((gs.fifo.head.toNat % qCap + 1) % qCap).toUInt32
        tail := gs.fifo.tail
        count := gs.fifo.count - 1
        q0 := gs.fifo.q1
        q1 := 0 }
    let gs1 : Or3GraphSnap :=
      { setNodeSnap gs gs.fifo.q0 { getNodeSnap gs gs.fifo.q0 with inQ := 0 } with
        fifo := ffSnap1 }
    have hNWf1 : Or3NodesWellFormed or3WitnessWire (satIncU64 ff1.stepIdx) nd1 :=
      { hG.nWf with
        nodeInQSize := (setU8_size _ _ _).trans hG.nWf.nodeInQSize
        nodeInQValid := or3ArrayAll_setU8 hG.nWf.nodeInQValid _ (by decide) }
    have hFWf1 : Or3FifoWellFormed or3WitnessWire ff1 :=
      { hG.fWf with
        fifoHeadLt := by dsimp only [ff1]; rw [hG.fifo.head]; exact hNextHeadLt
        fifoCountLe := by dsimp only [ff1]; rw [hG.fifo.count, hCntSub]; unfold qCap; omega }
    have hFifo1 : MatchesFifo ff1 ffSnap1 gs1.nodeA.inQ gs1.nodeB.inQ := by
      have hSum1 : (gs.fifo.count - 1).toNat = gs1.nodeA.inQ.toNat + gs1.nodeB.inQ.toNat := by
        have hS := hG.fifo.countEq
        rw [hCntSub]
        rcases hVDom with hEq | hEq
        · have hA1 : gs.nodeA.inQ = 1 := by simpa [hEq] using hVInQ
          have hGs1A : gs1.nodeA.inQ = 0 := by simp [gs1, setNodeSnap, hEq]
          have hGs1B : gs1.nodeB.inQ = gs.nodeB.inQ := by simp [gs1, setNodeSnap, hEq]
          rw [hGs1A, hGs1B]; rw [hA1] at hS; simp at hS ⊢; omega
        · have hB1 : gs.nodeB.inQ = 1 := by simpa [hEq] using hVInQ
          have hGs1A : gs1.nodeA.inQ = gs.nodeA.inQ := by simp [gs1, setNodeSnap, hEq]
          have hGs1B : gs1.nodeB.inQ = 0 := by simp [gs1, setNodeSnap, hEq]
          rw [hGs1A, hGs1B]; rw [hB1] at hS; simp at hS ⊢; omega
      refine ⟨by dsimp only [ff1, ffSnap1]; rw [hG.fifo.head],
        hG.fifo.tail, by dsimp only [ff1, ffSnap1]; rw [hG.fifo.count],
        hNextHeadLt, hNewTail, hSum1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h1
        have h2 : 2 ≤ gs.fifo.count.toNat := by rw [hCntSub] at h1; omega
        change getU16 acc.fifo.fifoQ (ffSnap1.head.toNat % qCap) = gs.fifo.q1
        rw [Nat.mod_eq_of_lt hNextHeadLt, hNextHeadVal]
        exact hG.fifo.q1 h2
      · intro h2; rw [hCntSub] at h2; omega
      · intro h1; exact hG.fifo.q1Dom (by rw [hCntSub] at h1; omega)
      · intro h2; rw [hCntSub] at h2; omega
      · intro h1
        have h2 : 2 ≤ gs.fifo.count.toNat := by rw [hCntSub] at h1; omega
        have ⟨hQ1In, hQ1Ne⟩ := hG.fifo.q1InQ h2
        rcases hVDom with hEq | hEq
        · have hGs1B : gs1.nodeB.inQ = gs.nodeB.inQ := by simp [gs1, setNodeSnap, hEq]
          rcases hG.fifo.q1Dom h2 with hQ1 | hQ1
          · exact absurd (hQ1.trans hEq.symm) hQ1Ne
          · simp only [ffSnap1, hQ1]
            rw [hQ1] at hQ1In
            have hNe : ((208 : UInt16) == 1824) = false := rfl
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hQ1In ⊢
            rw [hGs1B]; exact hQ1In
        · have hGs1A : gs1.nodeA.inQ = gs.nodeA.inQ := by simp [gs1, setNodeSnap, hEq]
          rcases hG.fifo.q1Dom h2 with hQ1 | hQ1
          · simp only [ffSnap1, hQ1]
            rw [hQ1] at hQ1In
            simp only [beq_self_eq_true, ↓reduceIte] at hQ1In ⊢
            rw [hGs1A]; exact hQ1In
          · exact absurd (hQ1.trans hEq.symm) hQ1Ne
      · intro h2; rw [hCntSub] at h2; omega
    have hG1 : MatchesOr3Graph nd1 acc.edges ff1 gs1 := by
      rcases hVDom with hEq | hEq
      · have hGs1Eq : gs1 = { gs with nodeA := { gs.nodeA with inQ := 0 }, fifo := ffSnap1 } := by
          dsimp only [gs1]; rw [hEq]; rfl
        have hNA1 : MatchesNode nd1 1824 witnessKeyA { gs.nodeA with inQ := 0 } :=
          { hG.nodeA with
            inQ := by
              dsimp only [nd1]; rw [hEq]
              exact getU8_set_self _ 1824 _ (by rw [hG.nWf.nodeInQSize]; decide)
            inQDom := Or.inl rfl }
        have hNB1 : MatchesNode nd1 208 witnessKeyB gs.nodeB :=
          { hG.nodeB with
            inQ := by
              dsimp only [nd1]; rw [hEq]
              change getU8 (setU8 acc.nodes.nodeInQ 1824 0) 208 = gs.nodeB.inQ
              rw [getU8_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.inQ }
        rw [hGs1Eq] at hFifo1 ⊢
        exact { hG with
          nWf := hNWf1, fWf := hFWf1, nodeA := hNA1, nodeB := hNB1, fifo := hFifo1 }
      · have hGs1Eq : gs1 = { gs with nodeB := { gs.nodeB with inQ := 0 }, fifo := ffSnap1 } := by
          dsimp only [gs1]; rw [hEq]; rfl
        have hNA1 : MatchesNode nd1 1824 witnessKeyA gs.nodeA :=
          { hG.nodeA with
            inQ := by
              dsimp only [nd1]; rw [hEq]
              change getU8 (setU8 acc.nodes.nodeInQ 208 0) 1824 = gs.nodeA.inQ
              rw [getU8_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.inQ }
        have hNB1 : MatchesNode nd1 208 witnessKeyB { gs.nodeB with inQ := 0 } :=
          { hG.nodeB with
            inQ := by
              dsimp only [nd1]; rw [hEq]
              exact getU8_set_self _ 208 _ (by rw [hG.nWf.nodeInQSize]; decide)
            inQDom := Or.inl rfl }
        rw [hGs1Eq] at hFifo1 ⊢
        exact { hG with
          nWf := hNWf1, fWf := hFWf1, nodeA := hNA1, nodeB := hNB1, fifo := hFifo1 }
    rw [hV, CostedWith.ite_val, hVLt]
    simp only [Bool.false_or]
    have hVGen : getU32 nd1.nodeGen gs.fifo.q0.toNat =
        if (getNodeSnap gs gs.fifo.q0).live then 2 else 0 := hVN.gen
    rw [hVGen, hG.graphGen]
    cases hLive : (getNodeSnap gs gs.fifo.q0).live with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hLt2 : decide ((0 : UInt32) < 2) = true := by decide
      rw [hLt2]
      simp only [↓reduceIte, CostedWith.op_val]
      simpa only [nd1, ff1, gs1, ffSnap1, hG.graphGen, hG.fifo.count, hLive] using hG1
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      have hLt2 : decide ((2 : UInt32) < 2) = false := by decide
      rw [hLt2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let nd2 : Or3GraphNodes := { nd1 with diagPlanBackups := satIncU64 nd1.diagPlanBackups }
      let gs2 : Or3GraphSnap := { gs1 with diagPlanBackups := satIncU64 gs1.diagPlanBackups }
      have hG2 : MatchesOr3Graph nd2 acc.edges ff1 gs2 :=
        { hG1 with
          nWf := { hG1.nWf with }
          backups := congrArg satIncU64 hG1.backups
          nodeA := ⟨hG1.nodeA.gen, hG1.nodeA.keyEq, hG1.nodeA.genOther, hG1.nodeA.vExp,
            hG1.nodeA.rVar, hG1.nodeA.inQ, hG1.nodeA.inQDom, hG1.nodeA.inHead, hG1.nodeA.inHeadEq,
            hG1.nodeA.in0, hG1.nodeA.inOther⟩
          nodeB := ⟨hG1.nodeB.gen, hG1.nodeB.keyEq, hG1.nodeB.genOther, hG1.nodeB.vExp,
            hG1.nodeB.rVar, hG1.nodeB.inQ, hG1.nodeB.inQDom, hG1.nodeB.inHead, hG1.nodeB.inHeadEq,
            hG1.nodeB.in0, hG1.nodeB.inOther⟩ }
      have hFoldPeel : ∀ (f : Or3BackupAcc → Nat → CostedWith Or3Site Or3BackupAcc)
          (init : Or3BackupAcc),
          (or3FoldNatCosted inDeg init f).val =
          (or3FoldNatRecCosted (inDeg - 1) 1 (f init 0).val f).val := fun f init => by
        unfold or3FoldNatCosted
        change (or3FoldNatRecCosted 16 0 init f).val = _
        unfold or3FoldNatRecCosted
        rw [CostedWith.charge_val, or3Bind_val]
        rfl
      rw [hFoldPeel]
      have hI0 :
          let acc0 := (backupOneInEdgeCosted (Or3Config.forWire or3WitnessWire)
            gs.fifo.q0 2 (Or3BackupAcc.mk nd2 acc.edges ff1) 0).val
          MatchesOr3Graph acc0.nodes acc0.edges acc0.fifo
            (let ie := (getNodeSnap gs gs.fifo.q0).in0
             let u := ie.src
             let uNs := getNodeSnap gs2 u
             let uEs := getEdgeSnap gs2 u ie.act.toNat
             let uG : UInt32 := if uNs.live then 2 else 0
             let valid :=
               ie.srcGen != 0 && decide ((2 : UInt32) ≤ ie.srcGen) && u != gs.fifo.q0 &&
               uG == ie.srcGen && decide (ie.act.toNat < 2) &&
               uEs.hasNext != 0 && uEs.nxt == gs.fifo.q0 && uEs.nxtGen == 2
             if !valid then gs2
             else
               let (gs3, md) := snapBackupEdge gs2 u ie.act.toNat
               let uNewE := snapRecomputeVExp gs3 u
               let uOldE := (getNodeSnap gs3 u).vExp
               let gs4 := setNodeSnap gs3 u { getNodeSnap gs3 u with vExp := uNewE }
               let duE := abs32 (or2Admit32 (or2Sub32 uNewE uOldE))
               if or3TieWindow.less md || or3TieWindow.less duE then snapPushFifo gs4 u
               else gs4) := by
        dsimp (config := { zetaHave := true }) only
        unfold backupOneInEdgeCosted
        have hVIn0 : getInEdge nd2.inEdges (gs.fifo.q0.toNat * inDeg + 0) =
            (getNodeSnap gs gs.fifo.q0).in0 := by
          rw [Nat.add_zero]; exact hVN.in0
        have hInDom : (getNodeSnap gs gs.fifo.q0).in0 = Or3InEdge.empty ∨
            ((getNodeSnap gs gs.fifo.q0).in0 = ⟨208, 0, 2⟩ ∧ gs.fifo.q0 = 1824) ∨
            ((getNodeSnap gs gs.fifo.q0).in0 = ⟨1824, 1, 2⟩ ∧ gs.fifo.q0 = 208) := by
          rcases hVDom with hEq | hEq
          · rw [hEq]
            rcases hG.inADom with hE | hI
            · exact Or.inl hE
            · exact Or.inr (Or.inl ⟨hI, rfl⟩)
          · rw [hEq]
            rcases hG.inBDom with hE | hI
            · exact Or.inl hE
            · exact Or.inr (Or.inr ⟨hI, rfl⟩)
        dsimp (config := { zetaHave := true }) only
        rw [hVIn0]
        rcases hInDom with hEmp | ⟨hIe, hVEq⟩ | ⟨hIe, hVEq⟩
        · rw [hEmp]
          have hZero : (Or3InEdge.empty.srcGen != 0) = false := rfl
          simp only [hZero, Bool.false_and, Bool.not_false, CostedWith.ite_val, ↓reduceIte,
            CostedWith.op_val]
          exact hG2
        · have hUN := matchesNode_get nd2 acc.edges ff1 gs2 hG2 208 (Or.inr rfl)
          have hUE := matchesEdge_get acc.edges nd2 ff1 gs2 hG2 208 0 (Or.inr rfl) (Or.inl rfl)
          rw [hIe]
          have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
          have hNs2 : (Or3Config.forWire or3WitnessWire).nStates = nStatesFor 2 := rfl
          rw [hAct2, hNs2]
          have h208Lt : decide ((208 : UInt16).toNat < nStatesFor 2) = true := by decide
          have hValidEq :
              ((2 : UInt32) != 0 && decide (nd2.graphGen ≤ 2) && (208 : UInt16) != gs.fifo.q0 &&
               decide ((208 : UInt16).toNat < nStatesFor 2) &&
               getU32 nd2.nodeGen (208 : UInt16).toNat == 2 && decide ((0 : UInt16).toNat < 2) &&
               getU8 acc.edges.edgeHasNext ((208 : UInt16).toNat * 2 + (0 : UInt16).toNat) != 0 &&
               getU16 acc.edges.edgeNext ((208 : UInt16).toNat * 2 + (0 : UInt16).toNat) == gs.fifo.q0 &&
               getU32 acc.edges.edgeNextGen ((208 : UInt16).toNat * 2 + (0 : UInt16).toNat) == 2) =
              ((2 : UInt32) != 0 && decide ((2 : UInt32) ≤ 2) && (208 : UInt16) != gs.fifo.q0 &&
               (if (getNodeSnap gs2 208).live = true then (2 : UInt32) else 0) == 2 &&
               decide ((0 : UInt16).toNat < 2) &&
               (getEdgeSnap gs2 208 (0 : UInt16).toNat).hasNext != 0 &&
               (getEdgeSnap gs2 208 (0 : UInt16).toNat).nxt == gs.fifo.q0 &&
               (getEdgeSnap gs2 208 (0 : UInt16).toNat).nxtGen == 2) := by
            rw [hG2.graphGen, h208Lt, hUN.gen]
            have h0N : (0 : UInt16).toNat = 0 := rfl
            rw [h0N, hUE.hasNext, hUE.nxt, hUE.nxtGen]
            simp
          rw [CostedWith.ite_val, hValidEq]
          cases hVld : ((2 : UInt32) != 0 && decide ((2 : UInt32) ≤ 2) && (208 : UInt16) != gs.fifo.q0 &&
               (if (getNodeSnap gs2 208).live = true then (2 : UInt32) else 0) == 2 &&
               decide ((0 : UInt16).toNat < 2) &&
               (getEdgeSnap gs2 208 (0 : UInt16).toNat).hasNext != 0 &&
               (getEdgeSnap gs2 208 (0 : UInt16).toNat).nxt == gs.fifo.q0 &&
               (getEdgeSnap gs2 208 (0 : UInt16).toNat).nxtGen == 2)
          · simp only [Bool.not_false, ↓reduceIte, CostedWith.op_val]; exact hG2
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or3Bind_val]
            have h0N : (0 : UInt16).toNat = 0 := rfl
            rw [h0N]
            have hB := backupEdge_sim nd2 acc.edges ff1 gs2 hG2 208 0 (Or.inr rfl) (Or.inl rfl)
            have hRe := recomputeNodeVExp_sim nd2
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nd2 acc.edges 208 0).val.edges
              ff1 (snapBackupEdge gs2 208 0).1 hB.2 208 (Or.inr rfl)
            have hReNn := recomputeNodeVExp_nonneg or3WitnessWire nd2
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nd2 acc.edges 208 0).val.edges
              ff1.stepIdx 208
            have hSetV := setNodeVExp_preserves_graph nd2
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nd2 acc.edges 208 0).val.edges
              ff1 (snapBackupEdge gs2 208 0).1 hB.2 208 (Or.inr rfl) _ hReNn
            rw [hRe] at hSetV
            have hOldV : (getNodeSnap (snapBackupEdge gs2 208 0).1 208).vExp =
                (getNodeSnap gs2 208).vExp := by
              unfold snapBackupEdge setEdgeSnap; rfl
            rw [hB.1, hRe, hUN.vExp, CostedWith.ite_val, hOldV]
            cases (or3TieWindow.less (snapBackupEdge gs2 208 0).2 ||
              or3TieWindow.less (abs32 (or2Admit32
                (or2Sub32 (snapRecomputeVExp (snapBackupEdge gs2 208 0).1 208)
                  (getNodeSnap gs2 208).vExp))))
            · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]; exact hSetV
            · simp only [↓reduceIte, or3Bind_val, CostedWith.op_val]
              exact pushFifo_sim _ _ _ _ hSetV 208 (Or.inr rfl)
        · have hUN := matchesNode_get nd2 acc.edges ff1 gs2 hG2 1824 (Or.inl rfl)
          have hUE := matchesEdge_get acc.edges nd2 ff1 gs2 hG2 1824 1 (Or.inl rfl) (Or.inr rfl)
          rw [hIe]
          have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
          have hNs2 : (Or3Config.forWire or3WitnessWire).nStates = nStatesFor 2 := rfl
          rw [hAct2, hNs2]
          have h1824Lt : decide ((1824 : UInt16).toNat < nStatesFor 2) = true := by decide
          have hValidEq :
              ((2 : UInt32) != 0 && decide (nd2.graphGen ≤ 2) && (1824 : UInt16) != gs.fifo.q0 &&
               decide ((1824 : UInt16).toNat < nStatesFor 2) &&
               getU32 nd2.nodeGen (1824 : UInt16).toNat == 2 && decide ((1 : UInt16).toNat < 2) &&
               getU8 acc.edges.edgeHasNext ((1824 : UInt16).toNat * 2 + (1 : UInt16).toNat) != 0 &&
               getU16 acc.edges.edgeNext ((1824 : UInt16).toNat * 2 + (1 : UInt16).toNat) == gs.fifo.q0 &&
               getU32 acc.edges.edgeNextGen ((1824 : UInt16).toNat * 2 + (1 : UInt16).toNat) == 2) =
              ((2 : UInt32) != 0 && decide ((2 : UInt32) ≤ 2) && (1824 : UInt16) != gs.fifo.q0 &&
               (if (getNodeSnap gs2 1824).live = true then (2 : UInt32) else 0) == 2 &&
               decide ((1 : UInt16).toNat < 2) &&
               (getEdgeSnap gs2 1824 (1 : UInt16).toNat).hasNext != 0 &&
               (getEdgeSnap gs2 1824 (1 : UInt16).toNat).nxt == gs.fifo.q0 &&
               (getEdgeSnap gs2 1824 (1 : UInt16).toNat).nxtGen == 2) := by
            rw [hG2.graphGen, h1824Lt, hUN.gen]
            have h1N : (1 : UInt16).toNat = 1 := rfl
            rw [h1N, hUE.hasNext, hUE.nxt, hUE.nxtGen]
            simp
          rw [CostedWith.ite_val, hValidEq]
          cases hVld : ((2 : UInt32) != 0 && decide ((2 : UInt32) ≤ 2) && (1824 : UInt16) != gs.fifo.q0 &&
               (if (getNodeSnap gs2 1824).live = true then (2 : UInt32) else 0) == 2 &&
               decide ((1 : UInt16).toNat < 2) &&
               (getEdgeSnap gs2 1824 (1 : UInt16).toNat).hasNext != 0 &&
               (getEdgeSnap gs2 1824 (1 : UInt16).toNat).nxt == gs.fifo.q0 &&
               (getEdgeSnap gs2 1824 (1 : UInt16).toNat).nxtGen == 2)
          · simp only [Bool.not_false, ↓reduceIte, CostedWith.op_val]; exact hG2
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or3Bind_val]
            have h1N : (1 : UInt16).toNat = 1 := rfl
            rw [h1N]
            have hB := backupEdge_sim nd2 acc.edges ff1 gs2 hG2 1824 1 (Or.inl rfl) (Or.inr rfl)
            have hRe := recomputeNodeVExp_sim nd2
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nd2 acc.edges 1824 1).val.edges
              ff1 (snapBackupEdge gs2 1824 1).1 hB.2 1824 (Or.inl rfl)
            have hReNn := recomputeNodeVExp_nonneg or3WitnessWire nd2
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nd2 acc.edges 1824 1).val.edges
              ff1.stepIdx 1824
            have hSetV := setNodeVExp_preserves_graph nd2
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nd2 acc.edges 1824 1).val.edges
              ff1 (snapBackupEdge gs2 1824 1).1 hB.2 1824 (Or.inl rfl) _ hReNn
            rw [hRe] at hSetV
            have hOldV : (getNodeSnap (snapBackupEdge gs2 1824 1).1 1824).vExp =
                (getNodeSnap gs2 1824).vExp := by
              unfold snapBackupEdge setEdgeSnap; rfl
            rw [hB.1, hRe, hUN.vExp, CostedWith.ite_val, hOldV]
            cases (or3TieWindow.less (snapBackupEdge gs2 1824 1).2 ||
              or3TieWindow.less (abs32 (or2Admit32
                (or2Sub32 (snapRecomputeVExp (snapBackupEdge gs2 1824 1).1 1824)
                  (getNodeSnap gs2 1824).vExp))))
            · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]; exact hSetV
            · simp only [↓reduceIte, or3Bind_val, CostedWith.op_val]
              exact pushFifo_sim _ _ _ _ hSetV 1824 (Or.inl rfl)
      have hRestConst : ∀ (a0 : Or3BackupAcc) (gsOut : Or3GraphSnap),
          MatchesOr3Graph a0.nodes a0.edges a0.fifo gsOut →
          (or3FoldNatRecCosted (inDeg - 1) 1 a0
            (fun innerAcc i => backupOneInEdgeCosted (Or3Config.forWire or3WitnessWire)
              gs.fifo.q0 2 innerAcc i)).val = a0 := fun a0 gsOut hGa0 => by
        refine or3FoldNatRecCosted_const _ a0 (inDeg - 1) 1 fun k hk1 hk2 => ?_
        unfold backupOneInEdgeCosted
        have hVNa0 := matchesNode_get a0.nodes a0.edges a0.fifo gsOut hGa0 gs.fifo.q0 hVDom
        have hEmpK : getInEdge a0.nodes.inEdges (gs.fifo.q0.toNat * inDeg + k) = Or3InEdge.empty :=
          hVNa0.inOther k hk1 (by unfold inDeg at hk2 ⊢; omega)
        rw [hEmpK, CostedWith.ite_val]
        have hZero : (Or3InEdge.empty.srcGen != 0) = false := rfl
        simp only [hZero, Bool.false_and, Bool.not_false, ↓reduceIte, CostedWith.op_val]
      have hAccEq : Or3BackupAcc.mk
          { acc.nodes with
            graphGen := 2
            diagPlanBackups := satIncU64 acc.nodes.diagPlanBackups
            nodeInQ := setU8 acc.nodes.nodeInQ gs.fifo.q0.toNat 0 }
          acc.edges
          { acc.fifo with
            fifoHead := ((acc.fifo.fifoHead.toNat % qCap + 1) % qCap).toUInt32
            fifoCount := gs.fifo.count - 1 } =
          Or3BackupAcc.mk nd2 acc.edges ff1 := by
        dsimp only [nd2, nd1, ff1]; rw [hG.graphGen, hG.fifo.count]
      have hGsEq :
          { setNodeSnap gs gs.fifo.q0 { getNodeSnap gs gs.fifo.q0 with live := true, inQ := 0 } with
            diagPlanBackups := satIncU64 (setNodeSnap gs gs.fifo.q0
              { getNodeSnap gs gs.fifo.q0 with live := true, inQ := 0 }).diagPlanBackups
            fifo := ffSnap1 } = gs2 := by
        dsimp only [gs2, gs1]; rw [← hLive]
      rw [hAccEq, hGsEq, hRestConst _ _ hI0]
      exact hI0

private theorem runFifoBackups_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) :
    let out := (runFifoBackupsCosted (Or3Config.forWire or3WitnessWire) nodes edges fifo).val
    MatchesOr3Graph out.nodes out.edges out.fifo (snapRunFifo gs) := by
  unfold runFifoBackupsCosted or3FoldNatCosted snapRunFifo
  exact or3FoldNatRecCosted_step_sim
    (fun (acc : Or3BackupAcc) (s : Or3GraphSnap) => MatchesOr3Graph acc.nodes acc.edges acc.fifo s)
    _ snapFifoOnePop kPlan 0 ⟨nodes, edges, fifo⟩ gs hG
    (fun acc s _ hA => fifoOnePop_sim acc s hA)

private theorem findOrAllocNode_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (u : UInt16)
    (hu : u = 1824 ∨ u = 208)
    (hDeadInQ : (getNodeSnap gs u).live = false → (getNodeSnap gs u).inQ = 0) :
    let key := if u == 1824 then witnessKeyA else witnessKeyB
    let out := (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire) nodes edges
      fifo.stepIdx key).val
    out.node = u ∧
    MatchesOr3Graph out.nodes out.edges fifo (snapAllocNode gs u) := by
  dsimp only
  have hFW := findOrAllocNode_preserves_wf or3WitnessWire (satIncU64 fifo.stepIdx) fifo.stepIdx
    nodes edges (if u == 1824 then witnessKeyA else witnessKeyB) hG.nWf hG.eWf
  have hBaseEq :
      ((if u == 1824 then witnessKeyA else witnessKeyB) &&&
        (max 1 (Or3Config.forWire or3WitnessWire).nSets - 1).toUInt64).toNat %
        max 1 (Or3Config.forWire or3WitnessWire).nSets * nWays = u.toNat := by
    rcases hu with rfl | rfl
    · exact witness_hashes_exact.2.2.2.2.2.2.2.2.1
    · exact witness_hashes_exact.2.2.2.2.2.2.2.2.2.1
  have hN := matchesNode_get nodes edges fifo gs hG u hu
  have hScan := scanNodeWays_way0 nodes u.toNat (if u == 1824 then witnessKeyA else witnessKeyB)
    (getNodeSnap gs u).live hG.graphGen hN.gen hN.keyEq hN.genOther
  unfold findOrAllocNodeCosted at hFW
  dsimp only at hFW
  rw [hBaseEq, hScan, CostedWith.ite_val] at hFW
  unfold findOrAllocNodeCosted snapAllocNode
  dsimp only
  rw [hBaseEq, hScan, CostedWith.ite_val]
  cases hL : (getNodeSnap gs u).live with
  | true =>
    simp only [hL, ↓reduceIte, Nat.add_zero, CostedWith.op_val] at hFW ⊢
    have hUTo : u.toNat.toUInt16 = u := by rcases hu with rfl | rfl <;> decide
    refine ⟨hUTo, ?_⟩
    exact { hG with
      nWf := hFW.1
      nodeA := ⟨hG.nodeA.gen, hG.nodeA.keyEq, hG.nodeA.genOther, hG.nodeA.vExp, hG.nodeA.rVar,
        hG.nodeA.inQ, hG.nodeA.inQDom, hG.nodeA.inHead, hG.nodeA.inHeadEq, hG.nodeA.in0,
        hG.nodeA.inOther⟩
      nodeB := ⟨hG.nodeB.gen, hG.nodeB.keyEq, hG.nodeB.genOther, hG.nodeB.vExp, hG.nodeB.rVar,
        hG.nodeB.inQ, hG.nodeB.inQDom, hG.nodeB.inHead, hG.nodeB.inHeadEq, hG.nodeB.in0,
        hG.nodeB.inOther⟩ }
  | false =>
    simp only [hL, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, or3Bind_val,
      CostedWith.op_val] at hFW ⊢
    have hUTo : u.toNat.toUInt16 = u := by rcases hu with rfl | rfl <;> decide
    have hInQ0 : (getNodeSnap gs u).inQ = 0 := hDeadInQ hL
    have hBumped : (if nodes.graphGen ≤ satIncU32 (getU32 nodes.nodeGen u.toNat)
        then satIncU32 (getU32 nodes.nodeGen u.toNat) else nodes.graphGen) = 2 := by
      rw [hG.graphGen, hN.gen, hL]; decide
    have hULt : u.toNat < nStatesFor 2 := by rcases hu with rfl | rfl <;> decide
    have hClrIn := clearNodeInEdges_props nodes.inEdges u.toNat hG.nWf.inEdgesSize hULt
    have hClrOut := clearNodeOutEdges_props edges u.toNat hG.eWf hULt
    refine ⟨hUTo, ?_⟩
    rcases hu with rfl | rfl
    · have hInQA0 : gs.nodeA.inQ = 0 := hInQ0
      have hU1824 : (1824 : UInt16).toNat = 1824 := rfl
      rw [hU1824] at hFW hBumped hULt hClrIn hClrOut ⊢
      simp only [beq_self_eq_true, ↓reduceIte] at hFW ⊢
      refine { hG with
        nWf := hFW.1, eWf := hFW.2.1
        nodeA :=
          ⟨by rw [getU32_set_self _ 1824 _ (by rw [hG.nWf.nodeGenSize]; exact hULt), hBumped]; rfl,
           fun _ => getU64_set_self _ 1824 _ (by rw [hG.nWf.nodeKeySize]; exact hULt),
           ⟨by rw [getU32_set_ne _ 1824 1825 _ (by decide)]; exact hG.nodeA.genOther.1,
            by rw [getU32_set_ne _ 1824 1826 _ (by decide)]; exact hG.nodeA.genOther.2.1,
            by rw [getU32_set_ne _ 1824 1827 _ (by decide)]; exact hG.nodeA.genOther.2.2⟩,
           getB32_set_self _ 1824 _ (by rw [hG.nWf.nodeVExpSize]; exact hULt),
           getB32_set_self _ 1824 _ (by rw [hG.nWf.nodeRVarSize]; exact hULt),
           getU8_set_self _ 1824 _ (by rw [hG.nWf.nodeInQSize]; exact hULt),
           Or.inl rfl,
           getU8_set_self _ 1824 _ (by rw [hG.nWf.nodeInHeadSize]; exact hULt),
           by change (0 : UInt8) = if (Or3InEdge.empty == Or3InEdge.empty) = true then 0 else 1; rw [inEdgeEmpty_beq]; rfl,
           hClrIn.2.1 0 (by decide), fun k _ hk => hClrIn.2.1 k hk⟩
        nodeB :=
          ⟨by rw [getU32_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.gen,
           fun h => by rw [getU64_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.keyEq h,
           ⟨by rw [getU32_set_ne _ 1824 209 _ (by decide)]; exact hG.nodeB.genOther.1,
            by rw [getU32_set_ne _ 1824 210 _ (by decide)]; exact hG.nodeB.genOther.2.1,
            by rw [getU32_set_ne _ 1824 211 _ (by decide)]; exact hG.nodeB.genOther.2.2⟩,
           by rw [getB32_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.vExp,
           by rw [getB32_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.rVar,
           by rw [getU8_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.inQ,
           hG.nodeB.inQDom,
           by rw [getU8_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.inHead,
           hG.nodeB.inHeadEq,
           by rw [show 208 * inDeg = 208 * inDeg + 0 by rfl, hClrIn.2.2 208 0 (by decide) (by decide)]
              exact hG.nodeB.in0,
           fun k hk1 hk2 => by rw [hClrIn.2.2 208 k (by decide) hk2]; exact hG.nodeB.inOther k hk1 hk2⟩
        inADom := Or.inl rfl
        eA0 := hClrOut.1, eA1 := hClrOut.2.1
        eB0 := hClrOut.2.2 416 (by decide) (by decide) _ hG.eB0
        eB1 := hClrOut.2.2 417 (by decide) (by decide) _ hG.eB1
        eNextDom := ⟨fun h => absurd rfl h, fun h => absurd rfl h, hG.eNextDom.2.2.1, hG.eNextDom.2.2.2⟩
        fifo := by
          change MatchesFifo fifo gs.fifo 0 gs.nodeB.inQ
          rw [← hInQA0]; exact hG.fifo }
    · have hInQB0 : gs.nodeB.inQ = 0 := hInQ0
      have hU208 : (208 : UInt16).toNat = 208 := rfl
      have hNe208 : ((208 : UInt16) == 1824) = false := rfl
      rw [hU208] at hFW hBumped hULt hClrIn hClrOut ⊢
      simp only [hNe208, Bool.false_eq_true, ↓reduceIte] at hFW ⊢
      refine { hG with
        nWf := hFW.1, eWf := hFW.2.1
        nodeA :=
          ⟨by rw [getU32_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.gen,
           fun h => by rw [getU64_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.keyEq h,
           ⟨by rw [getU32_set_ne _ 208 1825 _ (by decide)]; exact hG.nodeA.genOther.1,
            by rw [getU32_set_ne _ 208 1826 _ (by decide)]; exact hG.nodeA.genOther.2.1,
            by rw [getU32_set_ne _ 208 1827 _ (by decide)]; exact hG.nodeA.genOther.2.2⟩,
           by rw [getB32_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.vExp,
           by rw [getB32_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.rVar,
           by rw [getU8_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.inQ,
           hG.nodeA.inQDom,
           by rw [getU8_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.inHead,
           hG.nodeA.inHeadEq,
           by rw [show 1824 * inDeg = 1824 * inDeg + 0 by rfl, hClrIn.2.2 1824 0 (by decide) (by decide)]
              exact hG.nodeA.in0,
           fun k hk1 hk2 => by rw [hClrIn.2.2 1824 k (by decide) hk2]; exact hG.nodeA.inOther k hk1 hk2⟩
        nodeB :=
          ⟨by rw [getU32_set_self _ 208 _ (by rw [hG.nWf.nodeGenSize]; exact hULt), hBumped]; rfl,
           fun _ => getU64_set_self _ 208 _ (by rw [hG.nWf.nodeKeySize]; exact hULt),
           ⟨by rw [getU32_set_ne _ 208 209 _ (by decide)]; exact hG.nodeB.genOther.1,
            by rw [getU32_set_ne _ 208 210 _ (by decide)]; exact hG.nodeB.genOther.2.1,
            by rw [getU32_set_ne _ 208 211 _ (by decide)]; exact hG.nodeB.genOther.2.2⟩,
           getB32_set_self _ 208 _ (by rw [hG.nWf.nodeVExpSize]; exact hULt),
           getB32_set_self _ 208 _ (by rw [hG.nWf.nodeRVarSize]; exact hULt),
           getU8_set_self _ 208 _ (by rw [hG.nWf.nodeInQSize]; exact hULt),
           Or.inl rfl,
           getU8_set_self _ 208 _ (by rw [hG.nWf.nodeInHeadSize]; exact hULt),
           by change (0 : UInt8) = if (Or3InEdge.empty == Or3InEdge.empty) = true then 0 else 1; rw [inEdgeEmpty_beq]; rfl,
           hClrIn.2.1 0 (by decide), fun k _ hk => hClrIn.2.1 k hk⟩
        inBDom := Or.inl rfl
        eA0 := hClrOut.2.2 3648 (by decide) (by decide) _ hG.eA0
        eA1 := hClrOut.2.2 3649 (by decide) (by decide) _ hG.eA1
        eB0 := hClrOut.1, eB1 := hClrOut.2.1
        eNextDom := ⟨hG.eNextDom.1, hG.eNextDom.2.1, fun h => absurd rfl h, rfl⟩
        fifo := by
          change MatchesFifo fifo gs.fifo gs.nodeA.inQ 0
          rw [← hInQB0]; exact hG.fifo }

private theorem overlayPlanAndExp_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs) (curNode : UInt16)
    (hu : curNode = 1824 ∨ curNode = 208) :
    (overlayPlanAndExpCosted (Or3Config.forWire or3WitnessWire) nodes edges fifo.stepIdx
      curNode #[] or3WitnessQMf).val =
    let q := snapOverlay gs curNode
    #[q.1, q.2] := by
  have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  have hScal0 : (Or3Config.forWire or3WitnessWire).scalCount = 0 := rfl
  have hULt : decide ((Or3Config.forWire or3WitnessWire).nStates ≤ curNode.toNat) = false := by
    rcases hu with rfl | rfl <;> decide
  unfold overlayPlanAndExpCosted snapOverlay
  rw [CostedWith.ite_val, hG.comp, hULt]
  simp only [Bool.or_false]
  cases hComp : gs.compositeControllable with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, CostedWith.op_val]
    rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or3Bind_val]
    have hE0 := matchesEdge_get edges nodes fifo gs hG curNode 0 hu (Or.inl rfl)
    have hE1 := matchesEdge_get edges nodes fifo gs hG curNode 1 hu (Or.inr rfl)
    have hN := matchesNode_get nodes edges fifo gs hG curNode hu
    have hEval0 : (evalEdgeQCosted 0 edges (curNode.toNat * 2) #[]).val =
        (or2Admit32 (or2Narrow (or2Widen (getEdgeSnap gs curNode 0).q0))).project or3WeightBound := by
      unfold evalEdgeQCosted
      rw [or3Bind_val, or3FoldNatCosted_zero, CostedWith.op_val]
      simp only [Nat.add_zero] at hE0
      rw [hE0.q0]
    have hEval1 : (evalEdgeQCosted 0 edges (curNode.toNat * 2 + 1) #[]).val =
        (or2Admit32 (or2Narrow (or2Widen (getEdgeSnap gs curNode 1).q0))).project or3WeightBound := by
      unfold evalEdgeQCosted
      rw [or3Bind_val, or3FoldNatCosted_zero, CostedWith.op_val, hE1.q0]
    have hVMax : (computeVPlanMaxCosted (Or3Config.forWire or3WitnessWire) edges
        (curNode.toNat * 2) #[]).val =
        let q0 := (or2Admit32 (or2Narrow (or2Widen (getEdgeSnap gs curNode 0).q0))).project or3WeightBound
        let q1 := (or2Admit32 (or2Narrow (or2Widen (getEdgeSnap gs curNode 1).q0))).project or3WeightBound
        if q0.less q1 then q1 else q0 := by
      unfold computeVPlanMaxCosted
      rw [or3Bind_val, hAct2, hScal0, hEval0, or3FoldNatCosted_one, or3Bind_val,
        CostedWith.op_val, Nat.add_zero, hEval1]
    have hQSpan : (computeQSpanCosted 2 or3WitnessQMf).val =
        or2AdmitNonneg32 (or2Sub32 Binary32.zero Binary32.zero) := by
      unfold computeQSpanCosted or3WitnessQMf
      rw [or3Bind_val, or3FoldNatCosted_one, CostedWith.op_val, CostedWith.op_val]
      have hG0 : getB32 #[Binary32.zero, Binary32.zero] 0 = Binary32.zero := rfl
      have hG1 : getB32 #[Binary32.zero, Binary32.zero] 1 = Binary32.zero := rfl
      rw [hG0, hG1]
      have hZLess : Binary32.zero.less Binary32.zero = false := by decide
      simp only [hZLess, Bool.false_eq_true, ↓reduceIte]
    rw [hAct2, hVMax, hN.rVar]
    rw [or3FoldNatCosted_two]
    simp only [or3Bind_val, CostedWith.ite_val, CostedWith.op_val, hScal0, hQSpan, Nat.add_zero,
      hEval0, hEval1,
      evalEdgeExp_sim nodes edges fifo gs hG curNode 0 hu (Or.inl rfl),
      evalEdgeExp_sim nodes edges fifo gs hG curNode 1 hu (Or.inr rfl)]
    have hBetaEq : (Or3Config.forWire or3WitnessWire).betaExp = or3BetaExp := rfl
    have hQMf0 : getB32 or3WitnessQMf 0 = Binary32.zero := rfl
    have hQMf1 : getB32 or3WitnessQMf 1 = Binary32.zero := rfl
    rw [hBetaEq, hQMf0, hQMf1]
    rfl

private theorem checkCompositeCtrl_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs)
    (prevNode curNode : UInt16) (pa : Nat)
    (hPrev : prevNode = 1824 ∨ prevNode = 208) (hCur : curNode = 1824 ∨ curNode = 208)
    (hPa : pa = 0 ∨ pa = 1) (hCurLive : (getNodeSnap gs curNode).live = true)
    (hStepGt : or3MinEvalSeen < (satIncU64 fifo.stepIdx).toNat) :
    let out := (checkCompositeCtrlCosted (Or3Config.forWire or3WitnessWire) nodes edges
      prevNode curNode pa).val
    let oldEs := getEdgeSnap gs prevNode pa
    let matchedNonSelf :=
      curNode != prevNode && oldEs.hasNext != 0 && oldEs.nxt == curNode && oldEs.nxtGen == 2
    let oa := if pa == 0 then 1 else 0
    let oEs := getEdgeSnap gs prevNode oa
    let hasDistinct := oEs.hasNext != 0 && (oEs.nxt != curNode || oEs.nxtGen != 2)
    let gs1 :=
      if matchedNonSelf && hasDistinct then
        let cnt' := satIncU64 gs.confirmedCtrlEvents
        { gs with
          confirmedCtrlEvents := cnt'
          compositeControllable :=
            gs.compositeControllable || decide (confirmedCtrlThreshold ≤ cnt'.toNat) }
      else gs
    MatchesOr3Graph out edges fifo gs1 := by
  dsimp only
  have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  have hCurN := matchesNode_get nodes edges fifo gs hG curNode hCur
  have hCurG : getU32 nodes.nodeGen curNode.toNat = 2 := by rw [hCurN.gen, hCurLive]; rfl
  have hE := matchesEdge_get edges nodes fifo gs hG prevNode pa hPrev hPa
  have hE0 := matchesEdge_get edges nodes fifo gs hG prevNode 0 hPrev (Or.inl rfl)
  have hE1 := matchesEdge_get edges nodes fifo gs hG prevNode 1 hPrev (Or.inr rfl)
  have hBnds : (decide (prevNode.toNat < (Or3Config.forWire or3WitnessWire).nStates) &&
      decide (curNode.toNat < (Or3Config.forWire or3WitnessWire).nStates) &&
      decide (pa < 2)) = true := by
    rcases hPrev with rfl | rfl <;> rcases hCur with rfl | rfl <;> rcases hPa with rfl | rfl <;> decide
  unfold checkCompositeCtrlCosted
  dsimp (config := { zetaHave := true }) only
  rw [hAct2, hBnds, Bool.true_and, hCurG, hE.hasNext, hE.nxt, hE.nxtGen, CostedWith.ite_val]
  cases hM : (curNode != prevNode && (getEdgeSnap gs prevNode pa).hasNext != 0 &&
      (getEdgeSnap gs prevNode pa).nxt == curNode &&
      (getEdgeSnap gs prevNode pa).nxtGen == 2) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, CostedWith.op_val, Bool.false_and]
    exact hG
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or3Bind_val, Bool.true_and]
    rw [or3FoldNatCosted_two, CostedWith.op_val, CostedWith.op_val]
    simp only [Nat.add_zero] at hE0
    rw [Nat.add_zero, hE0.hasNext, hE0.nxt, hE0.nxtGen, hE1.hasNext, hE1.nxt, hE1.nxtGen]
    have hDistEq :
        (false || (0 != pa && (getEdgeSnap gs prevNode 0).hasNext != 0 &&
          ((getEdgeSnap gs prevNode 0).nxt != curNode || (getEdgeSnap gs prevNode 0).nxtGen != 2)) ||
         (1 != pa && (getEdgeSnap gs prevNode 1).hasNext != 0 &&
          ((getEdgeSnap gs prevNode 1).nxt != curNode || (getEdgeSnap gs prevNode 1).nxtGen != 2))) =
        ((getEdgeSnap gs prevNode (if pa == 0 then 1 else 0)).hasNext != 0 &&
          ((getEdgeSnap gs prevNode (if pa == 0 then 1 else 0)).nxt != curNode ||
           (getEdgeSnap gs prevNode (if pa == 0 then 1 else 0)).nxtGen != 2)) := by
      rcases hPa with rfl | rfl <;> simp
    rw [hDistEq]
    cases ((getEdgeSnap gs prevNode (if pa == 0 then 1 else 0)).hasNext != 0 &&
      ((getEdgeSnap gs prevNode (if pa == 0 then 1 else 0)).nxt != curNode ||
       (getEdgeSnap gs prevNode (if pa == 0 then 1 else 0)).nxtGen != 2))
    · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]; exact hG
    · simp only [↓reduceIte, CostedWith.op_val]
      exact { hG with
        nWf := { hG.nWf with compositeIdle := fun hLe => absurd hStepGt (Nat.not_lt.mpr hLe) }
        confirmed := congrArg satIncU64 hG.confirmed
        comp := by rw [hG.comp, hG.confirmed]
        nodeA := ⟨hG.nodeA.gen, hG.nodeA.keyEq, hG.nodeA.genOther, hG.nodeA.vExp, hG.nodeA.rVar,
          hG.nodeA.inQ, hG.nodeA.inQDom, hG.nodeA.inHead, hG.nodeA.inHeadEq, hG.nodeA.in0,
          hG.nodeA.inOther⟩
        nodeB := ⟨hG.nodeB.gen, hG.nodeB.keyEq, hG.nodeB.genOther, hG.nodeB.vExp, hG.nodeB.rVar,
          hG.nodeB.inQ, hG.nodeB.inQDom, hG.nodeB.inHead, hG.nodeB.inHeadEq, hG.nodeB.in0,
          hG.nodeB.inOther⟩ }

private theorem updatePlannerReward_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs)
    (prevNode : UInt16) (pa : Nat) (rewNorm : Binary32)
    (hPrev : prevNode = 1824 ∨ prevNode = 208) (hPa : pa = 0 ∨ pa = 1) :
    let out := (updatePlannerRewardCosted (Or3Config.forWire or3WitnessWire) nodes edges
      fifo.prevScalBuf prevNode (prevNode.toNat * 2 + pa) fifo.stepIdx rewNorm).val
    let oldEs := getEdgeSnap gs prevNode pa
    let visits' := satIncVisit oldEs.visits
    let r0Old64 := or2Widen oldEs.r0
    let rew64 := or2Widen (or2Admit32 rewNorm)
    let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
    let ab64 := or2Widen or3AlphaInitBias
    let omAb64 := or2Sub64 PortableTrig.one64 ab64
    let fullErr := or2Sub64 rew64 (or2Add64 r0Old64 PortableTrig.zero64)
    let sqErr := or2Mul64 fullErr fullErr
    let oldERV := or2Widen (or2AdmitNonneg32 oldEs.rVar)
    let newERV := or2AdmitNonneg32
      (or2Narrow (or2Add64 (or2Mul64 omAb64 oldERV) (or2Mul64 ab64 sqErr)))
    let gs2 :=
      if 2 ≤ visits'.toNat then
        let pNs := getNodeSnap gs prevNode
        let oldNRV := or2Widen (or2AdmitNonneg32 pNs.rVar)
        let newNRV := or2AdmitNonneg32
          (or2Narrow (or2Add64 (or2Mul64 omAb64 oldNRV) (or2Mul64 ab64 sqErr)))
        setNodeSnap gs prevNode { pNs with rVar := newNRV }
      else gs
    let newR0 :=
      (or2Admit32 (or2Narrow (or2Add64 r0Old64 (or2Mul64 ap64 (or2Sub64 rew64 r0Old64))))).project
        or3TdClip
    let es2 : EdgeSnap :=
      { oldEs with visits := visits', lastStep := gs2.stepIdx, r0 := newR0, rVar := newERV }
    MatchesOr3Graph out.1 out.2 fifo (setEdgeSnap gs2 prevNode pa es2) := by
  dsimp only
  have hScal0 : (Or3Config.forWire or3WitnessWire).scalCount = 0 := rfl
  have hE := matchesEdge_get edges nodes fifo gs hG prevNode pa hPrev hPa
  have hN := matchesNode_get nodes edges fifo gs hG prevNode hPrev
  have hInBnd : (decide ((Or3Config.forWire or3WitnessWire).nStates ≤ prevNode.toNat) ||
      decide ((Or3Config.forWire or3WitnessWire).nStates *
        (Or3Config.forWire or3WitnessWire).actCount ≤ prevNode.toNat * 2 + pa)) = false := by
    rcases hPrev with rfl | rfl <;> rcases hPa with rfl | rfl <;> decide
  unfold updatePlannerRewardCosted
  rw [CostedWith.ite_val, hInBnd]
  simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val, CostedWith.op_val]
  have hStats : (computePlannerRewStatsCosted (Or3Config.forWire or3WitnessWire).scalCount
      ((prevNode.toNat * 2 + pa) * (Or3Config.forWire or3WitnessWire).scalCount)
      edges.edgeRs fifo.prevScalBuf).val = ⟨PortableTrig.one64, PortableTrig.zero64⟩ := by
    unfold computePlannerRewStatsCosted
    exact or3FoldNatCosted_of_eq_zero _ hScal0 _ _
  have hNoRs : ∀ (stepRs : Binary64),
      (CostedWith.ite (decide (0 < (Or3Config.forWire or3WitnessWire).scalCount))
      (fun _ => updateEdgeRsCosted (Or3Config.forWire or3WitnessWire).scalCount
        ((prevNode.toNat * 2 + pa) * (Or3Config.forWire or3WitnessWire).scalCount)
        edges.edgeRs fifo.prevScalBuf stepRs)
      (fun _ => CostedWith.op .edgeUpdate edges.edgeRs)).val = edges.edgeRs := fun _ => by
    rw [CostedWith.ite_val, hScal0]
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
  rw [hStats, hNoRs, hE.visits, hE.r0, hE.rVar, hN.rVar]
  have hApEq : (Or3Config.forWire or3WitnessWire).alphaP = or2AlphaP := rfl
  rw [hApEq]
  have hNodesMatch : ∀ (v : Binary32),
      MatchesNode
        (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
          { nodes with nodeRVar := setB32 nodes.nodeRVar prevNode.toNat v }
         else nodes)
        1824 witnessKeyA
        (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
          setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v }
         else gs).nodeA ∧
      MatchesNode
        (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
          { nodes with nodeRVar := setB32 nodes.nodeRVar prevNode.toNat v }
         else nodes)
        208 witnessKeyB
        (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
          setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v }
         else gs).nodeB := fun v => by
    split
    · rcases hPrev with rfl | rfl
      · exact ⟨{ hG.nodeA with
            rVar := getB32_set_self _ 1824 _ (by rw [hG.nWf.nodeRVarSize]; decide) },
          { hG.nodeB with
            rVar := by
              change getB32 (setB32 nodes.nodeRVar 1824 v) 208 = _
              rw [getB32_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.rVar }⟩
      · exact ⟨{ hG.nodeA with
            rVar := by
              change getB32 (setB32 nodes.nodeRVar 208 v) 1824 = _
              rw [getB32_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.rVar },
          { hG.nodeB with
            rVar := getB32_set_self _ 208 _ (by rw [hG.nWf.nodeRVarSize]; decide) }⟩
    · exact ⟨hG.nodeA, hG.nodeB⟩
  have hEStepIdx : ∀ (v : Binary32),
      (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
        setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs).stepIdx =
      gs.stepIdx := fun _ => by
    split
    · rcases hPrev with rfl | rfl <;> rfl
    · rfl
  have hInADom' : ∀ (v : Binary32),
      (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
        setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs).nodeA.in0 =
      gs.nodeA.in0 := fun _ => by
    split
    · rcases hPrev with rfl | rfl <;> rfl
    · rfl
  have hInBDom' : ∀ (v : Binary32),
      (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
        setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs).nodeB.in0 =
      gs.nodeB.in0 := fun _ => by
    split
    · rcases hPrev with rfl | rfl <;> rfl
    · rfl
  have hInQA' : ∀ (v : Binary32),
      (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
        setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs).nodeA.inQ =
      gs.nodeA.inQ := fun _ => by
    split
    · rcases hPrev with rfl | rfl <;> rfl
    · rfl
  have hInQB' : ∀ (v : Binary32),
      (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
        setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs).nodeB.inQ =
      gs.nodeB.inQ := fun _ => by
    split
    · rcases hPrev with rfl | rfl <;> rfl
    · rfl
  have hOtherEdge : ∀ (vis : UInt8) (r0' rv' : Binary32) (ei' : Nat) (es' : EdgeSnap),
      MatchesEdge edges ei' es' → ei' ≠ prevNode.toNat * 2 + pa →
      MatchesEdge
        { edges with
          edgeVisits := setU8 edges.edgeVisits (prevNode.toNat * 2 + pa) vis
          edgeLastStep := setU64 edges.edgeLastStep (prevNode.toNat * 2 + pa) fifo.stepIdx
          edgeR0 := setB32 edges.edgeR0 (prevNode.toNat * 2 + pa) r0'
          edgeRVar := setB32 edges.edgeRVar (prevNode.toNat * 2 + pa) rv' }
        ei' es' := fun vis r0' rv' ei' es' hEs hne =>
    ⟨hEs.nxt, hEs.nxtGen, hEs.hasNext, hEs.detProb,
     by rw [getU8_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.visits,
     by rw [getU64_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.lastStep,
     by rw [getB32_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.r0,
     by rw [getB32_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.rVar,
     hEs.q0⟩
  have hSelfEdge : ∀ (v r0' rv' : Binary32), prevNode.toNat * 2 + pa < nEdgesFor 2 →
      MatchesEdge
        { edges with
          edgeVisits := setU8 edges.edgeVisits (prevNode.toNat * 2 + pa)
            (satIncVisit (getEdgeSnap gs prevNode pa).visits)
          edgeLastStep := setU64 edges.edgeLastStep (prevNode.toNat * 2 + pa) fifo.stepIdx
          edgeR0 := setB32 edges.edgeR0 (prevNode.toNat * 2 + pa) r0'
          edgeRVar := setB32 edges.edgeRVar (prevNode.toNat * 2 + pa) rv' }
        (prevNode.toNat * 2 + pa)
        { getEdgeSnap gs prevNode pa with
          visits := satIncVisit (getEdgeSnap gs prevNode pa).visits
          lastStep := (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
            setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs).stepIdx
          r0 := r0'
          rVar := rv' } := fun v r0' rv' hlt =>
    ⟨hE.nxt, hE.nxtGen, hE.hasNext, hE.detProb,
     getU8_set_self _ _ _ (by rw [hG.eWf.edgeVisitsSize]; exact hlt),
     by rw [getU64_set_self _ _ _ (by rw [hG.eWf.edgeLastStepSize]; exact hlt), hG.stepIdx, hEStepIdx v],
     getB32_set_self _ _ _ (by rw [hG.eWf.edgeR0Size]; exact hlt),
     getB32_set_self _ _ _ (by rw [hG.eWf.edgeRVarSize]; exact hlt),
     hE.q0⟩
  have hScSame : ∀ (x : Binary32),
      let n1 := if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
          { nodes with nodeRVar := setB32 nodes.nodeRVar prevNode.toNat x } else nodes
      n1.graphGen = 2 ∧ n1.confirmedCtrlEvents = gs.confirmedCtrlEvents ∧
      n1.compositeControllable = gs.compositeControllable ∧ n1.graphDetHit = gs.graphDetHit ∧
      n1.graphDetSeen = gs.graphDetSeen ∧ n1.diagNodeEvictions = 0 ∧
      n1.diagPlanBackups = gs.diagPlanBackups := fun _ => by
    dsimp only
    split <;> exact ⟨hG.graphGen, hG.confirmed, hG.comp, hG.detHit, hG.detSeen, hG.evict0, hG.backups⟩
  have hG2Eqs : ∀ (v : Binary32),
      let gs2 := if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
          setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := v } else gs
      gs2.confirmedCtrlEvents = gs.confirmedCtrlEvents ∧
      gs2.compositeControllable = gs.compositeControllable ∧
      gs2.graphDetHit = gs.graphDetHit ∧
      gs2.graphDetSeen = gs.graphDetSeen ∧
      gs2.diagPlanBackups = gs.diagPlanBackups ∧
      gs2.eA0 = gs.eA0 ∧ gs2.eA1 = gs.eA1 ∧ gs2.eB0 = gs.eB0 ∧ gs2.eB1 = gs.eB1 ∧
      gs2.fifo = gs.fifo ∧ gs2.hasPrevNode = gs.hasPrevNode ∧
      gs2.prevNode = gs.prevNode ∧ gs2.prevActPlan = gs.prevActPlan := fun _ => by
    dsimp only
    split
    · rcases hPrev with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMk : ∀ (gs2 : Or3GraphSnap) (es2 : EdgeSnap),
      gs2.stepIdx = gs.stepIdx → gs2.confirmedCtrlEvents = gs.confirmedCtrlEvents →
      gs2.compositeControllable = gs.compositeControllable →
      gs2.graphDetHit = gs.graphDetHit → gs2.graphDetSeen = gs.graphDetSeen →
      gs2.diagPlanBackups = gs.diagPlanBackups →
      gs2.nodeA.in0 = gs.nodeA.in0 → gs2.nodeB.in0 = gs.nodeB.in0 →
      gs2.nodeA.inQ = gs.nodeA.inQ → gs2.nodeB.inQ = gs.nodeB.inQ →
      gs2.eA0 = gs.eA0 → gs2.eA1 = gs.eA1 → gs2.eB0 = gs.eB0 → gs2.eB1 = gs.eB1 →
      gs2.fifo = gs.fifo → gs2.hasPrevNode = gs.hasPrevNode →
      gs2.prevNode = gs.prevNode → gs2.prevActPlan = gs.prevActPlan →
      es2.nxt = (getEdgeSnap gs prevNode pa).nxt →
      es2.hasNext = (getEdgeSnap gs prevNode pa).hasNext →
      ∀ n1 e1,
      Or3NodesWellFormed or3WitnessWire (satIncU64 fifo.stepIdx) n1 →
      Or3EdgesWellFormed or3WitnessWire e1 →
      n1.graphGen = 2 → n1.confirmedCtrlEvents = gs.confirmedCtrlEvents →
      n1.compositeControllable = gs.compositeControllable → n1.graphDetHit = gs.graphDetHit →
      n1.graphDetSeen = gs.graphDetSeen → n1.diagNodeEvictions = 0 →
      n1.diagPlanBackups = gs.diagPlanBackups →
      MatchesNode n1 1824 witnessKeyA gs2.nodeA →
      MatchesNode n1 208 witnessKeyB gs2.nodeB →
      MatchesEdge e1 (prevNode.toNat * 2 + pa) es2 →
      (∀ ei' es', MatchesEdge edges ei' es' → ei' ≠ prevNode.toNat * 2 + pa → MatchesEdge e1 ei' es') →
      MatchesOr3Graph n1 e1 fifo (setEdgeSnap gs2 prevNode pa es2) := by
    intro gs2 es2 hS hCo hCp hDh hDs hBk hIA hIB hQA hQB hEA0 hEA1 hEB0 hEB1
      hFf hHp hPn hPaE hENxt hEHas n1 e1 hNW hEW hGG hNC hNCp hNDh hNDs hNEv hNBk
      hMNA hMNB hSelf hOth
    have hNe208 : ((208 : UInt16) == 1824) = false := rfl
    have hNe10 : ((1 : Nat) == 0) = false := rfl
    rcases hPrev with rfl | rfl <;> rcases hPa with rfl | rfl <;>
      dsimp only [setEdgeSnap] <;>
      simp only [beq_self_eq_true, hNe208, hNe10, Bool.false_eq_true, ↓reduceIte]
    · exact {
        nWf := hNW, eWf := hEW, fWf := hG.fWf, stepIdx := hG.stepIdx.trans hS.symm,
        graphGen := hGG, confirmed := hNC.trans hCo.symm, comp := hNCp.trans hCp.symm,
        detHit := hNDh.trans hDh.symm, detSeen := hNDs.trans hDs.symm,
        evict0 := hNEv, backups := hNBk.trans hBk.symm,
        nodeA := hMNA, nodeB := hMNB, inADom := hIA ▸ hG.inADom, inBDom := hIB ▸ hG.inBDom,
        eA0 := hSelf, eA1 := hEA1 ▸ hOth 3649 _ hG.eA1 (by decide),
        eB0 := hEB0 ▸ hOth 416 _ hG.eB0 (by decide), eB1 := hEB1 ▸ hOth 417 _ hG.eB1 (by decide),
        eNextDom := ⟨fun h => by rw [hENxt]; exact hG.eNextDom.1 (hEHas ▸ h),
          hEA1 ▸ hG.eNextDom.2.1, hEB0 ▸ hG.eNextDom.2.2.1, hEB1 ▸ hG.eNextDom.2.2.2⟩,
        fifo := by rw [hFf, hQA, hQB]; exact hG.fifo,
        hasPrev := hG.hasPrev.trans hHp.symm, prevNode := hG.prevNode.trans hPn.symm,
        prevNodeGen := fun h => hG.prevNodeGen (hHp ▸ h),
        prevNodeDom := fun h => hPn ▸ hG.prevNodeDom (hHp ▸ h),
        prevAct := hG.prevAct.trans hPaE.symm, prevActLt := hPaE ▸ hG.prevActLt }
    · exact {
        nWf := hNW, eWf := hEW, fWf := hG.fWf, stepIdx := hG.stepIdx.trans hS.symm,
        graphGen := hGG, confirmed := hNC.trans hCo.symm, comp := hNCp.trans hCp.symm,
        detHit := hNDh.trans hDh.symm, detSeen := hNDs.trans hDs.symm,
        evict0 := hNEv, backups := hNBk.trans hBk.symm,
        nodeA := hMNA, nodeB := hMNB, inADom := hIA ▸ hG.inADom, inBDom := hIB ▸ hG.inBDom,
        eA0 := hEA0 ▸ hOth 3648 _ hG.eA0 (by decide), eA1 := hSelf,
        eB0 := hEB0 ▸ hOth 416 _ hG.eB0 (by decide), eB1 := hEB1 ▸ hOth 417 _ hG.eB1 (by decide),
        eNextDom := ⟨hEA0 ▸ hG.eNextDom.1,
          fun h => by rw [hENxt]; exact hG.eNextDom.2.1 (hEHas ▸ h),
          hEB0 ▸ hG.eNextDom.2.2.1, hEB1 ▸ hG.eNextDom.2.2.2⟩,
        fifo := by rw [hFf, hQA, hQB]; exact hG.fifo,
        hasPrev := hG.hasPrev.trans hHp.symm, prevNode := hG.prevNode.trans hPn.symm,
        prevNodeGen := fun h => hG.prevNodeGen (hHp ▸ h),
        prevNodeDom := fun h => hPn ▸ hG.prevNodeDom (hHp ▸ h),
        prevAct := hG.prevAct.trans hPaE.symm, prevActLt := hPaE ▸ hG.prevActLt }
    · exact {
        nWf := hNW, eWf := hEW, fWf := hG.fWf, stepIdx := hG.stepIdx.trans hS.symm,
        graphGen := hGG, confirmed := hNC.trans hCo.symm, comp := hNCp.trans hCp.symm,
        detHit := hNDh.trans hDh.symm, detSeen := hNDs.trans hDs.symm,
        evict0 := hNEv, backups := hNBk.trans hBk.symm,
        nodeA := hMNA, nodeB := hMNB, inADom := hIA ▸ hG.inADom, inBDom := hIB ▸ hG.inBDom,
        eA0 := hEA0 ▸ hOth 3648 _ hG.eA0 (by decide), eA1 := hEA1 ▸ hOth 3649 _ hG.eA1 (by decide),
        eB0 := hSelf, eB1 := hEB1 ▸ hOth 417 _ hG.eB1 (by decide),
        eNextDom := ⟨hEA0 ▸ hG.eNextDom.1, hEA1 ▸ hG.eNextDom.2.1,
          fun h => by rw [hENxt]; exact hG.eNextDom.2.2.1 (hEHas ▸ h), hEB1 ▸ hG.eNextDom.2.2.2⟩,
        fifo := by rw [hFf, hQA, hQB]; exact hG.fifo,
        hasPrev := hG.hasPrev.trans hHp.symm, prevNode := hG.prevNode.trans hPn.symm,
        prevNodeGen := fun h => hG.prevNodeGen (hHp ▸ h),
        prevNodeDom := fun h => hPn ▸ hG.prevNodeDom (hHp ▸ h),
        prevAct := hG.prevAct.trans hPaE.symm, prevActLt := hPaE ▸ hG.prevActLt }
    · exact {
        nWf := hNW, eWf := hEW, fWf := hG.fWf, stepIdx := hG.stepIdx.trans hS.symm,
        graphGen := hGG, confirmed := hNC.trans hCo.symm, comp := hNCp.trans hCp.symm,
        detHit := hNDh.trans hDh.symm, detSeen := hNDs.trans hDs.symm,
        evict0 := hNEv, backups := hNBk.trans hBk.symm,
        nodeA := hMNA, nodeB := hMNB, inADom := hIA ▸ hG.inADom, inBDom := hIB ▸ hG.inBDom,
        eA0 := hEA0 ▸ hOth 3648 _ hG.eA0 (by decide), eA1 := hEA1 ▸ hOth 3649 _ hG.eA1 (by decide),
        eB0 := hEB0 ▸ hOth 416 _ hG.eB0 (by decide), eB1 := hSelf,
        eNextDom := ⟨hEA0 ▸ hG.eNextDom.1, hEA1 ▸ hG.eNextDom.2.1,
          hEB0 ▸ hG.eNextDom.2.2.1, hEHas.trans hG.eNextDom.2.2.2⟩,
        fifo := by rw [hFf, hQA, hQB]; exact hG.fifo,
        hasPrev := hG.hasPrev.trans hHp.symm, prevNode := hG.prevNode.trans hPn.symm,
        prevNodeGen := fun h => hG.prevNodeGen (hHp ▸ h),
        prevNodeDom := fun h => hPn ▸ hG.prevNodeDom (hHp ▸ h),
        prevAct := hG.prevAct.trans hPaE.symm, prevActLt := hPaE ▸ hG.prevActLt }
  dsimp (config := { zetaHave := true }) only
  let rew64 := or2Widen (or2Admit32 rewNorm)
  let r0Old64 := or2Widen (getEdgeSnap gs prevNode pa).r0
  let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
  let ab64 := or2Widen or3AlphaInitBias
  let omAb64 := or2Sub64 PortableTrig.one64 ab64
  let fullErr := or2Sub64 rew64 (or2Add64 r0Old64 PortableTrig.zero64)
  let sqErr := or2Mul64 fullErr fullErr
  let newNRV := or2AdmitNonneg32 (or2Narrow (or2Add64
    (or2Mul64 omAb64 (or2Widen (or2AdmitNonneg32 (getNodeSnap gs prevNode).rVar)))
    (or2Mul64 ab64 sqErr)))
  let newR0 := (or2Admit32 (or2Narrow (or2Add64 r0Old64 (or2Mul64 ap64 (or2Sub64 rew64 r0Old64))))).project or3TdClip
  let newERV := or2AdmitNonneg32 (or2Narrow (or2Add64
    (or2Mul64 omAb64 (or2Widen (or2AdmitNonneg32 (getEdgeSnap gs prevNode pa).rVar)))
    (or2Mul64 ab64 sqErr)))
  let es2' : EdgeSnap :=
    { getEdgeSnap gs prevNode pa with
      visits := satIncVisit (getEdgeSnap gs prevNode pa).visits
      lastStep := (if 2 ≤ (satIncVisit (getEdgeSnap gs prevNode pa).visits).toNat then
        setNodeSnap gs prevNode { getNodeSnap gs prevNode with rVar := newNRV } else gs).stepIdx
      r0 := newR0
      rVar := newERV }
  exact hMk _ es2' (hEStepIdx newNRV) (hG2Eqs newNRV).1 (hG2Eqs newNRV).2.1 (hG2Eqs newNRV).2.2.1
    (hG2Eqs newNRV).2.2.2.1 (hG2Eqs newNRV).2.2.2.2.1 (hInADom' newNRV) (hInBDom' newNRV)
    (hInQA' newNRV) (hInQB' newNRV)
    (hG2Eqs newNRV).2.2.2.2.2.1 (hG2Eqs newNRV).2.2.2.2.2.2.1 (hG2Eqs newNRV).2.2.2.2.2.2.2.1
    (hG2Eqs newNRV).2.2.2.2.2.2.2.2.1 (hG2Eqs newNRV).2.2.2.2.2.2.2.2.2.1
    (hG2Eqs newNRV).2.2.2.2.2.2.2.2.2.2.1 (hG2Eqs newNRV).2.2.2.2.2.2.2.2.2.2.2.1
    (hG2Eqs newNRV).2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl _ _
    (by
      split
      · exact { hG.nWf with
          nodeRVarSize := (setB32_size _ _ _).trans hG.nWf.nodeRVarSize
          nodeRVarNonneg := or2ArrayAll_setB32 hG.nWf.nodeRVarNonneg _ (or2AdmitNonneg32_nonneg _) }
      · exact hG.nWf)
    (by
      exact { hG.eWf with
        edgeVisitsSize := (setU8_size _ _ _).trans hG.eWf.edgeVisitsSize
        edgeVisitsValid := or3ArrayAll_setU8 hG.eWf.edgeVisitsValid _ (satIncVisit_le _)
        edgeLastStepSize := (setU64_size _ _ _).trans hG.eWf.edgeLastStepSize
        edgeR0Size := (setB32_size _ _ _).trans hG.eWf.edgeR0Size
        edgeR0Finite := or2ArrayAll_setB32 hG.eWf.edgeR0Finite _ (or3ProjectTd_finite _)
        edgeRVarSize := (setB32_size _ _ _).trans hG.eWf.edgeRVarSize
        edgeRVarNonneg := or2ArrayAll_setB32 hG.eWf.edgeRVarNonneg _ (or2AdmitNonneg32_nonneg _) })
    (hScSame newNRV).1 (hScSame newNRV).2.1 (hScSame newNRV).2.2.1 (hScSame newNRV).2.2.2.1
    (hScSame newNRV).2.2.2.2.1 (hScSame newNRV).2.2.2.2.2.1 (hScSame newNRV).2.2.2.2.2.2
    (hNodesMatch newNRV).1 (hNodesMatch newNRV).2
    (hSelfEdge newNRV newR0 newERV (by rcases hPrev with rfl | rfl <;> rcases hPa with rfl | rfl <;> decide))
    (hOtherEdge (satIncVisit (getEdgeSnap gs prevNode pa).visits) newR0 newERV)

private theorem recordInEdge_sim (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs)
    (dst src : UInt16) (act : Nat)
    (hPair : (dst = 1824 ∧ src = 208 ∧ act = 0) ∨ (dst = 208 ∧ src = 1824 ∧ act = 1)) :
    let out := (recordInEdgeCosted (Or3Config.forWire or3WitnessWire) nodes dst src 2
      act.toUInt16).val
    let dstNs := getNodeSnap gs dst
    let ie := dstNs.in0
    let exists0 := ie.src == src && ie.srcGen == 2 && ie.act == act.toUInt16
    let gs' :=
      if exists0 then gs
      else setNodeSnap gs dst { dstNs with inHead := 1, in0 := ⟨src, act.toUInt16, 2⟩ }
    MatchesOr3Graph out edges fifo gs' := by
  dsimp only
  have hDstDom : dst = 1824 ∨ dst = 208 := by
    rcases hPair with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hDstN := matchesNode_get nodes edges fifo gs hG dst hDstDom
  have hInvFalse : (dst == src || decide ((Or3Config.forWire or3WitnessWire).nStates ≤ dst.toNat) ||
      decide ((Or3Config.forWire or3WitnessWire).nStates ≤ src.toNat) ||
      decide ((Or3Config.forWire or3WitnessWire).actCount ≤ act.toUInt16.toNat)) = false := by
    rcases hPair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hWfOut := recordInEdge_preserves_wf or3WitnessWire (satIncU64 fifo.stepIdx) nodes dst src 2
    act.toUInt16 hG.nWf (by rcases hPair with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide)
    (by rcases hPair with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide)
  unfold recordInEdgeCosted
  rw [CostedWith.ite_val, hInvFalse]
  simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val]
  have hScanEq : (or3FoldNatCosted inDeg false fun found k =>
      let ie := getInEdge nodes.inEdges (dst.toNat * inDeg + k)
      CostedWith.op .edgeUpdate (found || (ie.src == src && ie.srcGen == 2 && ie.act == act.toUInt16))).val =
      ((getNodeSnap gs dst).in0.src == src && (getNodeSnap gs dst).in0.srcGen == 2 &&
        (getNodeSnap gs dst).in0.act == act.toUInt16) := by
    unfold or3FoldNatCosted
    change (or3FoldNatRecCosted 16 0 false _).val = _
    unfold or3FoldNatRecCosted
    rw [CostedWith.charge_val, or3Bind_val, CostedWith.op_val]
    dsimp (config := { zetaHave := true }) only
    simp only [Nat.add_zero, hDstN.in0, Bool.false_or]
    refine or3FoldNatRecCosted_const _ _ 15 1 fun k hk1 hk2 => ?_
    rw [CostedWith.op_val, hDstN.inOther k hk1 (by unfold inDeg; omega)]
    have hZ : (Or3InEdge.empty.srcGen == 2) = false := rfl
    simp [hZ]
  rw [hScanEq, CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact hG
  · rename_i hNotEx
    rw [CostedWith.op_val]
    have hIn0Empty : (getNodeSnap gs dst).in0 = Or3InEdge.empty := by
      rcases hPair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases hG.inADom with hE | hI
        · exact hE
        · exfalso; apply hNotEx; change (gs.nodeA.in0.src == 208 && gs.nodeA.in0.srcGen == 2 &&
            gs.nodeA.in0.act == (0 : Nat).toUInt16) = true; rw [hI]; decide
      · rcases hG.inBDom with hE | hI
        · exact hE
        · exfalso; apply hNotEx; change (gs.nodeB.in0.src == 1824 && gs.nodeB.in0.srcGen == 2 &&
            gs.nodeB.in0.act == (1 : Nat).toUInt16) = true; rw [hI]; decide
    have hHead0 : getU8 nodes.nodeInHead dst.toNat = 0 := by
      rw [hDstN.inHead, hDstN.inHeadEq, hIn0Empty, inEdgeEmpty_beq]; rfl
    have hPos0 : (getU8 nodes.nodeInHead dst.toNat).toNat % inDeg = 0 := by rw [hHead0]; rfl
    have hNextPos1 : ((0 + 1) % inDeg).toUInt8 = 1 := by decide
    have hInESz : nodes.inEdges.size = nStatesFor 2 * inDeg := hG.nWf.inEdgesSize
    have hHdsz : nodes.nodeInHead.size = nStatesFor 2 := hG.nWf.nodeInHeadSize
    have hWfFin : Or3NodesWellFormed or3WitnessWire (satIncU64 fifo.stepIdx)
        { nodes with
          nodeInHead := setU8 nodes.nodeInHead dst.toNat
            (((getU8 nodes.nodeInHead dst.toNat).toNat % inDeg + 1) % inDeg).toUInt8
          inEdges := setInEdge nodes.inEdges
            (dst.toNat * inDeg + (getU8 nodes.nodeInHead dst.toNat).toNat % inDeg)
            ⟨src, act.toUInt16, 2⟩ } := by
      unfold recordInEdgeCosted at hWfOut
      rw [CostedWith.ite_val, hInvFalse] at hWfOut
      simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val, hScanEq, CostedWith.ite_val] at hWfOut
      rw [ite_eq_right hNotEx, CostedWith.op_val] at hWfOut
      exact hWfOut
    rw [hPos0, hNextPos1, Nat.add_zero] at hWfFin ⊢
    rcases hPair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hU1824 : (1824 : UInt16).toNat = 1824 := rfl
      rw [hU1824] at hWfFin ⊢
      refine { hG with
        nWf := hWfFin
        nodeA := { hG.nodeA with
          inHead := getU8_set_self _ 1824 _ (by rw [hHdsz]; decide)
          inHeadEq := by
            change (1 : UInt8) = if (Or3InEdge.mk 208 (0 : Nat).toUInt16 2 == Or3InEdge.empty) = true then 0 else 1
            rw [inEdge_ne_empty_of_gen2]; rfl
          in0 := getInEdge_set_self _ (1824 * inDeg) _ (by rw [hInESz]; decide)
          inOther := fun k hk1 hk2 => by
            rw [getInEdge_set_ne _ (1824 * inDeg) (1824 * inDeg + k) _ (by omega)]
            exact hG.nodeA.inOther k hk1 hk2 }
        nodeB := { hG.nodeB with
          inHead := by rw [getU8_set_ne _ 1824 208 _ (by decide)]; exact hG.nodeB.inHead
          in0 := by rw [getInEdge_set_ne _ (1824 * inDeg) (208 * inDeg) _ (by decide)]; exact hG.nodeB.in0
          inOther := fun k hk1 hk2 => by
            rw [getInEdge_set_ne _ (1824 * inDeg) (208 * inDeg + k) _ (by unfold inDeg at *; omega)]
            exact hG.nodeB.inOther k hk1 hk2 }
        inADom := Or.inr rfl }
    · have hU208 : (208 : UInt16).toNat = 208 := rfl
      rw [hU208] at hWfFin ⊢
      refine { hG with
        nWf := hWfFin
        nodeA := { hG.nodeA with
          inHead := by rw [getU8_set_ne _ 208 1824 _ (by decide)]; exact hG.nodeA.inHead
          in0 := by rw [getInEdge_set_ne _ (208 * inDeg) (1824 * inDeg) _ (by decide)]; exact hG.nodeA.in0
          inOther := fun k hk1 hk2 => by
            rw [getInEdge_set_ne _ (208 * inDeg) (1824 * inDeg + k) _ (by unfold inDeg at *; omega)]
            exact hG.nodeA.inOther k hk1 hk2 }
        nodeB := { hG.nodeB with
          inHead := getU8_set_self _ 208 _ (by rw [hHdsz]; decide)
          inHeadEq := by
            change (1 : UInt8) = if (Or3InEdge.mk 1824 (1 : Nat).toUInt16 2 == Or3InEdge.empty) = true then 0 else 1
            rw [inEdge_ne_empty_of_gen2]; rfl
          in0 := getInEdge_set_self _ (208 * inDeg) _ (by rw [hInESz]; decide)
          inOther := fun k hk1 hk2 => by
            rw [getInEdge_set_ne _ (208 * inDeg) (208 * inDeg + k) _ (by omega)]
            exact hG.nodeB.inOther k hk1 hk2 }
        inBDom := Or.inr rfl }

private theorem matchesOr3Graph_detHit
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
    (fifo : Or3FifoAndPrev) (gs : Or3GraphSnap)
    (hG : MatchesOr3Graph nodes edges fifo gs)
    (dh : Binary32) (hDhNn : Nonneg32 dh) :
    MatchesOr3Graph
      { nodes with graphDetHit := dh, graphDetSeen := satIncU64 nodes.graphDetSeen }
      edges fifo
      { gs with graphDetHit := dh, graphDetSeen := satIncU64 gs.graphDetSeen } :=
  { hG with
    nWf := { hG.nWf with graphDetHitNonneg := hDhNn }
    detHit := rfl
    detSeen := congrArg satIncU64 hG.detSeen
    nodeA := ⟨hG.nodeA.gen, hG.nodeA.keyEq, hG.nodeA.genOther, hG.nodeA.vExp, hG.nodeA.rVar,
      hG.nodeA.inQ, hG.nodeA.inQDom, hG.nodeA.inHead, hG.nodeA.inHeadEq, hG.nodeA.in0,
      hG.nodeA.inOther⟩
    nodeB := ⟨hG.nodeB.gen, hG.nodeB.keyEq, hG.nodeB.genOther, hG.nodeB.vExp, hG.nodeB.rVar,
      hG.nodeB.inQ, hG.nodeB.inQDom, hG.nodeB.inHead, hG.nodeB.inHeadEq, hG.nodeB.in0,
      hG.nodeB.inOther⟩ }

private theorem matchesEdge_update_tr
    (edges : Or3GraphEdges) (ei : Nat) (es : EdgeSnap)
    (hE : MatchesEdge edges ei es)
    (nxt : UInt16) (nxtGen : UInt32) (hasNext : UInt8) (detProb : Binary32)
    (hSz1 : ei < edges.edgeNext.size) (hSz2 : ei < edges.edgeNextGen.size)
    (hSz3 : ei < edges.edgeHasNext.size) (hSz4 : ei < edges.edgeDetProb.size) :
    MatchesEdge
      { edges with
        edgeNext := setU16 edges.edgeNext ei nxt
        edgeNextGen := setU32 edges.edgeNextGen ei nxtGen
        edgeHasNext := setU8 edges.edgeHasNext ei hasNext
        edgeDetProb := setB32 edges.edgeDetProb ei detProb }
      ei { es with nxt := nxt, nxtGen := nxtGen, hasNext := hasNext, detProb := detProb } :=
  ⟨getU16_set_self _ _ _ hSz1, getU32_set_self _ _ _ hSz2,
   getU8_set_self _ _ _ hSz3, getB32_set_self _ _ _ hSz4,
   hE.visits, hE.lastStep, hE.r0, hE.rVar, hE.q0⟩

private theorem matchesOr3Graph_setEdgeTr
    (nodes3 : Or3GraphNodes) (edges2 edges3 : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (gs3 : Or3GraphSnap) (u curNode : UInt16) (a : Nat) (es3 : EdgeSnap)
    (hG3 : MatchesOr3Graph nodes3 edges2 fifo gs3)
    (hE3Wf : Or3EdgesWellFormed or3WitnessWire edges3)
    (hCase : (u = 1824 ∧ a = 0 ∧ curNode = 1824) ∨
      (u = 1824 ∧ a = 1 ∧ curNode = 208) ∨
      (u = 208 ∧ a = 0 ∧ curNode = 1824))
    (hTrNxt : es3.hasNext ≠ 0 → es3.nxt = curNode)
    (hSelf : MatchesEdge edges3 (u.toNat * 2 + a) es3)
    (hOth : ∀ ei' es', MatchesEdge edges2 ei' es' → ei' ≠ u.toNat * 2 + a →
      MatchesEdge edges3 ei' es') :
    MatchesOr3Graph nodes3 edges3 fifo (setEdgeSnap gs3 u a es3) := by
  have hNe208 : ((208 : UInt16) == 1824) = false := rfl
  have hNe10 : ((1 : Nat) == 0) = false := rfl
  rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    dsimp only [setEdgeSnap] <;>
    simp only [beq_self_eq_true, hNe208, hNe10, Bool.false_eq_true, ↓reduceIte]
  · exact { hG3 with
      eWf := hE3Wf
      eA0 := hSelf
      eA1 := hOth 3649 _ hG3.eA1 (by decide)
      eB0 := hOth 416 _ hG3.eB0 (by decide)
      eB1 := hOth 417 _ hG3.eB1 (by decide)
      eNextDom := ⟨hTrNxt, hG3.eNextDom.2.1, hG3.eNextDom.2.2.1, hG3.eNextDom.2.2.2⟩ }
  · exact { hG3 with
      eWf := hE3Wf
      eA0 := hOth 3648 _ hG3.eA0 (by decide)
      eA1 := hSelf
      eB0 := hOth 416 _ hG3.eB0 (by decide)
      eB1 := hOth 417 _ hG3.eB1 (by decide)
      eNextDom := ⟨hG3.eNextDom.1, hTrNxt, hG3.eNextDom.2.2.1, hG3.eNextDom.2.2.2⟩ }
  · exact { hG3 with
      eWf := hE3Wf
      eA0 := hOth 3648 _ hG3.eA0 (by decide)
      eA1 := hOth 3649 _ hG3.eA1 (by decide)
      eB0 := hSelf
      eB1 := hOth 417 _ hG3.eB1 (by decide)
      eNextDom := ⟨hG3.eNextDom.1, hG3.eNextDom.2.1, hTrNxt, hG3.eNextDom.2.2.2⟩ }

private theorem finishPlannerBackups_sim
    (nodes4 : Or3GraphNodes) (edges3 : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (gs5 : Or3GraphSnap) (prevNode : UInt16) (pa : Nat)
    (hN4 : MatchesOr3Graph nodes4 edges3 fifo gs5)
    (hPrevDom0 : prevNode = 1824 ∨ prevNode = 208) (hPaDom0 : pa = 0 ∨ pa = 1) :
    let out := (finishPlannerBackupsCosted (Or3Config.forWire or3WitnessWire)
      nodes4 edges3 fifo prevNode pa).val
    out.wasReset = false ∧
    MatchesOr3Graph out.nodes out.edges out.fifo (graphPreStepTail gs5 prevNode pa) := by
  dsimp only
  have hFinBnd : (decide ((Or3Config.forWire or3WitnessWire).nStates ≤ prevNode.toNat) ||
      decide ((Or3Config.forWire or3WitnessWire).actCount ≤ pa)) = false := by
    rcases hPrevDom0 with hP | hP <;> rcases hPaDom0 with hA | hA <;> rw [hP, hA] <;> decide
  unfold finishPlannerBackupsCosted
  rw [CostedWith.ite_val, hFinBnd]
  simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val, CostedWith.op_val]
  have hB := backupEdge_sim nodes4 edges3 fifo gs5 hN4 prevNode pa hPrevDom0 hPaDom0
  have hRe := recomputeNodeVExp_sim nodes4
    (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges
    fifo (snapBackupEdge gs5 prevNode pa).1 hB.2 prevNode hPrevDom0
  have hReNn := recomputeNodeVExp_nonneg or3WitnessWire nodes4
    (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges
    fifo.stepIdx prevNode
  have hSetV := setNodeVExp_preserves_graph nodes4
    (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges
    fifo (snapBackupEdge gs5 prevNode pa).1 hB.2 prevNode hPrevDom0 _ hReNn
  rw [hRe] at hSetV
  have hOldV4 : getB32 nodes4.nodeVExp prevNode.toNat =
      (getNodeSnap (snapBackupEdge gs5 prevNode pa).1 prevNode).vExp := by
    have hPN4 := matchesNode_get nodes4 edges3 fifo gs5 hN4 prevNode hPrevDom0
    have hBkVExp : ∀ (g : Or3GraphSnap) (u : UInt16) (a : Nat),
        (u = 1824 ∨ u = 208) → (a = 0 ∨ a = 1) →
        (getNodeSnap (snapBackupEdge g u a).1 u).vExp = (getNodeSnap g u).vExp := by
      intro g u a hu ha
      unfold snapBackupEdge
      rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;> rfl
    rw [hPN4.vExp, hBkVExp gs5 prevNode pa hPrevDom0 hPaDom0]
  have hPush :
      let p := (CostedWith.ite (or3TieWindow.less
          (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.maxDiff ||
          or3TieWindow.less (abs32 (or2Admit32 (or2Sub32
            (recomputeNodeVExpCosted (Or3Config.forWire or3WitnessWire) nodes4
              (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges
              fifo.stepIdx prevNode).val
            (getB32 nodes4.nodeVExp prevNode.toNat)))))
        (fun _ => pushFifoCosted (Or3Config.forWire or3WitnessWire)
          { nodes4 with
            nodeVExp := setB32 nodes4.nodeVExp prevNode.toNat
              (recomputeNodeVExpCosted (Or3Config.forWire or3WitnessWire) nodes4
                (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges
                fifo.stepIdx prevNode).val }
          fifo prevNode)
        (fun _ => CostedWith.op .backup
          ⟨{ nodes4 with
             nodeVExp := setB32 nodes4.nodeVExp prevNode.toNat
               (recomputeNodeVExpCosted (Or3Config.forWire or3WitnessWire) nodes4
                 (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges
                 fifo.stepIdx prevNode).val },
           fifo⟩)).val
      MatchesOr3Graph p.nodes
        (backupEdgeCosted (Or3Config.forWire or3WitnessWire) nodes4 edges3 prevNode pa).val.edges p.fifo
        (let (gs6, md) := snapBackupEdge gs5 prevNode pa
         let newExp := snapRecomputeVExp gs6 prevNode
         let oldExp := (getNodeSnap gs6 prevNode).vExp
         let gs7 := setNodeSnap gs6 prevNode { getNodeSnap gs6 prevNode with vExp := newExp }
         let dExp := abs32 (or2Admit32 (or2Sub32 newExp oldExp))
         if or3TieWindow.less md || or3TieWindow.less dExp then snapPushFifo gs7 prevNode else gs7) := by
    dsimp only
    rw [hB.1, hRe, hOldV4, CostedWith.ite_val]
    split
    · exact pushFifo_sim _ _ _ _ hSetV prevNode hPrevDom0
    · rw [CostedWith.op_val]; exact hSetV
  exact ⟨trivial, runFifoBackups_sim _ _ _ _ hPush⟩

private theorem updatePlanner_sim
    (naNodes : Or3GraphNodes) (naEdges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (gs0 : Or3GraphSnap) (curNode : UInt16) (rewNorm : Binary32)
    (hG0 : MatchesOr3Graph naNodes naEdges fifo gs0)
    (hHasPrev0 : gs0.hasPrevNode = true)
    (hCurNDom : curNode = 1824 ∨ curNode = 208)
    (hCurLive0 : (getNodeSnap gs0 curNode).live = true)
    (hPrevLive0 : (getNodeSnap gs0 gs0.prevNode).live = true)
    (hTransCases :
      (gs0.prevNode = 1824 ∧ gs0.prevActPlan.toNat = 0 ∧ curNode = 1824) ∨
      (gs0.prevNode = 1824 ∧ gs0.prevActPlan.toNat = 1 ∧ curNode = 208) ∨
      (gs0.prevNode = 208 ∧ gs0.prevActPlan.toNat = 0 ∧ curNode = 1824))
    (hDetLt : gs0.graphDetSeen.toNat < tStale - 1)
    (hStepGt : or3MinEvalSeen < (satIncU64 fifo.stepIdx).toNat) :
    let pl := (updatePlannerCosted (Or3Config.forWire or3WitnessWire)
      naNodes naEdges fifo curNode rewNorm).val
    pl.wasReset = false ∧
    MatchesOr3Graph pl.nodes pl.edges pl.fifo
      (graphPreStepTail (graphPreStepMid gs0 curNode rewNorm) gs0.prevNode gs0.prevActPlan.toNat) := by
  dsimp only
  have hPrevDom0 : gs0.prevNode = 1824 ∨ gs0.prevNode = 208 := by
    rcases hTransCases with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hPaDom0 : gs0.prevActPlan.toNat = 0 ∨ gs0.prevActPlan.toNat = 1 := by
    rcases hTransCases with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  have hPN0 := matchesNode_get naNodes naEdges fifo gs0 hG0 gs0.prevNode hPrevDom0
  have hPrevG : getU32 naNodes.nodeGen fifo.prevNode.toNat = 2 := by
    rw [hG0.prevNode, hPN0.gen, hPrevLive0]; rfl
  have hInvalidF :
      (!fifo.hasPrevNode || decide ((Or3Config.forWire or3WitnessWire).nStates ≤ fifo.prevNode.toNat) ||
       decide ((Or3Config.forWire or3WitnessWire).actCount ≤ fifo.prevActPlan.toNat) ||
       decide ((Or3Config.forWire or3WitnessWire).nStates ≤ curNode.toNat) ||
       getU32 naNodes.nodeGen fifo.prevNode.toNat != fifo.prevNodeGen ||
       decide (getU32 naNodes.nodeGen fifo.prevNode.toNat < naNodes.graphGen)) = false := by
    rw [hPrevG, hG0.hasPrev, hHasPrev0, hG0.prevNode, hG0.prevAct,
      hG0.prevNodeGen hHasPrev0, hG0.graphGen]
    have hNsLt1 : decide ((Or3Config.forWire or3WitnessWire).nStates ≤ gs0.prevNode.toNat) = false := by
      rcases hPrevDom0 with h | h <;> rw [h] <;> decide
    have hActLt1 : decide ((Or3Config.forWire or3WitnessWire).actCount ≤ gs0.prevActPlan.toNat) = false := by
      rcases hPaDom0 with h | h <;> rw [h] <;> decide
    have hNsLt2 : decide ((Or3Config.forWire or3WitnessWire).nStates ≤ curNode.toNat) = false := by
      rcases hCurNDom with h | h <;> rw [h] <;> decide
    rw [hNsLt1, hActLt1, hNsLt2]; decide
  unfold updatePlannerCosted
  rw [CostedWith.ite_val, hInvalidF]
  simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val, hG0.prevNode, hG0.prevAct]
  have hAct2 : (Or3Config.forWire or3WitnessWire).actCount = 2 := rfl
  rw [hAct2]
  have hCC := checkCompositeCtrl_sim naNodes naEdges fifo gs0 hG0
    gs0.prevNode curNode gs0.prevActPlan.toNat hPrevDom0 hCurNDom hPaDom0 hCurLive0 hStepGt
  dsimp only at hCC
  generalize hN1Eq : (checkCompositeCtrlCosted (Or3Config.forWire or3WitnessWire)
      naNodes naEdges gs0.prevNode curNode gs0.prevActPlan.toNat).val = nodes1 at hCC ⊢
  let gs1 :=
    let oldEs := getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat
    let matchedNonSelf :=
      curNode != gs0.prevNode && oldEs.hasNext != 0 && oldEs.nxt == curNode && oldEs.nxtGen == 2
    let oa := if gs0.prevActPlan.toNat == 0 then 1 else 0
    let oEs := getEdgeSnap gs0 gs0.prevNode oa
    let hasDistinct := oEs.hasNext != 0 && (oEs.nxt != curNode || oEs.nxtGen != 2)
    if matchedNonSelf && hasDistinct then
      let cnt' := satIncU64 gs0.confirmedCtrlEvents
      { gs0 with
        confirmedCtrlEvents := cnt'
        compositeControllable :=
          gs0.compositeControllable || decide (confirmedCtrlThreshold ≤ cnt'.toNat) }
    else gs0
  have hGs1Eqs :
      gs1.stepIdx = gs0.stepIdx ∧
      gs1.graphDetSeen = gs0.graphDetSeen ∧
      getEdgeSnap gs1 gs0.prevNode gs0.prevActPlan.toNat =
        getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat ∧
      (getNodeSnap gs1 curNode).live = true := by
    have hGen : ∀ (b : Bool) (c : UInt64) (cc : Bool),
        let g := if b then { gs0 with confirmedCtrlEvents := c, compositeControllable := cc } else gs0
        g.stepIdx = gs0.stepIdx ∧
        g.graphDetSeen = gs0.graphDetSeen ∧
        getEdgeSnap g gs0.prevNode gs0.prevActPlan.toNat =
          getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat ∧
        (getNodeSnap g curNode).live = (getNodeSnap gs0 curNode).live := fun b _ _ => by
      cases b
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · rcases hPrevDom0 with hP | hP <;> rcases hPaDom0 with hA | hA <;> rw [hP, hA] <;> rfl
        · rcases hCurNDom with hC | hC <;> rw [hC] <;> rfl
    have h :
        gs1.stepIdx = gs0.stepIdx ∧
        gs1.graphDetSeen = gs0.graphDetSeen ∧
        getEdgeSnap gs1 gs0.prevNode gs0.prevActPlan.toNat =
          getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat ∧
        (getNodeSnap gs1 curNode).live = (getNodeSnap gs0 curNode).live := hGen _ _ _
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hCurLive0⟩
  have hRew := updatePlannerReward_sim nodes1 naEdges fifo gs1 hCC
    gs0.prevNode gs0.prevActPlan.toNat rewNorm hPrevDom0 hPaDom0
  dsimp only at hRew
  rw [hGs1Eqs.2.2.1] at hRew
  generalize hR2Eq : (updatePlannerRewardCosted (Or3Config.forWire or3WitnessWire)
      nodes1 naEdges fifo.prevScalBuf gs0.prevNode
      (gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat) fifo.stepIdx
      rewNorm).val = rewOut at hRew ⊢
  let oldEs := getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat
  let visits' := satIncVisit oldEs.visits
  let r0Old64 := or2Widen oldEs.r0
  let rew64 := or2Widen (or2Admit32 rewNorm)
  let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
  let ab64 := or2Widen or3AlphaInitBias
  let omAb64 := or2Sub64 PortableTrig.one64 ab64
  let fullErr := or2Sub64 rew64 (or2Add64 r0Old64 PortableTrig.zero64)
  let sqErr := or2Mul64 fullErr fullErr
  let oldERV := or2Widen (or2AdmitNonneg32 oldEs.rVar)
  let newERV := or2AdmitNonneg32
    (or2Narrow (or2Add64 (or2Mul64 omAb64 oldERV) (or2Mul64 ab64 sqErr)))
  let gs2 :=
    if 2 ≤ visits'.toNat then
      let pNs := getNodeSnap gs1 gs0.prevNode
      let oldNRV := or2Widen (or2AdmitNonneg32 pNs.rVar)
      let newNRV := or2AdmitNonneg32
        (or2Narrow (or2Add64 (or2Mul64 omAb64 oldNRV) (or2Mul64 ab64 sqErr)))
      setNodeSnap gs1 gs0.prevNode { pNs with rVar := newNRV }
    else gs1
  let newR0 :=
    (or2Admit32 (or2Narrow (or2Add64 r0Old64 (or2Mul64 ap64 (or2Sub64 rew64 r0Old64))))).project
      or3TdClip
  let es2 : EdgeSnap :=
    { oldEs with visits := visits', lastStep := gs2.stepIdx, r0 := newR0, rVar := newERV }
  let gs2' := setEdgeSnap gs2 gs0.prevNode gs0.prevActPlan.toNat es2
  have hSetEProps : ∀ (g : Or3GraphSnap) (u : UInt16) (a : Nat) (e : EdgeSnap),
      (u = 1824 ∨ u = 208) → (a = 0 ∨ a = 1) →
      (getNodeSnap (setEdgeSnap g u a e) curNode).live = (getNodeSnap g curNode).live ∧
      (setEdgeSnap g u a e).graphDetSeen = g.graphDetSeen ∧
      getEdgeSnap (setEdgeSnap g u a e) u a = e := by
    intro g u a e hu ha
    rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;>
      (refine ⟨?_, rfl, rfl⟩; rcases hCurNDom with hC | hC <;> rw [hC] <;> rfl)
  have hSetNProps : ∀ (g : Or3GraphSnap) (u : UInt16) (rv : Binary32),
      (u = 1824 ∨ u = 208) →
      (getNodeSnap (setNodeSnap g u { getNodeSnap g u with rVar := rv }) curNode).live =
        (getNodeSnap g curNode).live ∧
      (setNodeSnap g u { getNodeSnap g u with rVar := rv }).graphDetSeen = g.graphDetSeen ∧
      (setNodeSnap g u { getNodeSnap g u with rVar := rv }).stepIdx = g.stepIdx := by
    intro g u rv hu
    rcases hu with rfl | rfl <;>
      (refine ⟨?_, rfl, rfl⟩; rcases hCurNDom with hC | hC <;> rw [hC] <;> rfl)
  have hCurLive2 : (getNodeSnap gs2' curNode).live = true := by
    dsimp only [gs2', gs2]
    rw [(hSetEProps _ _ _ _ hPrevDom0 hPaDom0).1]
    by_cases hV : 2 ≤ visits'.toNat
    · simp only [hV, ↓reduceIte, (hSetNProps _ _ _ hPrevDom0).1, hGs1Eqs.2.2.2]
    · simp only [hV, ↓reduceIte, hGs1Eqs.2.2.2]
  have hCurG2 : getU32 rewOut.1.nodeGen curNode.toNat = 2 := by
    have hCN := matchesNode_get rewOut.1 rewOut.2 fifo gs2' hRew curNode hCurNDom
    rw [hCN.gen, hCurLive2]; rfl
  have hE2 := matchesEdge_get rewOut.2 rewOut.1 fifo gs2' hRew
    gs0.prevNode gs0.prevActPlan.toNat hPrevDom0 hPaDom0
  rw [(hSetEProps _ _ _ _ hPrevDom0 hPaDom0).2.2] at hE2
  have hDetSeen2 : gs2'.graphDetSeen = gs0.graphDetSeen := by
    dsimp only [gs2', gs2]
    rw [(hSetEProps _ _ _ _ hPrevDom0 hPaDom0).2.1]
    by_cases hV : 2 ≤ visits'.toNat
    · simp only [hV, ↓reduceIte, (hSetNProps _ _ _ hPrevDom0).2.1, hGs1Eqs.2.1]
    · simp only [hV, ↓reduceIte, hGs1Eqs.2.1]
  have hNoTrig : decide (tStale ≤ (satIncU64 rewOut.1.graphDetSeen).toNat) = false := by
    rw [hRew.detSeen, hDetSeen2]
    have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
    have hNe : (gs0.graphDetSeen == or2U64Max) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [heq, hMax] at hDetLt; unfold tStale at hDetLt; omega
    have hInc : (satIncU64 gs0.graphDetSeen).toNat = gs0.graphDetSeen.toNat + 1 := by
      unfold satIncU64
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
      unfold tStale at hDetLt; omega
    exact decide_eq_false (by omega)
  rw [hCurG2, hE2.hasNext, hE2.detProb, hE2.nxt, hE2.nxtGen]
  dsimp only [es2]
  rw [CostedWith.ite_val]
  have hTrigEq :
      (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext == 2 &&
           !(getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb.less or3DetThresh) = true
       then
         ({ rewOut.1 with
            graphDetHit := or2AdmitNonneg32 (or2Narrow (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext != 0 &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt == curNode &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen == 2) = true
              then or2Add64 (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)) (or2Widen or3EtaLin)
              else or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit))),
            graphDetSeen := satIncU64 rewOut.1.graphDetSeen },
          rewOut.1.diagNodeEvictions == 0 &&
            decide (tStale ≤ (satIncU64 rewOut.1.graphDetSeen).toNat) &&
            (or2AdmitNonneg32 (or2Narrow (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext != 0 &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt == curNode &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen == 2) = true
              then or2Add64 (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)) (or2Widen or3EtaLin)
              else or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)))).less or3DetThresh)
       else (rewOut.1, false)).2 = false := by
    split
    · dsimp only; rw [hNoTrig]; simp
    · rfl
  rw [hTrigEq]
  simp only [Bool.false_eq_true, ↓reduceIte, or3Bind_val]
  let nodes3 :=
    if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext == 2 &&
        !(getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb.less or3DetThresh) = true
    then
      { rewOut.1 with
        graphDetHit := or2AdmitNonneg32 (or2Narrow (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext != 0 &&
          (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt == curNode &&
          (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen == 2) = true
          then or2Add64 (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)) (or2Widen or3EtaLin)
          else or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit))),
        graphDetSeen := satIncU64 rewOut.1.graphDetSeen }
    else rewOut.1
  let gs3 :=
    if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext == 2 &&
        !(getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb.less or3DetThresh) = true
    then
      { gs2' with
        graphDetHit := or2AdmitNonneg32 (or2Narrow (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext != 0 &&
          (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt == curNode &&
          (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen == 2) = true
          then or2Add64 (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen gs2'.graphDetHit)) (or2Widen or3EtaLin)
          else or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen gs2'.graphDetHit))),
        graphDetSeen := satIncU64 gs2'.graphDetSeen }
    else gs2'
  have hNodes3Eq :
      (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext == 2 &&
          !(getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb.less or3DetThresh) = true
       then
         ({ rewOut.1 with
            graphDetHit := or2AdmitNonneg32 (or2Narrow (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext != 0 &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt == curNode &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen == 2) = true
              then or2Add64 (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)) (or2Widen or3EtaLin)
              else or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit))),
            graphDetSeen := satIncU64 rewOut.1.graphDetSeen },
          rewOut.1.diagNodeEvictions == 0 &&
            decide (tStale ≤ (satIncU64 rewOut.1.graphDetSeen).toNat) &&
            (or2AdmitNonneg32 (or2Narrow (if ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext != 0 &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt == curNode &&
              (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen == 2) = true
              then or2Add64 (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)) (or2Widen or3EtaLin)
              else or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)) (or2Widen rewOut.1.graphDetHit)))).less or3DetThresh)
       else (rewOut.1, false)).1 = nodes3 := by
    dsimp only [nodes3]; split <;> rfl
  rw [hNodes3Eq]
  have hG3 : MatchesOr3Graph nodes3 rewOut.2 fifo gs3 := by
    dsimp only [nodes3, gs3]
    cases hDet : ((getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext == 2 &&
        !(getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb.less or3DetThresh)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRew
    · simp only [↓reduceIte, hRew.detHit]
      exact matchesOr3Graph_detHit rewOut.1 rewOut.2 fifo gs2' hRew _ (or2AdmitNonneg32_nonneg _)
  let trOut := stepEdgeTransition curNode 2
    (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt
    (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen
    (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext
    (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb
  let edges3 : Or3GraphEdges :=
    { rewOut.2 with
      edgeNext := setU16 rewOut.2.edgeNext (gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat) trOut.edgeNext
      edgeNextGen := setU32 rewOut.2.edgeNextGen (gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat) trOut.edgeNextGen
      edgeHasNext := setU8 rewOut.2.edgeHasNext (gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat) trOut.edgeHasNext
      edgeDetProb := setB32 rewOut.2.edgeDetProb (gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat) trOut.edgeDetProb }
  let es3 : EdgeSnap :=
    { es2 with
      nxt := trOut.edgeNext, nxtGen := trOut.edgeNextGen,
      hasNext := trOut.edgeHasNext, detProb := trOut.edgeDetProb }
  let gs4 := setEdgeSnap gs3 gs0.prevNode gs0.prevActPlan.toNat es3
  have hTrNxtEq : trOut.edgeHasNext ≠ 0 → trOut.edgeNext = curNode := by
    intro hNz
    have hOldNxt : (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext ≠ 0 →
        (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt = curNode := by
      intro hO
      rcases hTransCases with ⟨hP, hA, hC⟩ | ⟨hP, hA, hC⟩ | ⟨hP, hA, hC⟩
      · rw [hP, hA] at hO ⊢; rw [hC]; exact hG0.eNextDom.1 hO
      · rw [hP, hA] at hO ⊢; rw [hC]; exact hG0.eNextDom.2.1 hO
      · rw [hP, hA] at hO ⊢; rw [hC]; exact hG0.eNextDom.2.2.1 hO
    dsimp only [trOut] at hNz ⊢
    unfold stepEdgeTransition at hNz ⊢
    dsimp (config := { zetaHave := true }) only at hNz ⊢
    split
    · rfl
    · rename_i hNot0
      have hONz : (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext ≠ 0 :=
        fun h => hNot0 (beq_iff_eq.mpr h)
      split
      · exact hOldNxt hONz
      · split
        · rfl
        · exact hOldNxt hONz
  have hE3Wf : Or3EdgesWellFormed or3WitnessWire edges3 := by
    have hE0' := matchesEdge_get naEdges naNodes fifo gs0 hG0
      gs0.prevNode gs0.prevActPlan.toNat hPrevDom0 hPaDom0
    have hEiLt : gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat < nEdgesFor 2 := by
      rcases hPrevDom0 with hP | hP <;> rcases hPaDom0 with hA | hA <;> rw [hP, hA] <;> decide
    have hTrProps := edgeHasNext_domain_and_transition (nStatesFor 2)
      curNode (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxt 2
      (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).nxtGen
      (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).hasNext
      (getEdgeSnap gs0 gs0.prevNode gs0.prevActPlan.toNat).detProb
      (by rcases hCurNDom with hC | hC <;> rw [hC] <;> decide)
      (by
        rw [← hE0'.nxt]
        have hLt : gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat < naEdges.edgeNext.size := by
          rw [hG0.eWf.edgeNextSize]; exact hEiLt
        unfold getU16; simp only [hLt, ↓reduceDIte]
        exact hG0.eWf.edgeNextValid _ hLt)
      (by
        rw [← hE0'.hasNext]
        have hLt : gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat < naEdges.edgeHasNext.size := by
          rw [hG0.eWf.edgeHasNextSize]; exact hEiLt
        unfold getU8; simp only [hLt, ↓reduceDIte]
        exact hG0.eWf.edgeHasNextValid _ hLt)
    exact
      { hRew.eWf with
        edgeNextSize := (setU16_size _ _ _).trans hRew.eWf.edgeNextSize
        edgeNextValid := or2ArrayAll_setU16 hRew.eWf.edgeNextValid _ hTrProps.1
        edgeNextGenSize := (setU32_size _ _ _).trans hRew.eWf.edgeNextGenSize
        edgeHasNextSize := (setU8_size _ _ _).trans hRew.eWf.edgeHasNextSize
        edgeHasNextValid := or3ArrayAll_setU8 hRew.eWf.edgeHasNextValid _ hTrProps.2.1
        edgeDetProbSize := (setB32_size _ _ _).trans hRew.eWf.edgeDetProbSize
        edgeDetProbNonneg := or2ArrayAll_setB32 hRew.eWf.edgeDetProbNonneg _ hTrProps.2.2.1 }
  have hG4 : MatchesOr3Graph nodes3 edges3 fifo gs4 := by
    have hOth : ∀ ei' es', MatchesEdge rewOut.2 ei' es' →
        ei' ≠ gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat →
        MatchesEdge edges3 ei' es' := fun ei' es' hEs hne =>
      ⟨by rw [getU16_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.nxt,
       by rw [getU32_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.nxtGen,
       by rw [getU8_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.hasNext,
       by rw [getB32_set_ne _ _ _ _ (Ne.symm hne)]; exact hEs.detProb,
       hEs.visits, hEs.lastStep, hEs.r0, hEs.rVar, hEs.q0⟩
    have hlt : gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat < nEdgesFor 2 := by
      rcases hPrevDom0 with hP | hP <;> rcases hPaDom0 with hA | hA <;> rw [hP, hA] <;> decide
    have hSelf := matchesEdge_update_tr rewOut.2
      (gs0.prevNode.toNat * 2 + gs0.prevActPlan.toNat)
      es2 hE2
      trOut.edgeNext trOut.edgeNextGen trOut.edgeHasNext trOut.edgeDetProb
      (by rw [hRew.eWf.edgeNextSize]; exact hlt)
      (by rw [hRew.eWf.edgeNextGenSize]; exact hlt)
      (by rw [hRew.eWf.edgeHasNextSize]; exact hlt)
      (by rw [hRew.eWf.edgeDetProbSize]; exact hlt)
    exact matchesOr3Graph_setEdgeTr nodes3 rewOut.2 edges3 fifo gs3 gs0.prevNode curNode
      gs0.prevActPlan.toNat es3
      hG3 hE3Wf hTransCases hTrNxtEq hSelf hOth
  let gs5 :=
    if !trOut.edgeDetProb.less or3DetThresh && curNode != gs0.prevNode then
      let dstNs := getNodeSnap gs4 curNode
      let ie := dstNs.in0
      let exists0 := ie.src == gs0.prevNode && ie.srcGen == 2 && ie.act == gs0.prevActPlan.toNat.toUInt16
      if exists0 then gs4
      else setNodeSnap gs4 curNode { dstNs with inHead := 1, in0 := ⟨gs0.prevNode, gs0.prevActPlan.toNat.toUInt16, 2⟩ }
    else gs4
  have hN4 :
      let n4 := (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != gs0.prevNode)
        (fun _ => recordInEdgeCosted (Or3Config.forWire or3WitnessWire) nodes3 curNode
          gs0.prevNode fifo.prevNodeGen gs0.prevActPlan.toNat.toUInt16)
        (fun _ => CostedWith.op .edgeUpdate nodes3)).val
      MatchesOr3Graph n4 edges3 fifo gs5 := by
    dsimp only [gs5]
    rw [CostedWith.ite_val]
    cases hCond : (!trOut.edgeDetProb.less or3DetThresh && curNode != gs0.prevNode)
    · simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
      exact hG4
    · simp only [↓reduceIte]
      have hNe : curNode ≠ gs0.prevNode := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hCond).2
      have hPair : (curNode = 1824 ∧ gs0.prevNode = 208 ∧ gs0.prevActPlan.toNat = 0) ∨
          (curNode = 208 ∧ gs0.prevNode = 1824 ∧ gs0.prevActPlan.toNat = 1) := by
        rcases hTransCases with ⟨hP, _, hC⟩ | ⟨hP, hA, hC⟩ | ⟨hP, hA, hC⟩
        · exact absurd (hC.trans hP.symm) hNe
        · exact Or.inr ⟨hC, hP, hA⟩
        · exact Or.inl ⟨hC, hP, hA⟩
      rw [hG0.prevNodeGen hHasPrev0]
      exact recordInEdge_sim nodes3 edges3 fifo gs4 hG4 curNode gs0.prevNode
        gs0.prevActPlan.toNat hPair
  generalize hN4Eq : (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != gs0.prevNode)
      (fun _ => recordInEdgeCosted (Or3Config.forWire or3WitnessWire) nodes3 curNode
        gs0.prevNode fifo.prevNodeGen gs0.prevActPlan.toNat.toUInt16)
      (fun _ => CostedWith.op .edgeUpdate nodes3)).val = nodes4 at hN4 ⊢
  have hMidEq : gs5 = graphPreStepMid gs0 curNode rewNorm := rfl
  rw [hMidEq] at hN4
  exact finishPlannerBackups_sim nodes4 edges3 fifo
    (graphPreStepMid gs0 curNode rewNorm) gs0.prevNode gs0.prevActPlan.toNat hN4 hPrevDom0 hPaDom0

private theorem graphPreStepSnap_fst (gs : Or3GraphSnap) (n : Nat) :
    (graphPreStepSnap gs n).1 =
      graphPreStepTail
        (graphPreStepMid (snapAllocNode gs (if or3WitnessCurVal n == 100 then 1824 else 208))
          (if or3WitnessCurVal n == 100 then 1824 else 208) (or3WitnessRew n))
        (snapAllocNode gs (if or3WitnessCurVal n == 100 then 1824 else 208)).prevNode
        (snapAllocNode gs (if or3WitnessCurVal n == 100 then 1824 else 208)).prevActPlan.toNat := by
  unfold graphPreStepSnap
  dsimp (config := { zetaHave := true }) only

private theorem graphPreStepSnap_q (gs : Or3GraphSnap) (n : Nat) :
    (graphPreStepSnap gs n).2.1 =
      snapOverlay (graphPreStepSnap gs n).1
        (if or3WitnessCurVal n == 100 then 1824 else 208) := by
  rw [graphPreStepSnap_fst]
  unfold graphPreStepSnap
  dsimp (config := { zetaHave := true }) only

private theorem graphPreStepSnap_cur (gs : Or3GraphSnap) (n : Nat) :
    (graphPreStepSnap gs n).2.2 =
      (if or3WitnessCurVal n == 100 then 1824 else 208) := by
  unfold graphPreStepSnap
  dsimp (config := { zetaHave := true }) only

private theorem witness_graph_preStep_sim (st : Or3State) (gs : Or3GraphSnap) (n : Nat)
    (hnLo : 20 ≤ n) (hnHi : n ≤ 33)
    (hDisc : MatchesOr3Disc st (discSnapRun n))
    (hG : MatchesOr3Graph st.nodes st.edges st.fifo gs)
    (hDetLt : gs.graphDetSeen.toNat < tStale - 1)
    (hStepN : gs.stepIdx.toNat = n)
    (hPrevMatch : gs.hasPrevNode = true ∧
      gs.prevNode = (if or3WitnessCurVal (n - 1) == 100 then 1824 else 208) ∧
      gs.prevActPlan = (or3WitnessAct (n - 1)).toUInt32 ∧
      (getNodeSnap gs gs.prevNode).live = true ∧
      (gs.nodeA.live = false → gs.nodeA.inQ = 0) ∧
      (gs.nodeB.live = false → gs.nodeB.inQ = 0) ∧
      (getNodeSnap (graphPreStepSnap gs n).1 (graphPreStepSnap gs n).2.2).live = true) :
    let pre := or3WitnessPreAt st n
    let snap := graphPreStepSnap gs n
    pre.planActive = true ∧
    pre.curNode = snap.2.2 ∧
    pre.qVals = #[snap.2.1.1, snap.2.1.2] ∧
    MatchesOr3Graph pre.state.nodes pre.state.edges pre.state.fifo snap.1 := by
  dsimp only
  have hPos : decide (0 < n) = true := decide_eq_true (by omega)
  have hStepNz : (st.fifo.stepIdx != 0) = true := by
    rw [hG.stepIdx, bne_iff_ne]
    intro heq; rw [heq] at hStepN; simp at hStepN; omega
  have hDo : (decide (0 < n) && st.fifo.stepIdx != 0) = true := by rw [hPos, hStepNz]; rfl
  have hDoD : (decide (0 < n) && (discSnapRun n).stepIdx != 0) = true := by
    rw [← hDisc.stepIdx]; exact hDo
  have hHC : (discStepSnap (discSnapRun n) n).2 = false :=
    (witness_disc_facts.2.2.2.2.2.2 n hnHi hnLo).2
  have hUpd := witness_updateStateChannels_sim st (discSnapRun n) n hDisc hDoD
    (witness_disc_facts.1 (n + 1) (by omega))
  dsimp only at hUpd
  have hAshIn := witness_disc_ash_in n hnLo hnHi
  have hInNext : (discStepSnap (discSnapRun n) n).1.inState = true := hAshIn.1
  have hAshNext : (discStepSnap (discSnapRun n) n).1.activeSetHash = witnessActiveHash := hAshIn.2
  have hCurDom : or3WitnessCurVal n = 100 ∨ or3WitnessCurVal n = 200 := by
    unfold or3WitnessCurVal
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  let curNode : UInt16 := if or3WitnessCurVal n == 100 then 1824 else 208
  have hCurNDom : curNode = 1824 ∨ curNode = 208 := by
    dsimp only [curNode]; rcases hCurDom with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hKeyEq : (if curNode == 1824 then witnessKeyA else witnessKeyB) =
      (if or3WitnessCurVal n == 100 then witnessKeyA else witnessKeyB) := by
    rcases hCurDom with h | h <;> simp only [curNode, h] <;> rfl
  have hToksN : (or3WitnessCur (or3WitnessCurVal n)).curToks =
      #[Or2PrevTok.mk 0 (or3WitnessCurVal n)] := rfl
  generalize hUpdEq : (updateStateChannelsCosted (Or3Config.forWire or3WitnessWire)
      or3WitnessChan.chans or3WitnessChan.nChans
      #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] #[Or2PrevTok.mk 0 (or3WitnessCurVal n)]
      st.fifo.stepIdx (or3WitnessAct (n - 1)) st.disc).val = upd at hUpd
  have hHCF : upd.2 = false := hUpd.1.trans hHC
  have hCh1 : upd.1.ctrlChans = #[0] := by
    rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hInNext]; rfl
  have hNotEmp : upd.1.ctrlChans.isEmpty = false := by rw [hCh1]; rfl
  have hZKey : (computeStateKeyCosted or3WitnessChan.chans upd.1.ctrl
      (or3WitnessCur (or3WitnessCurVal n)).curPresent
      (or3WitnessCur (or3WitnessCurVal n)).curSlotVal
      upd.1.ctrlChans upd.1.activeSetHash).val =
      if curNode == 1824 then witnessKeyA else witnessKeyB := by
    rw [hKeyEq]
    exact witness_computeStateKey { st with disc := upd.1 } (or3WitnessCurVal n) hCh1
      (by rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hInNext])
      hUpd.2.1
      (by rw [hUpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAshNext]) hCurDom
  have hAlloc := findOrAllocNode_sim st.nodes st.edges st.fifo gs hG curNode hCurNDom
    (by rcases hCurNDom with h | h <;> rw [h]
        · exact hPrevMatch.2.2.2.2.1
        · exact hPrevMatch.2.2.2.2.2.1)
  dsimp only at hAlloc
  generalize hNaEq : (findOrAllocNodeCosted (Or3Config.forWire or3WitnessWire)
      st.nodes st.edges st.fifo.stepIdx
      (if curNode == 1824 then witnessKeyA else witnessKeyB)).val = na at hAlloc
  have hG0 := hAlloc.2
  let gs0 := snapAllocNode gs curNode
  have hGs0Base : gs0.hasPrevNode = gs.hasPrevNode ∧ gs0.prevNode = gs.prevNode ∧
      gs0.prevActPlan = gs.prevActPlan ∧ gs0.graphDetSeen = gs.graphDetSeen ∧
      gs0.stepIdx = gs.stepIdx := by
    unfold gs0 snapAllocNode
    dsimp (config := { zetaHave := true }) only
    cases hL : (getNodeSnap gs curNode).live
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hCurNDom with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨by simp only [↓reduceIte], by simp only [↓reduceIte], by simp only [↓reduceIte],
        by simp only [↓reduceIte], by simp only [↓reduceIte]⟩
  have hCurLive0 : (getNodeSnap gs0 curNode).live = true := by
    unfold gs0 snapAllocNode
    dsimp (config := { zetaHave := true }) only
    cases hL : (getNodeSnap gs curNode).live
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hCurNDom with h | h <;> rw [h] <;> rfl
    · simp only [↓reduceIte]; exact hL
  have hPrevLive0 : (getNodeSnap gs0 gs0.prevNode).live = true := by
    rw [hGs0Base.2.1]
    have hPL := hPrevMatch.2.2.2.1
    unfold gs0 snapAllocNode
    dsimp (config := { zetaHave := true }) only
    cases hL : (getNodeSnap gs curNode).live
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hCurNDom with hC | hC <;> rcases hG.prevNodeDom hPrevMatch.1 with hP | hP
      · rw [hC, hP]; rfl
      · rw [hP] at hPL; rw [hC, hP]; exact hPL
      · rw [hP] at hPL; rw [hC, hP]; exact hPL
      · rw [hC, hP]; rfl
    · simp only [↓reduceIte]; exact hPL
  have hTransCases :
      (gs0.prevNode = 1824 ∧ gs0.prevActPlan.toNat = 0 ∧ curNode = 1824) ∨
      (gs0.prevNode = 1824 ∧ gs0.prevActPlan.toNat = 1 ∧ curNode = 208) ∨
      (gs0.prevNode = 208 ∧ gs0.prevActPlan.toNat = 0 ∧ curNode = 1824) := by
    rw [hGs0Base.2.1, hGs0Base.2.2.1, hPrevMatch.2.1, hPrevMatch.2.2.1]
    dsimp only [curNode]
    unfold or3WitnessCurVal or3WitnessAct
    have hMod : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hMod with h0 | h1 | h2
    · left; have hN : n % 3 = 1 := by omega
      exact ⟨by simp [h0], by simp [h0], by simp [hN]⟩
    · right; left; have hN : n % 3 = 2 := by omega
      exact ⟨by simp [h1], by simp [h1], by simp [hN]⟩
    · right; right; have hN : n % 3 = 0 := by omega
      exact ⟨by simp [h2], by simp [h2], by simp [hN]⟩
  have hStepGt : or3MinEvalSeen < (satIncU64 st.fifo.stepIdx).toNat := by
    rw [hG.stepIdx]
    have hInc : (satIncU64 gs.stepIdx).toNat = gs.stepIdx.toNat + 1 := by
      have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
      have hNe : (gs.stepIdx == or2U64Max) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq, hMax] at hStepN; omega
      unfold satIncU64
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
      omega
    rw [hInc, hStepN]; unfold or3MinEvalSeen minEvalSeen; omega
  have hPlSim := updatePlanner_sim na.nodes na.edges st.fifo gs0 curNode (or3WitnessRew n)
    hG0 (by rw [hGs0Base.1]; exact hPrevMatch.1) hCurNDom hCurLive0 hPrevLive0 hTransCases
    (by rw [hGs0Base.2.2.2.1]; exact hDetLt) hStepGt
  dsimp only at hPlSim
  generalize hPlEq : (updatePlannerCosted (Or3Config.forWire or3WitnessWire)
      na.nodes na.edges st.fifo curNode (or3WitnessRew n)).val = pl at hPlSim
  have hPreEq : or3WitnessPreAt st n =
      { state := { disc := upd.1, nodes := pl.nodes, edges := pl.edges, fifo := pl.fifo }
        qVals := (overlayPlanAndExpCosted (Or3Config.forWire or3WitnessWire)
          pl.nodes pl.edges pl.fifo.stepIdx curNode #[] #[Binary32.zero, Binary32.zero]).val
        planActive := true
        curNode := curNode } := by
    unfold or3WitnessPreAt or3PrePlanCosted latchOverflowDisc
    have hScalN : (or3WitnessCur (or3WitnessCurVal n)).curScal = #[] := rfl
    have hQMfN : or3WitnessQMf = #[Binary32.zero, Binary32.zero] := rfl
    rw [hToksN, hScalN, hQMfN]
    simp only [hDo, ↓reduceIte, or3Bind_val, CostedWith.ite_val]
    simp only [hPos, ↓reduceIte, hUpdEq, hHCF, Bool.false_eq_true, CostedWith.op_val, hNotEmp]
    rw [hZKey, hNaEq, hAlloc.1, hAlloc.2.evict0, hPlEq, hPlSim.1]
    simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  rw [hPreEq, graphPreStepSnap_cur, graphPreStepSnap_q, graphPreStepSnap_fst]
  change true = true ∧ curNode = curNode ∧
    (overlayPlanAndExpCosted (Or3Config.forWire or3WitnessWire)
      pl.nodes pl.edges pl.fifo.stepIdx curNode #[] #[Binary32.zero, Binary32.zero]).val =
      #[(snapOverlay (graphPreStepTail (graphPreStepMid gs0 curNode (or3WitnessRew n))
          gs0.prevNode gs0.prevActPlan.toNat) curNode).1,
        (snapOverlay (graphPreStepTail (graphPreStepMid gs0 curNode (or3WitnessRew n))
          gs0.prevNode gs0.prevActPlan.toNat) curNode).2] ∧
    MatchesOr3Graph pl.nodes pl.edges pl.fifo
      (graphPreStepTail (graphPreStepMid gs0 curNode (or3WitnessRew n))
        gs0.prevNode gs0.prevActPlan.toNat)
  generalize graphPreStepTail (graphPreStepMid gs0 curNode (or3WitnessRew n))
      gs0.prevNode gs0.prevActPlan.toNat = gs9 at hPlSim ⊢
  have hOv := overlayPlanAndExp_sim pl.nodes pl.edges pl.fifo gs9 hPlSim.2 curNode hCurNDom
  exact ⟨rfl, rfl, hOv, hPlSim.2⟩

private theorem matchesOr3Graph_postStep
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (fifo fifo' : Or3FifoAndPrev)
    (gs : Or3GraphSnap) (curNode : UInt16) (act : Nat)
    (hG : MatchesOr3Graph nodes edges fifo gs)
    (hNWf : Or3NodesWellFormed or3WitnessWire (satIncU64 fifo'.stepIdx) nodes)
    (hEWf : Or3EdgesWellFormed or3WitnessWire edges)
    (hFWf : Or3FifoWellFormed or3WitnessWire fifo')
    (hFifoEq : fifo' = { fifo with
      stepIdx := satIncU64 fifo.stepIdx
      hasPrevNode := true
      prevNode := curNode
      prevNodeGen := getU32 nodes.nodeGen curNode.toNat
      prevActPlan := act.toUInt32
      prevScalBuf := #[] })
    (hCurGen2 : getU32 nodes.nodeGen curNode.toNat = 2)
    (hCurDom : curNode = 1824 ∨ curNode = 208)
    (hActLt : act.toUInt32.toNat < 2) :
    MatchesOr3Graph nodes edges fifo'
      { gs with
        stepIdx := satIncU64 gs.stepIdx
        hasPrevNode := true
        prevNode := curNode
        prevActPlan := act.toUInt32 } := by
  subst hFifoEq
  exact
    { nWf := hNWf, eWf := hEWf, fWf := hFWf
      stepIdx := congrArg satIncU64 hG.stepIdx
      graphGen := hG.graphGen, confirmed := hG.confirmed, comp := hG.comp
      detHit := hG.detHit, detSeen := hG.detSeen, evict0 := hG.evict0, backups := hG.backups
      nodeA := hG.nodeA, nodeB := hG.nodeB, inADom := hG.inADom, inBDom := hG.inBDom
      eA0 := hG.eA0, eA1 := hG.eA1, eB0 := hG.eB0, eB1 := hG.eB1, eNextDom := hG.eNextDom
      fifo := ⟨hG.fifo.head, hG.fifo.tail, hG.fifo.count, hG.fifo.headLt,
        hG.fifo.tailEq, hG.fifo.countEq, hG.fifo.q0, hG.fifo.q1,
        hG.fifo.q0Dom, hG.fifo.q1Dom, hG.fifo.q0InQ, hG.fifo.q1InQ⟩
      hasPrev := rfl, prevNode := rfl, prevNodeGen := fun _ => hCurGen2
      prevNodeDom := fun _ => hCurDom, prevAct := rfl, prevActLt := hActLt }

private theorem witness_graph_step_sim (st : Or3State) (gs : Or3GraphSnap) (n : Nat)
    (hnLo : 20 ≤ n) (hnHi : n ≤ 33)
    (hDisc : MatchesOr3Disc st (discSnapRun n))
    (hG : MatchesOr3Graph st.nodes st.edges st.fifo gs)
    (hDetLt : gs.graphDetSeen.toNat < tStale - 1)
    (hStepN : gs.stepIdx.toNat = n)
    (hPrevMatch : gs.hasPrevNode = true ∧
      gs.prevNode = (if or3WitnessCurVal (n - 1) == 100 then 1824 else 208) ∧
      gs.prevActPlan = (or3WitnessAct (n - 1)).toUInt32 ∧
      (getNodeSnap gs gs.prevNode).live = true ∧
      (gs.nodeA.live = false → gs.nodeA.inQ = 0) ∧
      (gs.nodeB.live = false → gs.nodeB.inQ = 0) ∧
      (getNodeSnap (graphPreStepSnap gs n).1 (graphPreStepSnap gs n).2.2).live = true) :
    MatchesOr3Graph (or3WitnessStepAt st n).nodes (or3WitnessStepAt st n).edges
      (or3WitnessStepAt st n).fifo (graphStepSnap gs n) := by
  have hPre := witness_graph_preStep_sim st gs n hnLo hnHi hDisc hG hDetLt hStepN hPrevMatch
  dsimp only at hPre
  have hDiscNext := witness_disc_step_sim st (discSnapRun n) n hDisc
    (witness_disc_facts.1 (n + 1) (by omega))
  let pre := or3WitnessPreAt st n
  let gsPre := (graphPreStepSnap gs n).1
  let curNode := (graphPreStepSnap gs n).2.2
  have hCurDom : curNode = 1824 ∨ curNode = 208 := by
    dsimp only [curNode, graphPreStepSnap]
    unfold or3WitnessCurVal
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hCan : (pre.planActive && decide (pre.curNode.toNat < (Or3Config.forWire or3WitnessWire).nStates) &&
      decide (or3WitnessAct n < (Or3Config.forWire or3WitnessWire).actCount)) = true := by
    rw [hPre.1, hPre.2.1]
    have hNLt : decide (curNode.toNat < (Or3Config.forWire or3WitnessWire).nStates) = true := by
      rcases hCurDom with h | h <;> rw [h] <;> decide
    have hALt : decide (or3WitnessAct n < (Or3Config.forWire or3WitnessWire).actCount) = true := by
      unfold or3WitnessAct; split <;> decide
    rw [hNLt, hALt]; rfl
  have hPostEq :
      (or3WitnessStepAt st n).nodes = pre.state.nodes ∧
      (or3WitnessStepAt st n).edges = pre.state.edges ∧
      (or3WitnessStepAt st n).fifo =
        { pre.state.fifo with
          stepIdx := satIncU64 pre.state.fifo.stepIdx
          hasPrevNode := true
          prevNode := curNode
          prevNodeGen := getU32 pre.state.nodes.nodeGen curNode.toNat
          prevActPlan := (or3WitnessAct n).toUInt32
          prevScalBuf := #[] } := by
    unfold or3WitnessStepAt or3PostStepCosted
    rw [or3Bind_val, CostedWith.op_val]
    change _ ∧ _ ∧ (if (pre.planActive && _ && _) = true then _ else _) = _
    rw [hCan]
    simp only [↓reduceIte, hPre.2.1]
    exact ⟨rfl, rfl, rfl⟩
  have hCurLive : (getNodeSnap gsPre curNode).live = true := hPrevMatch.2.2.2.2.2.2
  have hCurGen2 : getU32 pre.state.nodes.nodeGen curNode.toNat = 2 := by
    have hN := matchesNode_get pre.state.nodes pre.state.edges pre.state.fifo gsPre hPre.2.2.2
      curNode hCurDom
    rw [hN.gen, hCurLive]; rfl
  rw [hPostEq.1, hPostEq.2.1, graphStepSnap_eq]
  exact matchesOr3Graph_postStep pre.state.nodes pre.state.edges pre.state.fifo
    (or3WitnessStepAt st n).fifo gsPre curNode (or3WitnessAct n) hPre.2.2.2
    (nodes_wf_mono (satIncU64_le _) (by rw [← hPostEq.1]; exact hDiscNext.wf.nodesWf))
    (by rw [← hPostEq.2.1]; exact hDiscNext.wf.edgesWf)
    hDiscNext.wf.fifoWf hPostEq.2.2 hCurGen2 hCurDom
    (by change (or3WitnessAct n).toUInt32.toNat < 2; unfold or3WitnessAct; split <;> decide)

private theorem witness_graph_run_matches :
    ∀ k ≤ 13,
      MatchesOr3Graph (or3WitnessRun (20 + k)).nodes (or3WitnessRun (20 + k)).edges
        (or3WitnessRun (20 + k)).fifo (graphSnapRun k)
  | 0, _ => witness_step19_graph
  | k + 1, hk =>
    witness_graph_step_sim (or3WitnessRun (20 + k)) (graphSnapRun k) (20 + k)
      (by omega) (by omega)
      (witness_disc_run_matches (20 + k) (by omega))
      (witness_graph_run_matches k (by omega))
      (witness_graph_facts.1 k (by omega))
      (witness_graph_facts.2.1 k (by omega))
      (witness_graph_facts.2.2.1 k (by omega))

private theorem getB32_pair_one (a b : Binary32) : getB32 #[a, b] 1 = b := rfl

private theorem or3WitnessPreAt_pos (st : Or3State) (n : Nat) (hn : 0 < n) :
    or3WitnessPreAt st n =
      (or3PrePlanCosted (Or3Config.forWire or3WitnessWire) st or3WitnessChan
        #[Or2PrevTok.mk 0 (or3WitnessCurVal (n - 1))] (or3WitnessCur (or3WitnessCurVal n))
        true (or3WitnessAct (n - 1)) (or3WitnessRew n) or3WitnessQMf).val := by
  unfold or3WitnessPreAt
  have hT : decide (0 < n) = true := decide_eq_true hn
  simp only [hT, ↓reduceIte]

theorem or3_positive_ctrl_backup_overlay_witness :
    let cfg := Or3Config.forWire or3WitnessWire
    let s32 := or3WitnessRun 32
    let pre32 := (or3PrePlanCosted cfg s32 or3WitnessChan
      #[Or2PrevTok.mk 0 (or3WitnessCurVal 31)] (or3WitnessCur (or3WitnessCurVal 32))
      true (or3WitnessAct 31) (or3WitnessRew 32) or3WitnessQMf).val
    let s33 := or3WitnessRun 33
    let pre33 := (or3PrePlanCosted cfg s33 or3WitnessChan
      #[Or2PrevTok.mk 0 (or3WitnessCurVal 32)] (or3WitnessCur (or3WitnessCurVal 33))
      true (or3WitnessAct 32) (or3WitnessRew 33) or3WitnessQMf).val
    let s34 := or3WitnessRun 34
    Or3WellFormed or3WitnessWire s32 ∧
    Or3WellFormed or3WitnessWire s33 ∧
    Or3WellFormed or3WitnessWire s34 ∧
    or3MinEvalSeen ≤ s32.fifo.stepIdx.toNat ∧
    s32.disc.ctrlChans = #[0] ∧
    getU8 pre32.state.edges.edgeHasNext 3649 = 2 ∧
    pre32.state.nodes.compositeControllable = true ∧
    pre32.planActive = true ∧
    getB32 pre32.qVals 1 = Binary32.one ∧
    pre32.qVals ≠ or3WitnessQMf ∧
    getU8 pre33.state.edges.edgeHasNext 3649 = 2 ∧
    0 < pre33.state.nodes.diagPlanBackups.toNat ∧
    or3EvtEps.less (getB32 pre33.state.edges.edgeQ0 3649) = true ∧
    getB32 pre33.state.nodes.nodeRVar 1824 = Binary32.zero ∧
    pre33.planActive = true ∧
    getB32 pre33.qVals 1 = getB32 pre33.state.edges.edgeQ0 3649 ∧
    getB32 pre33.qVals 1 ≠ Binary32.zero ∧
    pre33.qVals ≠ or3WitnessQMf := by
  dsimp only
  rw [← or3WitnessPreAt_pos (or3WitnessRun 32) 32 (by decide),
    ← or3WitnessPreAt_pos (or3WitnessRun 33) 33 (by decide)]
  have hD32 := witness_disc_run_matches 32 (by omega)
  have hD33 := witness_disc_run_matches 33 (by omega)
  have hD34 := witness_disc_run_matches 34 (by omega)
  have hG12 := witness_graph_run_matches 12 (by omega)
  have hG13 := witness_graph_run_matches 13 (by omega)
  have hPre32 := witness_graph_preStep_sim (or3WitnessRun 32) (graphSnapRun 12) 32
    (by omega) (by omega) hD32 hG12
    (witness_graph_facts.1 12 (by omega)) (witness_graph_facts.2.1 12 (by omega))
    (witness_graph_facts.2.2.1 12 (by omega))
  have hPre33 := witness_graph_preStep_sim (or3WitnessRun 33) (graphSnapRun 13) 33
    (by omega) (by omega) hD33 hG13
    (witness_graph_facts.1 13 (by omega)) (witness_graph_facts.2.1 13 (by omega))
    (witness_graph_facts.2.2.1 13 (by omega))
  have hF := witness_graph_facts.2.2.2
  have hQ32Val : getB32 (or3WitnessPreAt (or3WitnessRun 32) 32).qVals 1 = Binary32.one := by
    rw [hPre32.2.2.1, getB32_pair_one]; exact hF.2.2.2.2.2.1
  have hQ33Val : getB32 (or3WitnessPreAt (or3WitnessRun 33) 33).qVals 1 =
      (graphPreStepSnap (graphSnapRun 13) 33).2.1.2 := by
    rw [hPre33.2.2.1, getB32_pair_one]
  refine ⟨hD32.wf, hD33.wf, hD34.wf, ?_, ?_, ?_, ?_, hPre32.1, hQ32Val, ?_, ?_, ?_, ?_, ?_,
    hPre33.1, ?_, ?_, ?_⟩
  · rw [hG12.stepIdx, witness_graph_facts.2.1 12 (by omega)]; unfold or3MinEvalSeen minEvalSeen; omega
  · rw [hD32.ctrlChans, (witness_disc_facts.2.2.2.2.2.2 32 (by omega) (by omega)).1]; rfl
  · exact hPre32.2.2.2.eA1.hasNext.trans hF.2.2.2.1
  · exact hPre32.2.2.2.comp.trans hF.2.2.2.2.1
  · intro heq
    have h1 := congrArg (fun arr => getB32 arr 1) heq
    rw [hQ32Val] at h1
    exact absurd h1 (by unfold or3WitnessQMf; decide)
  · exact hPre33.2.2.2.eA1.hasNext.trans hF.2.2.2.2.2.2.1
  · rw [hPre33.2.2.2.backups]; exact hF.2.2.2.2.2.2.2.1
  · rw [hPre33.2.2.2.eA1.q0]; exact hF.2.2.2.2.2.2.2.2.1
  · exact hPre33.2.2.2.nodeA.rVar.trans hF.2.2.2.2.2.2.2.2.2.1
  · rw [hQ33Val, hPre33.2.2.2.eA1.q0]; exact hF.2.2.2.2.2.2.2.2.2.2.2
  · rw [hQ33Val]; exact hF.2.2.2.2.2.2.2.2.2.2.1
  · intro heq
    have h1 := congrArg (fun arr => getB32 arr 1) heq
    rw [hQ33Val] at h1
    exact hF.2.2.2.2.2.2.2.2.2.2.1 h1

end Acorn.Or3
