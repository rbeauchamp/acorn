module

public import AcornVerif.CsluPolyWork

@[expose] public section

namespace AcornVerif.CsluOr2Or3PolyWork

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Features Acorn.Poly Acorn.Wire Acorn.Cslu
open Acorn.Or2 Acorn.Or3
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.PolyWork
open AcornVerif.Targets.TrackBRung
open AcornVerif.R2A2CapPolyWork
open AcornVerif.CsluPolyWork
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Or3Equiv

theorem csluOr2Or3Kernel_factory_legal (w : WireInterface) :
    ∀ (state : CsluOr2Or3State w) (percept : PolyPercept w.iface),
      PolyAction.Legal percept.available (csluOr2Or3Kernel.factory.step w state percept).1 := by
  rw [csluOr2Or3Kernel_factory_eq]
  exact csluOr2Or3WireFactory_legal w

private theorem csluOr2Or3Kernel_factory_step_eq (w : WireInterface) (state : CsluOr2Or3State w)
    (percept : PolyPercept w.iface) :
    csluOr2Or3Kernel.factory.step w state percept = csluOr2Or3Step w state percept := by
  rw [csluOr2Or3Kernel_factory_eq, csluOr2Or3WireFactory_step_eq]

private theorem csluOr2Or3Kernel_factory_step_eq_wire (w : WireInterface)
    (state : CsluOr2Or3State w) (percept : PolyPercept w.iface) :
    csluOr2Or3Kernel.factory.step w state percept = csluOr2Or3WireFactory.step w state percept := by
  rw [csluOr2Or3Kernel_factory_eq]

def csluOr2Or3BoundsOf {α : Type} {fmt : Checkpoint.Format α} (be : fmt.BoundedExact) :
    CodecResourceBounds :=
  be.bounds

private theorem csluOr2Or3BoundsOf_eq {α : Type} {fmt : Checkpoint.Format α}
    (be : fmt.BoundedExact) :
    csluOr2Or3BoundsOf be = be.bounds :=
  rfl

def csluOr2Or3StateBounds (w : WireInterface) : CodecResourceBounds :=
  csluOr2Or3BoundsOf (csluOr2Or3StateFormat_boundedExact w)

private theorem csluOr2Or3StateBounds_eq (w : WireInterface) :
    csluOr2Or3StateBounds w = (csluOr2Or3StateFormat_boundedExact w).bounds :=
  csluOr2Or3BoundsOf_eq (csluOr2Or3StateFormat_boundedExact w)

def csluOr2Or3ExactCodecOf {α σ : Type} (site : σ) (fmt : Checkpoint.Format α)
    (be : fmt.BoundedExact) : ExactCodec α σ where
  format := fmt
  exact := be.exact
  budget :=
    { maxBytes := be.bounds.maxBytes
      encodeWorkBound := be.bounds.maxEncodeSteps
      decodeWorkBound := be.bounds.maxDecodeSteps
      memoryBoundBytes := be.bounds.maxHeapBytes }
  encodedBounded := be.encodedBounded
  encodeCosted v :=
    repeatCharge be.bounds.maxEncodeSteps site (CostedWith.pure (fmt.encode v))
  decodeCosted bytes :=
    repeatCharge be.bounds.maxDecodeSteps site (CostedWith.pure (fmt.decode bytes))
  encodeMatches _ :=
    (repeatCharge_val _ site _).trans (CostedWith.pure_val _)
  decodeMatches _ :=
    (repeatCharge_val _ site _).trans (CostedWith.pure_val _)
  encodeWork κ := be.bounds.maxEncodeSteps * κ site
  decodeWork κ := be.bounds.maxDecodeSteps * κ site
  encodeWithin κ _ :=
    (repeatCharge_within be.bounds.maxEncodeSteps site
      (CostedWith.pure_within _ κ)).mono (Nat.le_of_eq (Nat.add_zero _))
  decodeWithin κ _ :=
    (repeatCharge_within be.bounds.maxDecodeSteps site
      (CostedWith.pure_within _ κ)).mono (Nat.le_of_eq (Nat.add_zero _))
  encodeUnitBound := Nat.le_of_eq (Nat.mul_one _)
  decodeUnitBound := Nat.le_of_eq (Nat.mul_one _)

def csluOr2Or3ExactCodec (w : WireInterface) :
    ExactCodec (CsluOr2Or3Snapshot w) CsluOr2Or3Site :=
  csluOr2Or3ExactCodecOf CsluOr2Or3Site.visit (csluOr2Or3StateFormat w)
    (csluOr2Or3StateFormat_boundedExact w)

def csluOr2Or3PolyBudgetOf (b : CodecResourceBounds) (maxWork : Nat) :
    PolyResourceBudget where
  maxBytes := b.maxBytes
  maxEncodeWork := b.maxEncodeSteps
  maxDecodeWork := b.maxDecodeSteps
  maxMemoryBytes := b.maxHeapBytes
  maxWorkPerStep := maxWork

def csluOr2Or3PolyResourceBudget (w : WireInterface) : PolyResourceBudget :=
  csluOr2Or3PolyBudgetOf (csluOr2Or3StateBounds w)
    (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat

def csluOr2Or3TightBitsOf (b : CodecResourceBounds) : Nat :=
  8 * b.maxBytes

private theorem csluOr2Or3TightBitsOf_eq (b : CodecResourceBounds) :
    csluOr2Or3TightBitsOf b = 8 * b.maxBytes :=
  rfl

def csluOr2Or3StateBitsTight (w : WireInterface) : Nat :=
  csluOr2Or3TightBitsOf (csluOr2Or3StateBounds w)

theorem csluOr2Or3StateBounds_maxBytes_eq (w : WireInterface) :
    (csluOr2Or3StateBounds w).maxBytes = csluOr2Or3MaxPayloadBytes w := by
  rw [csluOr2Or3StateBounds_eq w]
  exact csluOr2Or3StateFormat_maxBytes_eq w

theorem csluOr2Or3StateBitsTight_eq (w : WireInterface) :
    csluOr2Or3StateBitsTight w = 8 * csluOr2Or3MaxPayloadBytes w := by
  change csluOr2Or3TightBitsOf (csluOr2Or3StateBounds w) = 8 * csluOr2Or3MaxPayloadBytes w
  rw [csluOr2Or3TightBitsOf_eq, csluOr2Or3StateBounds_maxBytes_eq w]

theorem csluOr2Or3WireFactory_envelope_stepWork_sound (w : WireInterface)
    (state : CsluOr2Or3State w) (percept : PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state) :
    (csluOr2Or3StepCosted w state percept).Within (fun _ => 1)
      (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat := by
  rw [← (csluOr2Or3WireStepUnitWorkBound_eq_wireEnvelope w).2]
  exact csluOr2Or3StepCosted_wire_linear w state percept hWf

def csluOr2Or3WfStepCosted (w : WireInterface)
    (s : { st : CsluOr2Or3State w // CsluOr2Or3WellFormed w st }) (p : PolyPercept w.iface) :
    CostedWith CsluOr2Or3Site
      (PolyAction w.iface × { st : CsluOr2Or3State w // CsluOr2Or3WellFormed w st }) :=
  CostedWith.bind (csluOr2Or3StepCosted w s.val p) fun _ =>
    let out := csluOr2Or3Step w s.val p
    CostedWith.pure (out.1, ⟨out.2, (csluOr2Or3Step_preserves_wf w s.val p s.property).1⟩)

theorem csluOr2Or3WfStepCosted_work_iff (w : WireInterface)
    (s : { st : CsluOr2Or3State w // CsluOr2Or3WellFormed w st }) (p : PolyPercept w.iface)
    (κ : CostsOf CsluOr2Or3Site) (n : Nat) :
    (csluOr2Or3WfStepCosted w s p).work κ n ↔ (csluOr2Or3StepCosted w s.val p).work κ n := by
  unfold csluOr2Or3WfStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hZ : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    subst hZ
    simpa only [Nat.add_zero] using hHere
  · intro hWork
    exact ⟨n, 0, hWork, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

theorem csluOr2Or3WfStepCosted_val_eq_stepCosted (w : WireInterface)
    (s : { st : CsluOr2Or3State w // CsluOr2Or3WellFormed w st }) (p : PolyPercept w.iface) :
    (csluOr2Or3WfStepCosted w s p).val.1 = (csluOr2Or3StepCosted w s.val p).val.1 ∧
    (csluOr2Or3WfStepCosted w s p).val.2.val = (csluOr2Or3StepCosted w s.val p).val.2 := by
  unfold csluOr2Or3WfStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val, csluOr2Or3StepCosted_val]
  exact ⟨rfl, rfl⟩

def csluOr2Or3WfPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface where
  Memory := { st : CsluOr2Or3State w // CsluOr2Or3WellFormed w st }
  initial :=
    ⟨csluOr2Or3WireFactory.init w seed,
      (csluOr2Or3WireFactory_init_eq w seed).symm ▸ csluOr2Or3Init_wellFormed w seed⟩
  act s p :=
    let out := csluOr2Or3Step w s.val p
    (out.1, ⟨out.2, (csluOr2Or3Step_preserves_wf w s.val p s.property).1⟩)
  legal s p := csluOr2Or3Step_legal w s.val p

def csluOr2Or3WfCostedPolyAgent (w : WireInterface) (seed : UInt64) :
    CostedPolyAgent w.iface where
  agent := csluOr2Or3WfPolyAgent w seed
  costSite := CsluOr2Or3Site
  stepCosted := csluOr2Or3WfStepCosted w
  stepMatches s p := by
    unfold csluOr2Or3WfStepCosted csluOr2Or3WfPolyAgent
    dsimp only
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val]

theorem csluOr2Or3WfCostedPolyAgent_loop_eq (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (csluOr2Or3WfCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
            (csluOr2Or3Kernel_factory_legal w)) start t).1 ∧
      (PolyKernel.loop world (csluOr2Or3WfCostedPolyAgent w seed).agent start t).2.val =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
            (csluOr2Or3Kernel_factory_legal w)) start t).2
  | 0 => by
    change start = start ∧
      csluOr2Or3WireFactory.init w seed = csluOr2Or3Kernel.factory.init w seed
    rw [csluOr2Or3Kernel_factory_eq]
    exact ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hW, hM⟩ := csluOr2Or3WfCostedPolyAgent_loop_eq w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lWf : world.State × { st : CsluOr2Or3State w // CsluOr2Or3WellFormed w st } :=
      PolyKernel.loop world (csluOr2Or3WfCostedPolyAgent w seed).agent start t
    let lRaw : world.State × CsluOr2Or3State w :=
      PolyKernel.loop world
        (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
          (csluOr2Or3Kernel_factory_legal w)) start t
    change (world.step lWf.1 (csluOr2Or3Step w lWf.2.val (world.percept lWf.1)).1 =
      world.step lRaw.1 (csluOr2Or3Kernel.factory.step w lRaw.2 (world.percept lRaw.1)).1) ∧
      (csluOr2Or3Step w lWf.2.val (world.percept lWf.1)).2 =
        (csluOr2Or3Kernel.factory.step w lRaw.2 (world.percept lRaw.1)).2
    have hW' : lWf.1 = lRaw.1 := hW
    have hM' : lWf.2.val = lRaw.2 := hM
    rw [csluOr2Or3Kernel_factory_step_eq, hW', hM']
    exact ⟨rfl, rfl⟩

theorem csluOr2Or3WfCostedPolyAgent_parametricWorkWithin (w : WireInterface) (seed : UInt64) :
    ParametricWorkWithin (csluOr2Or3WfCostedPolyAgent w seed)
      (fun κ => csluOr2Or3StepWork κ w) := by
  intro κ s p n hWork
  have hRaw := (csluOr2Or3WfStepCosted_work_iff w s p κ n).mp hWork
  exact CsluOr2Or3_polyWork w s.val p s.property κ n hRaw

theorem csluOr2Or3WfCostedPolyAgent_workWithin_envelope (w : WireInterface) (seed : UInt64) :
    WorkWithin (csluOr2Or3WfCostedPolyAgent w seed)
      (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat := by
  intro s p n hWork
  have hRaw := (csluOr2Or3WfStepCosted_work_iff w s p (fun _ => 1) n).mp hWork
  exact csluOr2Or3WireFactory_envelope_stepWork_sound w s.val p s.property n hRaw

def CsluOr2Or3StateEquiv (w : WireInterface) (s1 s2 : CsluOr2Or3State w) : Prop :=
  CsluStateEquiv w s1.cslu s2.cslu ∧ s1.or2 = s2.or2 ∧ s1.or3 = s2.or3

theorem csluOr2Or3SnapshotToState_wellFormed (w : WireInterface) (snap : CsluOr2Or3Snapshot w) :
    CsluOr2Or3WellFormed w (csluOr2Or3SnapshotToState w snap) :=
  ⟨snap.1.toState_wellFormed w, snap.2.1.property, snap.2.2.property⟩

def csluOr2Or3SnapshotInit (w : WireInterface) (seed : UInt64) : CsluOr2Or3Snapshot w :=
  (csluSnapshotInit w seed,
    (⟨or2Init w seed, or2Init_wellFormed w seed⟩,
     ⟨or3Init w, or3Init_wellFormed w⟩))

def csluOr2Or3SnapshotStep (w : WireInterface) (snap : CsluOr2Or3Snapshot w)
    (p : PolyPercept w.iface) : PolyAction w.iface × CsluOr2Or3Snapshot w :=
  let st := csluOr2Or3SnapshotToState w snap
  let res := csluOr2Or3Step w st p
  let hWf := (csluOr2Or3Step_preserves_wf w st p
    (csluOr2Or3SnapshotToState_wellFormed w snap)).1
  (res.1,
    (CsluSnapshot.ofWellFormed w res.2.cslu hWf.csluWf,
      (⟨res.2.or2, hWf.or2Wf⟩, ⟨res.2.or3, hWf.or3Wf⟩)))

theorem csluOr2Or3SnapshotInit_equiv (w : WireInterface) (seed : UInt64) :
    CsluOr2Or3StateEquiv w
      (csluOr2Or3SnapshotToState w (csluOr2Or3SnapshotInit w seed))
      (csluOr2Or3WireFactory.init w seed) := by
  have hInit := v2WireInit_csluOr2Or3_equiv w seed
  rw [v2Init_cslu_eq_snapshotInit w seed, v2Init_or2_eq w seed, v2Init_or3_eq w seed] at hInit
  exact hInit

theorem csluOr2Or3SnapshotStep_legal (w : WireInterface) (snap : CsluOr2Or3Snapshot w)
    (p : PolyPercept w.iface) :
    PolyAction.Legal p.available (csluOr2Or3SnapshotStep w snap p).1 :=
  csluOr2Or3Step_legal w (csluOr2Or3SnapshotToState w snap) p

theorem csluOr2Or3SnapshotStep_equiv (w : WireInterface) (snap : CsluOr2Or3Snapshot w)
    (s : CsluOr2Or3State w) (p : PolyPercept w.iface)
    (hEq : CsluOr2Or3StateEquiv w (csluOr2Or3SnapshotToState w snap) s) :
    (csluOr2Or3SnapshotStep w snap p).1 = (csluOr2Or3WireFactory.step w s p).1 ∧
    CsluOr2Or3StateEquiv w
      (csluOr2Or3SnapshotToState w (csluOr2Or3SnapshotStep w snap p).2)
      (csluOr2Or3WireFactory.step w s p).2 := by
  rw [csluOr2Or3WireFactory_step_eq]
  let st := csluOr2Or3SnapshotToState w snap
  have hSim := csluOr2Or3Step_respects_stateEquiv w st s p hEq.1 hEq.2.1 hEq.2.2
  have hWf := (csluOr2Or3Step_preserves_wf w st p
    (csluOr2Or3SnapshotToState_wellFormed w snap)).1
  have hSnapEq := CsluSnapshot.toState_ofWellFormed_equiv w
    (csluOr2Or3Step w st p).2.cslu hWf.csluWf
  exact ⟨hSim.1, hSnapEq.trans hSim.2.1, hSim.2.2.1, hSim.2.2.2⟩

def csluOr2Or3SnapshotStepCosted (w : WireInterface) (snap : CsluOr2Or3Snapshot w)
    (p : PolyPercept w.iface) :
    CostedWith CsluOr2Or3Site (PolyAction w.iface × CsluOr2Or3Snapshot w) :=
  CostedWith.bind (csluOr2Or3StepCosted w (csluOr2Or3SnapshotToState w snap) p) fun _ =>
    CostedWith.pure (csluOr2Or3SnapshotStep w snap p)

theorem csluOr2Or3SnapshotStepCosted_work_iff (w : WireInterface) (snap : CsluOr2Or3Snapshot w)
    (p : PolyPercept w.iface) (κ : CostsOf CsluOr2Or3Site) (n : Nat) :
    (csluOr2Or3SnapshotStepCosted w snap p).work κ n ↔
      (csluOr2Or3StepCosted w (csluOr2Or3SnapshotToState w snap) p).work κ n := by
  unfold csluOr2Or3SnapshotStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hZ : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    subst hZ
    simpa only [Nat.add_zero] using hHere
  · intro hWork
    exact ⟨n, 0, hWork, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

def csluOr2Or3SnapshotPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface where
  Memory := CsluOr2Or3Snapshot w
  initial := csluOr2Or3SnapshotInit w seed
  act := csluOr2Or3SnapshotStep w
  legal := csluOr2Or3SnapshotStep_legal w

def csluOr2Or3SnapshotCostedPolyAgent (w : WireInterface) (seed : UInt64) :
    CostedPolyAgent w.iface where
  agent := csluOr2Or3SnapshotPolyAgent w seed
  costSite := CsluOr2Or3Site
  stepCosted := csluOr2Or3SnapshotStepCosted w
  stepMatches snap p := by
    unfold csluOr2Or3SnapshotStepCosted csluOr2Or3SnapshotPolyAgent
    dsimp only
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val]

theorem csluOr2Or3SnapshotCostedPolyAgent_loop_bisim (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
            (csluOr2Or3Kernel_factory_legal w)) start t).1 ∧
      CsluOr2Or3StateEquiv w
        (csluOr2Or3SnapshotToState w
          (PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t).2)
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
            (csluOr2Or3Kernel_factory_legal w)) start t).2
  | 0 => by
    change start = start ∧
      CsluOr2Or3StateEquiv w
        (csluOr2Or3SnapshotToState w (csluOr2Or3SnapshotInit w seed))
        (csluOr2Or3Kernel.factory.init w seed)
    rw [csluOr2Or3Kernel_factory_eq]
    exact ⟨rfl, csluOr2Or3SnapshotInit_equiv w seed⟩
  | t + 1 => by
    obtain ⟨hW, hEq⟩ := csluOr2Or3SnapshotCostedPolyAgent_loop_bisim w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lSnap : world.State × CsluOr2Or3Snapshot w :=
      PolyKernel.loop world (csluOr2Or3SnapshotPolyAgent w seed) start t
    let lRaw : world.State × CsluOr2Or3State w := PolyKernel.loop world
      (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
        (csluOr2Or3Kernel_factory_legal w)) start t
    change (world.step lSnap.1 (csluOr2Or3SnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
      world.step lRaw.1 (csluOr2Or3Kernel.factory.step w lRaw.2 (world.percept lRaw.1)).1) ∧
      CsluOr2Or3StateEquiv w
        (csluOr2Or3SnapshotToState w
          (csluOr2Or3SnapshotStep w lSnap.2 (world.percept lSnap.1)).2)
        (csluOr2Or3Kernel.factory.step w lRaw.2 (world.percept lRaw.1)).2
    have hW' : lSnap.1 = lRaw.1 := hW
    have hEq' : CsluOr2Or3StateEquiv w (csluOr2Or3SnapshotToState w lSnap.2) lRaw.2 := hEq
    rw [csluOr2Or3Kernel_factory_step_eq_wire, hW']
    have hStep := csluOr2Or3SnapshotStep_equiv w lSnap.2 lRaw.2 (world.percept lRaw.1) hEq'
    exact ⟨congrArg (world.step lRaw.1) hStep.1, hStep.2⟩

theorem csluOr2Or3SnapshotCostedPolyAgent_loop_eq (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) (t : Nat) :
    (PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t).1 =
      (PolyKernel.loop world
        (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
          (csluOr2Or3Kernel_factory_legal w)) start t).1 ∧
    PolyKernel.actionAt world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t =
      PolyKernel.actionAt world
        (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
          (csluOr2Or3Kernel_factory_legal w)) start t := by
  obtain ⟨hW, hEq⟩ := csluOr2Or3SnapshotCostedPolyAgent_loop_bisim w seed world start t
  refine ⟨hW, ?_⟩
  let lSnap : world.State × CsluOr2Or3Snapshot w :=
    PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t
  let lRaw : world.State × CsluOr2Or3State w :=
    PolyKernel.loop world
      (wireFactoryToPolyAgent csluOr2Or3Kernel.factory w seed
        (csluOr2Or3Kernel_factory_legal w)) start t
  have hW' : lSnap.1 = lRaw.1 := hW
  have hEq' : CsluOr2Or3StateEquiv w (csluOr2Or3SnapshotToState w lSnap.2) lRaw.2 := hEq
  change (csluOr2Or3SnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
    (csluOr2Or3Kernel.factory.step w lRaw.2 (world.percept lRaw.1)).1
  rw [hW', csluOr2Or3Kernel_factory_step_eq_wire]
  exact (csluOr2Or3SnapshotStep_equiv w lSnap.2 lRaw.2 (world.percept lRaw.1) hEq').1

theorem csluOr2Or3SnapshotCostedPolyAgent_parametricWorkWithin (w : WireInterface)
    (seed : UInt64) :
    ParametricWorkWithin (csluOr2Or3SnapshotCostedPolyAgent w seed)
      (fun κ => csluOr2Or3StepWork κ w) := by
  intro κ snap p n hWork
  have hRaw := (csluOr2Or3SnapshotStepCosted_work_iff w snap p κ n).mp hWork
  exact CsluOr2Or3_polyWork w (csluOr2Or3SnapshotToState w snap) p
    (csluOr2Or3SnapshotToState_wellFormed w snap) κ n hRaw

theorem csluOr2Or3SnapshotCostedPolyAgent_workWithin_envelope (w : WireInterface)
    (seed : UInt64) :
    WorkWithin (csluOr2Or3SnapshotCostedPolyAgent w seed)
      (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat := by
  intro snap p n hWork
  have hRaw := (csluOr2Or3SnapshotStepCosted_work_iff w snap p (fun _ => 1) n).mp hWork
  exact csluOr2Or3WireFactory_envelope_stepWork_sound w
    (csluOr2Or3SnapshotToState w snap) p (csluOr2Or3SnapshotToState_wellFormed w snap) n hRaw

def csluOr2Or3SnapshotPolyWorkAgent (w : WireInterface) (seed : UInt64) :
    PolyWorkAgent w.iface where
  toCostedPolyAgent := csluOr2Or3SnapshotCostedPolyAgent w seed
  maxWorkPerStep := (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat
  workWithin := csluOr2Or3SnapshotCostedPolyAgent_workWithin_envelope w seed

private theorem polyCodecWithin_of_boundedExact {iface : PolyInterface}
    {agent : PolyAgent iface} {σ : Type} (site : σ)
    (fmt : Checkpoint.Format agent.Memory) (be : fmt.BoundedExact) :
    PolyCodecWithin agent be.bounds.maxBytes be.bounds.maxEncodeSteps
      be.bounds.maxDecodeSteps be.bounds.maxHeapBytes :=
  ⟨σ, csluOr2Or3ExactCodecOf site fmt be, le_rfl, le_rfl, le_rfl, le_rfl,
    be.bounds.bytesLeHeap⟩

theorem csluOr2Or3SnapshotCostedPolyAgent_codecWithin (w : WireInterface) (seed : UInt64) :
    PolyCodecWithin (csluOr2Or3SnapshotCostedPolyAgent w seed).agent
      (csluOr2Or3StateBounds w).maxBytes (csluOr2Or3StateBounds w).maxEncodeSteps
      (csluOr2Or3StateBounds w).maxDecodeSteps (csluOr2Or3StateBounds w).maxHeapBytes := by
  rw [csluOr2Or3StateBounds_eq w]
  exact polyCodecWithin_of_boundedExact
    (agent := (csluOr2Or3SnapshotCostedPolyAgent w seed).agent)
    CsluOr2Or3Site.visit (csluOr2Or3StateFormat w)
    (csluOr2Or3StateFormat_boundedExact w)

private theorem resourceBounded_of_bounds {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {b : CodecResourceBounds} {maxWork : Nat}
    (hCodec : PolyCodecWithin costed.agent b.maxBytes b.maxEncodeSteps
      b.maxDecodeSteps b.maxHeapBytes)
    (hWork : WorkWithin costed maxWork) :
    ResourceBoundedPolyAgent costed (csluOr2Or3PolyBudgetOf b maxWork) :=
  ⟨hCodec, hWork⟩

theorem csluOr2Or3SnapshotCostedPolyAgent_resourceBounded (w : WireInterface) (seed : UInt64) :
    ResourceBoundedPolyAgent (csluOr2Or3SnapshotCostedPolyAgent w seed)
      (csluOr2Or3PolyResourceBudget w) :=
  resourceBounded_of_bounds
    (csluOr2Or3SnapshotCostedPolyAgent_codecWithin w seed)
    (csluOr2Or3SnapshotCostedPolyAgent_workWithin_envelope w seed)

private theorem memoryBitsWithin_tight_of_bounds {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {b : CodecResourceBounds} {maxWork : Nat}
    (hRes : ResourceBoundedPolyAgent costed (csluOr2Or3PolyBudgetOf b maxWork)) :
    MemoryBitsWithin costed.agent (csluOr2Or3TightBitsOf b) :=
  hRes.memoryBitsWithin_tight

theorem csluOr2Or3SnapshotCostedPolyAgent_memoryBitsWithin_tight (w : WireInterface)
    (seed : UInt64) :
    MemoryBitsWithin (csluOr2Or3SnapshotCostedPolyAgent w seed).agent
      (csluOr2Or3StateBitsTight w) :=
  memoryBitsWithin_tight_of_bounds (csluOr2Or3SnapshotCostedPolyAgent_resourceBounded w seed)

private theorem bind_work_ge_right {σ α β : Type} {a : CostedWith σ α}
    {b : α → CostedWith σ β}
    {κ : CostsOf σ} {lo n : Nat} (hWork : (CostedWith.bind a b).work κ n)
    (hLo : ∀ m, (b a.val).work κ m → lo ≤ m) : lo ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, _, hB, rfl⟩
  exact Nat.le_trans (hLo later hB) (Nat.le_add_left later here)

private theorem bind_work_ge_add {σ α β : Type} {a : CostedWith σ α}
    {b : α → CostedWith σ β}
    {κ : CostsOf σ} {lo1 lo2 n : Nat} (hWork : (CostedWith.bind a b).work κ n)
    (hLo1 : ∀ m, a.work κ m → lo1 ≤ m) (hLo2 : ∀ m, (b a.val).work κ m → lo2 ≤ m) :
    lo1 + lo2 ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, hA, hB, rfl⟩
  exact Nat.add_le_add (hLo1 here hA) (hLo2 later hB)

private theorem or3FoldNatRecCosted_unit_work_ge {α : Type} :
    ∀ (rem i : Nat) (acc : α)
      (f : α → Nat → CostedWith Or3Site α) (bodyMin : Nat),
      (∀ a k m, (f a k).work (fun _ => 1) m → bodyMin ≤ m) →
      ∀ n, (or3FoldNatRecCosted rem i acc f).work (fun _ => 1) n →
        rem * (1 + bodyMin) + 1 ≤ n
  | 0, _, _, _, _, _, n, hWork => by
    unfold or3FoldNatRecCosted at hWork
    have hEq : n = 1 := (CostedWith.op_work Or3Site.visit _ (fun _ => 1) n).mp hWork
    omega
  | rem + 1, i, acc, f, bodyMin, hf, n, hWork => by
    unfold or3FoldNatRecCosted at hWork
    rcases (CostedWith.charge_work Or3Site.visit _ (fun _ => 1) n).mp hWork with
      ⟨later, hBind, hN⟩
    have hPair := bind_work_ge_add hBind (hf acc i)
      (or3FoldNatRecCosted_unit_work_ge rem (i + 1) _ f bodyMin hf)
    rw [hN, Nat.succ_mul]
    omega

def csluOr2Or3MinStepUnitWorkFor (w : WireInterface) : Nat :=
  717 + 299 * w.iface.maxActions.word.toNat

def csluOr2Or3MinStepUnitWork : Nat := 1016

private theorem mapSite_work_iff {σ τ α : Type} (f : σ → τ) (c : CostedWith σ α)
    (κ : CostsOf τ) (n : Nat) :
    (c.mapSite f).work κ n ↔ c.work (fun s => κ (f s)) n := by
  obtain ⟨m1, hm1, hu1⟩ := (c.mapSite f).single κ
  obtain ⟨m2, hm2, hu2⟩ := c.single (fun s => κ (f s))
  have hLe1 : m1 ≤ m2 :=
    (CostedWith.mapSite_within_iff f c κ m2).mpr (fun k hk => Nat.le_of_eq (hu2 k hk)) m1 hm1
  have hLe2 : m2 ≤ m1 :=
    (CostedWith.mapSite_within_iff f c κ m1).mp (fun k hk => Nat.le_of_eq (hu1 k hk)) m2 hm2
  have hEq : m1 = m2 := Nat.le_antisymm hLe1 hLe2
  constructor
  · intro h
    have hn : n = m2 := (hu1 n h).trans hEq
    rwa [hn]
  · intro h
    have hn : n = m1 := (hu2 n h).trans hEq.symm
    rwa [hn]

theorem csluForwardStageCosted_unit_work_ge (w : WireInterface)
    (cslu : Acorn.Cslu.WireState w)
    (rawObs : StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (hCfg : cslu.cfg = Acorn.Cslu.Config.forWire w) (n : Nat)
    (hWork : (csluForwardStageCosted w cslu rawObs).work (fun _ => 1) n) :
    708 + 293 * w.iface.maxActions.word.toNat ≤ n := by
  unfold csluForwardStageCosted at hWork
  refine bind_work_ge_right hWork fun m1 hm1 => ?_
  have hAdd : 577 + (129 + ((293 * w.iface.maxActions.word.toNat + 1) + 1)) ≤ m1 :=
    bind_work_ge_add hm1
      (fun k hk => by
        rw [mapSite_work_iff] at hk
        rw [hCfg] at hk
        exact recForwardCosted_unit_work_ge defaultCsluOps w cslu.mem _ k hk)
      (fun k hk =>
        bind_work_ge_add hk
          (fun j hj => by
            rw [mapSite_work_iff] at hj
            exact forwardBankCsluCosted_unit_work_ge defaultCsluOps w cslu _ _ hCfg j hj)
          (fun j hj =>
            bind_work_ge_add hj
              (fun r hr => by
                rw [mapSite_work_iff] at hr
                exact evalQValuesCsluCosted_unit_work_ge defaultCsluOps w cslu _ _ _ hCfg r hr)
              (fun r hr => by
                have hrEq : r = 1 :=
                  (CostedWith.op_work (CsluOr2Or3Site.cslu .scalarOp) _ (fun _ => 1) r).mp hr
                omega)))
  omega

theorem or3PostStepCosted_unit_work_ge {maxActions : Word.Count} (cfg : Or3Config)
    (st : Or3State) (qVals : Array Binary32) (mask : ActionMask maxActions)
    (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat)
    (n : Nat)
    (hWork : (or3PostStepCosted cfg st qVals mask curScal planActive curNode action).work
      (fun _ => 1) n) :
    6 * maxActions.word.toNat + 5 ≤ n := by
  unfold or3PostStepCosted at hWork
  have hPair :
      (1 + ((2 * maxActions.word.toNat + 1) +
        ((2 * maxActions.word.toNat + 1) + (2 * maxActions.word.toNat + 1)))) + 1 ≤ n :=
    bind_work_ge_add hWork
      (fun k hk => by
        unfold recordPolicyPiCosted at hk
        refine bind_work_ge_add hk
          (fun j hj => by
            unfold or3FirstLegalCosted at hj
            refine bind_work_ge_right hj fun r hr => ?_
            split at hr
            · have hrEq : r = 1 :=
                (CostedWith.op_work Or3Site.policyPi _ (fun _ => 1) r).mp hr
              omega
            · have hrEq : r = 1 :=
                (CostedWith.op_work Or3Site.policyPi _ (fun _ => 1) r).mp hr
              omega)
          (fun j hj =>
            bind_work_ge_add hj
              (fun r hr => by
                unfold policyPiQMaxCosted or3FoldNatCosted at hr
                have hF := or3FoldNatRecCosted_unit_work_ge maxActions.word.toNat 0 _ _ 1
                  (fun _ _ s hs => by
                    have hsEq : s = 1 :=
                      (CostedWith.op_work Or3Site.policyPi _ (fun _ => 1) s).mp hs
                    omega) r hr
                omega)
              (fun r hr =>
                bind_work_ge_add hr
                  (fun s hs => by
                    unfold policyPiCountsCosted or3FoldNatCosted at hs
                    have hF := or3FoldNatRecCosted_unit_work_ge maxActions.word.toNat 0 _ _ 1
                      (fun _ _ u hu => by
                        have huEq : u = 1 :=
                          (CostedWith.op_work Or3Site.policyPi _ (fun _ => 1) u).mp hu
                        omega) s hs
                    omega)
                  (fun s hs => by
                    unfold or3FoldNatCosted at hs
                    have hF := or3FoldNatRecCosted_unit_work_ge maxActions.word.toNat 0 _ _ 1
                      (fun _ _ u hu => by
                        have huEq : u = 1 :=
                          (CostedWith.op_work Or3Site.policyPi _ (fun _ => 1) u).mp hu
                        omega) s hs
                    omega))))
      (fun k hk => by
        have hkEq : k = 1 := (CostedWith.op_work Or3Site.scalarOp _ (fun _ => 1) k).mp hk
        omega)
  omega

private theorem or2PreLearnCosted_unit_work_ge {maxTokens maxScalars : Nat} (cfg : Or2Config)
    (st : Or2State) (obs : StructuredObs maxTokens maxScalars) (n : Nat)
    (hWork : (or2PreLearnCosted cfg st obs).work (fun _ => 1) n) : 1 ≤ n := by
  unfold or2PreLearnCosted at hWork
  refine bind_work_ge_right hWork fun m1 hm1 => ?_
  refine bind_work_ge_right hm1 fun m2 hm2 => ?_
  refine bind_work_ge_right hm2 fun m3 hm3 => ?_
  have hEq : m3 = 1 := (CostedWith.op_work Or2Site.featExtract _ (fun _ => 1) m3).mp hm3
  omega

theorem csluOr2Or3StepCosted_unit_work_ge_for (w : WireInterface) (state : CsluOr2Or3State w)
    (percept : PolyPercept w.iface) (hWf : CsluOr2Or3WellFormed w state) (n : Nat)
    (hWork : (csluOr2Or3StepCosted w state percept).work (fun _ => 1) n) :
    csluOr2Or3MinStepUnitWorkFor w ≤ n := by
  unfold csluOr2Or3StepCosted at hWork
  have hTotal :
      1 + (1 + ((708 + 293 * w.iface.maxActions.word.toNat) +
        (1 + ((6 * w.iface.maxActions.word.toNat + 5) + 1)))) ≤ n :=
    bind_work_ge_add hWork
      (fun k hk => by
        have hkEq : k = 1 :=
          (CostedWith.op_work (CsluOr2Or3Site.cslu .scalarOp) _ (fun _ => 1) k).mp hk
        omega)
      (fun k hk =>
        bind_work_ge_add hk
          (fun j hj => by
            have hjEq : j = 1 :=
              (CostedWith.op_work (CsluOr2Or3Site.cslu .scalarOp) _ (fun _ => 1) j).mp hj
            omega)
          (fun j hj =>
            bind_work_ge_add hj
              (fun r hr =>
                csluForwardStageCosted_unit_work_ge w state.cslu percept.obs hWf.csluCfg r hr)
              (fun r hr =>
                bind_work_ge_add hr
                  (fun s hs => by
                    rw [mapSite_work_iff] at hs
                    exact or2PreLearnCosted_unit_work_ge _ state.or2 percept.obs s hs)
                  (fun s hs =>
                    bind_work_ge_right hs fun s1 hs1 =>
                      bind_work_ge_right hs1 fun s2 hs2 =>
                        bind_work_ge_right hs2 fun s3 hs3 =>
                          bind_work_ge_right hs3 fun s4 hs4 =>
                            bind_work_ge_right hs4 fun s5 hs5 =>
                              bind_work_ge_add hs5
                                (fun u hu => by
                                  rw [mapSite_work_iff] at hu
                                  exact or3PostStepCosted_unit_work_ge _ _ _ percept.available
                                    _ _ _ _ u hu)
                                (fun u hu =>
                                  bind_work_ge_right hu fun v hv => by
                                    have hvEq : v = 1 :=
                                      (CostedWith.op_work CsluOr2Or3Site.stepClose _
                                        (fun _ => 1) v).mp hv
                                    omega)))))
  unfold csluOr2Or3MinStepUnitWorkFor
  omega

theorem csluOr2Or3StepCosted_unit_work_ge (w : WireInterface) (state : CsluOr2Or3State w)
    (percept : PolyPercept w.iface) (hWf : CsluOr2Or3WellFormed w state) (n : Nat)
    (hWork : (csluOr2Or3StepCosted w state percept).work (fun _ => 1) n) :
    csluOr2Or3MinStepUnitWork ≤ n := by
  have hFor := csluOr2Or3StepCosted_unit_work_ge_for w state percept hWf n hWork
  have hPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  unfold csluOr2Or3MinStepUnitWork csluOr2Or3MinStepUnitWorkFor at *
  omega

private theorem csluOr2Or3SnapshotCostedPolyAgent_not_workWithin_of_state (w : WireInterface)
    (seed : UInt64) (snap0 : CsluOr2Or3Snapshot w) {budget : Nat}
    (hLt : budget < csluOr2Or3MinStepUnitWork) :
    ¬ WorkWithin (csluOr2Or3SnapshotCostedPolyAgent w seed) budget := by
  let p0 := defaultPolyPercept w.iface
  obtain ⟨n, hWork, _⟩ :=
    ((csluOr2Or3SnapshotCostedPolyAgent w seed).stepCosted snap0 p0).single (fun _ => 1)
  have hRaw := (csluOr2Or3SnapshotStepCosted_work_iff w snap0 p0 (fun _ => 1) n).mp hWork
  have hGe := csluOr2Or3StepCosted_unit_work_ge w (csluOr2Or3SnapshotToState w snap0) p0
    (csluOr2Or3SnapshotToState_wellFormed w snap0) n hRaw
  exact WorkWithin.not_of_witness snap0 p0 hWork (Nat.lt_of_lt_of_le hLt hGe)

theorem csluOr2Or3SnapshotCostedPolyAgent_not_workWithin_of_lt (w : WireInterface)
    (seed : UInt64) {budget : Nat} (hLt : budget < csluOr2Or3MinStepUnitWork) :
    ¬ WorkWithin (csluOr2Or3SnapshotCostedPolyAgent w seed) budget :=
  csluOr2Or3SnapshotCostedPolyAgent_not_workWithin_of_state w seed
    (csluOr2Or3SnapshotInit w seed) hLt

theorem csluOr2Or3SnapshotCostedPolyAgent_codec_admitted_work_refused (w : WireInterface)
    (seed : UInt64) {budget : Nat} (hLt : budget < csluOr2Or3MinStepUnitWork) :
    PolyCodecWithin (csluOr2Or3SnapshotCostedPolyAgent w seed).agent
      (csluOr2Or3StateBounds w).maxBytes (csluOr2Or3StateBounds w).maxEncodeSteps
      (csluOr2Or3StateBounds w).maxDecodeSteps (csluOr2Or3StateBounds w).maxHeapBytes ∧
    MemoryBitsWithin (csluOr2Or3SnapshotCostedPolyAgent w seed).agent
      (csluOr2Or3StateBitsTight w) ∧
    ¬ WorkWithin (csluOr2Or3SnapshotCostedPolyAgent w seed) budget ∧
    ∀ (maxBytes maxEnc maxDec maxMem : Nat),
      ¬ ResourceBoundedPolyAgent (csluOr2Or3SnapshotCostedPolyAgent w seed)
        ⟨maxBytes, maxEnc, maxDec, maxMem, budget⟩ :=
  ⟨csluOr2Or3SnapshotCostedPolyAgent_codecWithin w seed,
    csluOr2Or3SnapshotCostedPolyAgent_memoryBitsWithin_tight w seed,
    csluOr2Or3SnapshotCostedPolyAgent_not_workWithin_of_lt w seed hLt,
    fun _ _ _ _ hRes => csluOr2Or3SnapshotCostedPolyAgent_not_workWithin_of_lt w seed hLt hRes.2⟩

def csluOr2Or3TenDoorBeyondCapacity (margin : Nat) :
    BeyondCapacity r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
      (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin)
      (csluOr2Or3StateBitsTight r2a2CapTenDoorWire) margin :=
  tenDoorBeyondCapacityOfBits (csluOr2Or3StateBitsTight r2a2CapTenDoorWire) margin

private theorem toKernel_memoryWithin_tight_of_bounds {iface : Features.Interface}
    {agent : PolyAgent (PolyInterface.ofFixed iface)} {b : CodecResourceBounds}
    (hCodec : PolyCodecWithin agent b.maxBytes b.maxEncodeSteps
      b.maxDecodeSteps b.maxHeapBytes) :
    MemoryWithin agent.toKernel (csluOr2Or3TightBitsOf b) :=
  polyCodecWithin_toKernel_memoryWithin_tight hCodec

theorem csluOr2Or3TenDoor_resourceBoundedKernel_tight (seed : UInt64) :
    ResourceBoundedKernelAgent
      (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel
      ⟨csluOr2Or3StateBitsTight r2a2CapTenDoorWire,
        (csluOr2Or3WireFactory.envelope r2a2CapTenDoorWire).maxStepWorkUnits.toNat⟩ :=
  ⟨toKernel_memoryWithin_tight_of_bounds
      (csluOr2Or3SnapshotCostedPolyAgent_codecWithin r2a2CapTenDoorWire seed),
    CostedPolyAgent.toKernel_workWithin
      (csluOr2Or3SnapshotCostedPolyAgent_workWithin_envelope r2a2CapTenDoorWire seed)⟩

theorem csluOr2Or3Snapshot_tenDoor_beyondCapacity_unsolved_tight (seed : UInt64)
    (margin cycle : Nat) :
    ∃ assignment : Fin (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (csluOr2Or3TenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin) assignment
          (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
          cycle slot :=
  beyondCapacity_unsolved_resourceBounded (csluOr2Or3TenDoorBeyondCapacity margin)
    (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (csluOr2Or3TenDoor_resourceBoundedKernel_tight seed) cycle

theorem csluOr2Or3Snapshot_tenDoor_beyondCapacity_solved_bound_tight (seed : UInt64)
    (margin cycle : Nat)
    (solved : Finset (Fin (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10))
    (each : ∀ assignment ∈ solved, ∀ slot,
      SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
        (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin) assignment
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel cycle slot) :
    solved.card ≤ 2 ^ (csluOr2Or3StateBitsTight r2a2CapTenDoorWire) *
        1 ^ (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) ∧
      2 ^ margin * solved.card <
        10 ^ (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) := by
  have hB := beyondCapacity_solved_bound_resourceBounded
    (csluOr2Or3TenDoorBeyondCapacity margin)
    (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (csluOr2Or3TenDoor_resourceBoundedKernel_tight seed) cycle solved each
  have hCard : (csluOr2Or3TenDoorBeyondCapacity margin).members.card = 10 := by
    change (Finset.univ : Finset (Fin 10)).card = 10
    exact Fintype.card_fin 10
  have hCov : (csluOr2Or3TenDoorBeyondCapacity margin).cover = 1 := rfl
  rw [hCard, hCov] at hB
  exact hB

theorem csluOr2Or3Kernel_toKernel_loop_bisim (seed : UInt64)
    (world : Kernel.World r2a2CapTenDoorFixed) (start : world.State) :
    ∀ t : Nat,
      (Kernel.loop world
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
        start t).1 =
      (Kernel.loop world
        (wireFactoryToPolyAgent csluOr2Or3Kernel.factory r2a2CapTenDoorWire seed
          (csluOr2Or3Kernel_factory_legal r2a2CapTenDoorWire)).toKernel start t).1 ∧
      CsluOr2Or3StateEquiv r2a2CapTenDoorWire
        (csluOr2Or3SnapshotToState r2a2CapTenDoorWire
          (Kernel.loop world
            (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
            start t).2)
        (Kernel.loop world
          (wireFactoryToPolyAgent csluOr2Or3Kernel.factory r2a2CapTenDoorWire seed
            (csluOr2Or3Kernel_factory_legal r2a2CapTenDoorWire)).toKernel start t).2
  | 0 => by
    change start = start ∧
      CsluOr2Or3StateEquiv r2a2CapTenDoorWire
        (csluOr2Or3SnapshotToState r2a2CapTenDoorWire
          (csluOr2Or3SnapshotInit r2a2CapTenDoorWire seed))
        (csluOr2Or3Kernel.factory.init r2a2CapTenDoorWire seed)
    rw [csluOr2Or3Kernel_factory_eq]
    exact ⟨rfl, csluOr2Or3SnapshotInit_equiv r2a2CapTenDoorWire seed⟩
  | t + 1 => by
    obtain ⟨hW, hEq⟩ := csluOr2Or3Kernel_toKernel_loop_bisim seed world start t
    unfold Kernel.loop Kernel.interact
    dsimp only
    let lSnap : world.State × CsluOr2Or3Snapshot r2a2CapTenDoorWire := Kernel.loop world
      (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel start t
    let lRaw : world.State × CsluOr2Or3State r2a2CapTenDoorWire := Kernel.loop world
      (wireFactoryToPolyAgent csluOr2Or3Kernel.factory r2a2CapTenDoorWire seed
        (csluOr2Or3Kernel_factory_legal r2a2CapTenDoorWire)).toKernel start t
    let pSnap : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lSnap.1)
    let pRaw : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lRaw.1)
    change (world.step lSnap.1 (csluOr2Or3SnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).1 =
      world.step lRaw.1 (csluOr2Or3Kernel.factory.step r2a2CapTenDoorWire lRaw.2 pRaw).1) ∧
      CsluOr2Or3StateEquiv r2a2CapTenDoorWire
        (csluOr2Or3SnapshotToState r2a2CapTenDoorWire
          (csluOr2Or3SnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).2)
        (csluOr2Or3Kernel.factory.step r2a2CapTenDoorWire lRaw.2 pRaw).2
    have hW' : lSnap.1 = lRaw.1 := hW
    have hP' : pSnap = pRaw := by dsimp only [pSnap, pRaw]; rw [hW']
    have hEq' : CsluOr2Or3StateEquiv r2a2CapTenDoorWire
        (csluOr2Or3SnapshotToState r2a2CapTenDoorWire lSnap.2) lRaw.2 := hEq
    rw [csluOr2Or3Kernel_factory_step_eq_wire, hW', hP']
    have hStep := csluOr2Or3SnapshotStep_equiv r2a2CapTenDoorWire lSnap.2 lRaw.2 pRaw hEq'
    exact ⟨congrArg (world.step lRaw.1) hStep.1, hStep.2⟩

theorem csluOr2Or3Kernel_tenDoor_beyondCapacity_unsolved_tight (seed : UInt64)
    (margin cycle : Nat) :
    ∃ assignment : Fin (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (csluOr2Or3TenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent csluOr2Or3Kernel.factory r2a2CapTenDoorWire seed
            (csluOr2Or3Kernel_factory_legal r2a2CapTenDoorWire)).toKernel cycle slot := by
  obtain ⟨assignment, hMem, hNot⟩ :=
    csluOr2Or3Snapshot_tenDoor_beyondCapacity_unsolved_tight seed margin cycle
  refine ⟨assignment, hMem, fun hRaw => hNot fun slot => ?_⟩
  have hS := hRaw slot
  rcases hS with ⟨step, hLo, hHi, hGoal⟩
  let bits := csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent csluOr2Or3Kernel.factory r2a2CapTenDoorWire seed
          (csluOr2Or3Kernel_factory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 :=
    (csluOr2Or3Kernel_toKernel_loop_bisim seed camp st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 =
      slot ∧ _
  rw [hStateEq]
  exact hGoal

theorem csluOr2Or3WireFactory_twoStep_reward_adapts (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    let s0 := csluOr2Or3WireFactory.init w csluGreedySeed
    let s1 := (csluOr2Or3WireFactory.step w s0 (r2a2CapEmptyPercept w .zero)).2
    let s2Pos := (csluOr2Or3WireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one)).2
    let s2Neg := (csluOr2Or3WireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one.negate)).2
    (csluOr2Or3WireFactory.step w s2Pos (r2a2CapEmptyPercept w .zero)).1 ≠
      (csluOr2Or3WireFactory.step w s2Neg (r2a2CapEmptyPercept w .zero)).1 := by
  dsimp only
  let p0 := r2a2CapEmptyPercept w .zero
  let pPos := r2a2CapEmptyPercept w Binary32.one
  let pNeg := r2a2CapEmptyPercept w Binary32.one.negate
  have hTrPos := (csluOr2Or3_prefix_bisim_cslu_lt16 w csluGreedySeed [p0, pPos, p0]
    (by change 3 ≤ or3MinEvalSeen; decide)).1
  have hTrNeg := (csluOr2Or3_prefix_bisim_cslu_lt16 w csluGreedySeed [p0, pNeg, p0]
    (by change 3 ≤ or3MinEvalSeen; decide)).1
  unfold runCsluOr2Or3 runCslu at hTrPos hTrNeg
  dsimp only at hTrPos hTrNeg
  have hPosEq :
      (csluOr2Or3WireFactory.step w
        (csluOr2Or3WireFactory.step w
          (csluOr2Or3WireFactory.step w
            (csluOr2Or3WireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 =
      (csluWireFactory.step w
        (csluWireFactory.step w
          (csluWireFactory.step w (csluWireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 := by
    rw [csluOr2Or3WireFactory_init_eq, csluOr2Or3WireFactory_step_eq,
      csluOr2Or3WireFactory_step_eq, csluOr2Or3WireFactory_step_eq,
      csluWireFactory_step_eq, csluWireFactory_step_eq, csluWireFactory_step_eq]
    have h2 := List.cons.inj hTrPos
    have h1 := List.cons.inj h2.2
    exact (List.cons.inj h1.2).1
  have hNegEq :
      (csluOr2Or3WireFactory.step w
        (csluOr2Or3WireFactory.step w
          (csluOr2Or3WireFactory.step w
            (csluOr2Or3WireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 =
      (csluWireFactory.step w
        (csluWireFactory.step w
          (csluWireFactory.step w (csluWireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 := by
    rw [csluOr2Or3WireFactory_init_eq, csluOr2Or3WireFactory_step_eq,
      csluOr2Or3WireFactory_step_eq, csluOr2Or3WireFactory_step_eq,
      csluWireFactory_step_eq, csluWireFactory_step_eq, csluWireFactory_step_eq]
    have h2 := List.cons.inj hTrNeg
    have h1 := List.cons.inj h2.2
    exact (List.cons.inj h1.2).1
  rw [hPosEq, hNegEq]
  exact csluWireFactory_twoStep_reward_adapts w hTwo

theorem csluOr2Or3SnapshotCostedPolyAgent_twoStepRewardAdaptScore (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    twoStepRewardAdaptScore w (csluOr2Or3SnapshotCostedPolyAgent w csluGreedySeed).agent = 1 := by
  have hEq0 := csluOr2Or3SnapshotInit_equiv w csluGreedySeed
  have hEq1 := csluOr2Or3SnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq0
  have hEq2Pos := csluOr2Or3SnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w Binary32.one) hEq1.2
  have hEq2Neg :=
    csluOr2Or3SnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w Binary32.one.negate) hEq1.2
  have hEq3Pos := csluOr2Or3SnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq2Pos.2
  have hEq3Neg := csluOr2Or3SnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq2Neg.2
  have hNeRaw := csluOr2Or3WireFactory_twoStep_reward_adapts w hTwo
  unfold twoStepRewardAdaptScore
  dsimp only [csluOr2Or3SnapshotCostedPolyAgent, csluOr2Or3SnapshotPolyAgent]
  rw [hEq3Pos.1, hEq3Neg.1]
  simp only [hNeRaw, ↓reduceIte]

def csluOr2Or3WorkClass (w : WireInterface) (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    CostedPolyClass w.iface where
  Code := Option Bool
  decode
    | none => csluOr2Or3SnapshotCostedPolyAgent w csluGreedySeed
    | some choice => constChoiceWorkAgent hTwo choice

theorem csluOr2Or3WorkClass_tight_inhabited (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) (choice : Bool)
    {tightWork : Nat} (hTightLo : 1 ≤ tightWork) :
    WithinCostedPolyClass (csluOr2Or3WorkClass w hTwo)
      ⟨(csluOr2Or3StateBounds w).maxBytes, (csluOr2Or3StateBounds w).maxEncodeSteps,
        (csluOr2Or3StateBounds w).maxDecodeSteps, (csluOr2Or3StateBounds w).maxHeapBytes,
        tightWork⟩
      (constChoiceWorkAgent hTwo choice) := by
  have hBytes : 1 ≤ (csluOr2Or3StateBounds w).maxBytes := by
    rw [csluOr2Or3StateBounds_maxBytes_eq w]
    unfold csluOr2Or3MaxPayloadBytes csluMaxPayloadBytes
    omega
  have hEnc : 1 ≤ (csluOr2Or3StateBounds w).maxEncodeSteps :=
    Nat.le_trans hBytes (csluOr2Or3StateBounds w).encodeNonTrivial
  have hDec : 1 ≤ (csluOr2Or3StateBounds w).maxDecodeSteps :=
    Nat.le_trans hBytes (csluOr2Or3StateBounds w).decodeNonTrivial
  have hBase : ResourceBoundedPolyAgent (constChoiceWorkAgent hTwo choice) ⟨0, 1, 1, 0, 1⟩ := by
    refine ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
    intro _ percept
    exact CostedWith.op_within () _ (fun _ => 1)
  refine ⟨hBase.mono ⟨Nat.zero_le _, hEnc, hDec, Nat.zero_le _, hTightLo⟩, some choice, rfl⟩

private theorem polyBudgetOfBounds_le_of_work {b : CodecResourceBounds}
    {tightWork maxWork : Nat} (hLe : tightWork ≤ maxWork) :
    PolyResourceBudget.le
      ⟨b.maxBytes, b.maxEncodeSteps, b.maxDecodeSteps, b.maxHeapBytes, tightWork⟩
      (csluOr2Or3PolyBudgetOf b maxWork) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, hLe⟩

theorem csluOr2Or3_workOnly_classResourceGap (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {tightWork : Nat} (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < csluOr2Or3MinStepUnitWork) :
    (∃ bounded, WithinCostedPolyClass (csluOr2Or3WorkClass w hTwo)
      ⟨(csluOr2Or3StateBounds w).maxBytes, (csluOr2Or3StateBounds w).maxEncodeSteps,
        (csluOr2Or3StateBounds w).maxDecodeSteps, (csluOr2Or3StateBounds w).maxHeapBytes,
        tightWork⟩
      bounded) ∧
    ClassResourceGap (csluOr2Or3WorkClass w hTwo) (twoStepRewardAdaptScore w)
      ⟨(csluOr2Or3StateBounds w).maxBytes, (csluOr2Or3StateBounds w).maxEncodeSteps,
        (csluOr2Or3StateBounds w).maxDecodeSteps, (csluOr2Or3StateBounds w).maxHeapBytes,
        tightWork⟩
      (csluOr2Or3PolyResourceBudget w) := by
  have hLooseGe : tightWork ≤ (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat := by
    rw [← (csluOr2Or3WireStepUnitWorkBound_eq_wireEnvelope w).2]
    unfold csluOr2Or3WireStepUnitWorkBound csluOr2Or3MinStepUnitWork at *
    omega
  refine ⟨⟨constChoiceWorkAgent hTwo false,
      csluOr2Or3WorkClass_tight_inhabited w hTwo false hTightPos⟩,
    polyBudgetOfBounds_le_of_work hLooseGe,
    csluOr2Or3SnapshotCostedPolyAgent w csluGreedySeed,
    ⟨csluOr2Or3SnapshotCostedPolyAgent_resourceBounded w csluGreedySeed, none, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [csluOr2Or3SnapshotCostedPolyAgent_twoStepRewardAdaptScore w hTwo]
  cases code with
  | none =>
    rw [← hEq] at hRes
    exact False.elim (csluOr2Or3SnapshotCostedPolyAgent_not_workWithin_of_lt w csluGreedySeed
      hTightHi hRes.2)
  | some choice =>
    rw [← hEq]
    change twoStepRewardAdaptScore w (constChoiceWorkAgent hTwo choice).agent < 1
    unfold twoStepRewardAdaptScore constChoiceWorkAgent
    simp

private theorem workDependent_of_gap_bounds {iface : PolyInterface}
    {cls : CostedPolyClass iface} {score : PolyAgent iface → Nat}
    {b : CodecResourceBounds} {tightWork maxWork : Nat}
    (hGap : ClassResourceGap cls score
      ⟨b.maxBytes, b.maxEncodeSteps, b.maxDecodeSteps, b.maxHeapBytes, tightWork⟩
      (csluOr2Or3PolyBudgetOf b maxWork)) :
    ∃ target : ℕ, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent iface,
        WithinCostedPolyClass cls
          ⟨b.maxBytes, b.maxEncodeSteps, b.maxDecodeSteps, b.maxHeapBytes, work⟩
          costed →
        score costed.agent < target)
      tightWork maxWork :=
  hGap.workDependent Nat.lt_irrefl

theorem csluOr2Or3_workOnly_workDependent (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {tightWork : Nat} (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < csluOr2Or3MinStepUnitWork) :
    (∃ bounded, WithinCostedPolyClass (csluOr2Or3WorkClass w hTwo)
      ⟨(csluOr2Or3StateBounds w).maxBytes, (csluOr2Or3StateBounds w).maxEncodeSteps,
        (csluOr2Or3StateBounds w).maxDecodeSteps, (csluOr2Or3StateBounds w).maxHeapBytes,
        tightWork⟩
      bounded) ∧
    ∃ target : ℕ, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent w.iface,
        WithinCostedPolyClass (csluOr2Or3WorkClass w hTwo)
          ⟨(csluOr2Or3StateBounds w).maxBytes, (csluOr2Or3StateBounds w).maxEncodeSteps,
            (csluOr2Or3StateBounds w).maxDecodeSteps, (csluOr2Or3StateBounds w).maxHeapBytes,
            work⟩
          costed →
        twoStepRewardAdaptScore w costed.agent < target)
      tightWork (csluOr2Or3WireFactory.envelope w).maxStepWorkUnits.toNat :=
  let hGap := csluOr2Or3_workOnly_classResourceGap w hTwo hTightPos hTightHi
  ⟨hGap.1, workDependent_of_gap_bounds hGap.2⟩

def csluOr2Or3CheckpointCycle (w : WireInterface) (snap : CsluOr2Or3Snapshot w) :
    CsluOr2Or3Snapshot w :=
  match csluOr2Or3DecodeSnapshot w (csluOr2Or3EncodeSnapshot w snap) with
  | .ok restored => restored
  | .error _ => csluOr2Or3SnapshotInit w 0

theorem csluOr2Or3CheckpointCycle_eq (w : WireInterface) (snap : CsluOr2Or3Snapshot w) :
    csluOr2Or3CheckpointCycle w snap = snap := by
  unfold csluOr2Or3CheckpointCycle
  rw [csluOr2Or3Envelope_roundtrip w snap]

def runCsluOr2Or3CheckpointedTrace (w : WireInterface) :
    CsluOr2Or3Snapshot w → List (PolyPercept w.iface) →
      List (PolyAction w.iface) × CsluOr2Or3Snapshot w
  | snap, [] => ([], csluOr2Or3CheckpointCycle w snap)
  | snap, p :: ps =>
    let restored := csluOr2Or3CheckpointCycle w snap
    let out := csluOr2Or3SnapshotStep w restored p
    let rest := runCsluOr2Or3CheckpointedTrace w out.2 ps
    (out.1 :: rest.1, rest.2)

theorem csluOr2Or3_checkpoint_resume_trace_bisim (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ (snap : CsluOr2Or3Snapshot w) (s : CsluOr2Or3State w),
      CsluOr2Or3StateEquiv w (csluOr2Or3SnapshotToState w snap) s →
      (runCsluOr2Or3CheckpointedTrace w snap ps).1 =
        (runFactoryTrace csluOr2Or3WireFactory w s ps).1 ∧
      CsluOr2Or3StateEquiv w
        (csluOr2Or3SnapshotToState w (runCsluOr2Or3CheckpointedTrace w snap ps).2)
        (runFactoryTrace csluOr2Or3WireFactory w s ps).2 := by
  induction ps with
  | nil =>
    intro snap s hEq
    unfold runCsluOr2Or3CheckpointedTrace runFactoryTrace
    rw [csluOr2Or3CheckpointCycle_eq w snap]
    exact ⟨rfl, hEq⟩
  | cons p ps ih =>
    intro snap s hEq
    unfold runCsluOr2Or3CheckpointedTrace runFactoryTrace
    dsimp only
    rw [csluOr2Or3CheckpointCycle_eq w snap]
    have hStep := csluOr2Or3SnapshotStep_equiv w snap s p hEq
    have hRest := ih (csluOr2Or3SnapshotStep w snap p).2
      (csluOr2Or3WireFactory.step w s p).2 hStep.2
    exact ⟨by rw [hStep.1, hRest.1], hRest.2⟩

theorem csluOr2Or3_checkpoint_resume_trace_eq (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) :
    (runCsluOr2Or3CheckpointedTrace w (csluOr2Or3SnapshotInit w seed) ps).1 =
      (runFactoryTrace csluOr2Or3WireFactory w (csluOr2Or3WireFactory.init w seed) ps).1 ∧
    CsluOr2Or3StateEquiv w
      (csluOr2Or3SnapshotToState w
        (runCsluOr2Or3CheckpointedTrace w (csluOr2Or3SnapshotInit w seed) ps).2)
      (runFactoryTrace csluOr2Or3WireFactory w (csluOr2Or3WireFactory.init w seed) ps).2 :=
  csluOr2Or3_checkpoint_resume_trace_bisim w ps (csluOr2Or3SnapshotInit w seed)
    (csluOr2Or3WireFactory.init w seed) (csluOr2Or3SnapshotInit_equiv w seed)

private theorem csluOr2Or3SnapshotStep_eq_v2WireStep (w : WireInterface)
    (snap : CsluOr2Or3Snapshot w) (sV2 : Acorn.V2.Agent.WireState w)
    (p : PolyPercept w.iface)
    (hSnap : snap = (sV2.cslu, (sV2.or2, sV2.or3))) :
    (csluOr2Or3SnapshotStep w snap p).1 = (Acorn.V2.Agent.v2WireFactory.step w sV2 p).1 ∧
    (csluOr2Or3SnapshotStep w snap p).2 =
      ((Acorn.V2.Agent.v2WireFactory.step w sV2 p).2.cslu,
        ((Acorn.V2.Agent.v2WireFactory.step w sV2 p).2.or2,
         (Acorn.V2.Agent.v2WireFactory.step w sV2 p).2.or3)) := by
  subst hSnap
  have hV2 := v2Step_csluOr2Or3_eq (Acorn.V2.Agent.AgentConfig.forWire w) sV2
    p.obs p.reward p.available p.signals
  dsimp only at hV2
  rw [Acorn.V2.Agent.v2WireFactory_step_eq, Acorn.V2.Agent.v2WireStep_eq_step]
  dsimp only
  refine ⟨hV2.1.symm, ?_⟩
  apply Prod.ext
  · exact hV2.2.1.symm
  · exact Prod.ext (Subtype.ext hV2.2.2.1.symm) (Subtype.ext hV2.2.2.2.symm)

theorem csluOr2Or3SnapshotCostedPolyAgent_loop_bisim_v2WireFactory (w : WireInterface)
    (seed : UInt64) (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
            (v2WireFactory_legal w)) start t).1 ∧
      (PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t).2 =
        let sV2 := (PolyKernel.loop world
          (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
            (v2WireFactory_legal w)) start t).2
        (sV2.cslu, (sV2.or2, sV2.or3))
  | 0 => by
    change start = start ∧
      csluOr2Or3SnapshotInit w seed =
        ((Acorn.V2.Agent.v2WireFactory.init w seed).cslu,
          ((Acorn.V2.Agent.v2WireFactory.init w seed).or2,
           (Acorn.V2.Agent.v2WireFactory.init w seed).or3))
    refine ⟨rfl, ?_⟩
    unfold csluOr2Or3SnapshotInit
    exact Prod.ext (v2Init_cslu_eq_snapshotInit w seed).symm
      (Prod.ext (Subtype.ext (v2Init_or2_eq w seed).symm)
        (Subtype.ext (v2Init_or3_eq w seed).symm))
  | t + 1 => by
    obtain ⟨hW, hSnap⟩ :=
      csluOr2Or3SnapshotCostedPolyAgent_loop_bisim_v2WireFactory w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lSnap : world.State × CsluOr2Or3Snapshot w :=
      PolyKernel.loop world (csluOr2Or3SnapshotPolyAgent w seed) start t
    let lV2 : world.State × Acorn.V2.Agent.WireState w :=
      PolyKernel.loop world
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
          (v2WireFactory_legal w)) start t
    change (world.step lSnap.1 (csluOr2Or3SnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
      world.step lV2.1 (Acorn.V2.Agent.v2WireFactory.step w lV2.2 (world.percept lV2.1)).1) ∧
      (csluOr2Or3SnapshotStep w lSnap.2 (world.percept lSnap.1)).2 =
        ((Acorn.V2.Agent.v2WireFactory.step w lV2.2 (world.percept lV2.1)).2.cslu,
          ((Acorn.V2.Agent.v2WireFactory.step w lV2.2 (world.percept lV2.1)).2.or2,
           (Acorn.V2.Agent.v2WireFactory.step w lV2.2 (world.percept lV2.1)).2.or3))
    have hW' : lSnap.1 = lV2.1 := hW
    have hSnap' : lSnap.2 = (lV2.2.cslu, (lV2.2.or2, lV2.2.or3)) := hSnap
    rw [hW']
    have hStep := csluOr2Or3SnapshotStep_eq_v2WireStep w lSnap.2 lV2.2 (world.percept lV2.1) hSnap'
    exact ⟨congrArg (world.step lV2.1) hStep.1, hStep.2⟩

theorem csluOr2Or3SnapshotCostedPolyAgent_loop_eq_v2WireFactory (w : WireInterface)
    (seed : UInt64) (world : PolyWorld w.iface) (start : world.State) (t : Nat) :
    (PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t).1 =
      (PolyKernel.loop world
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
          (v2WireFactory_legal w)) start t).1 ∧
    PolyKernel.actionAt world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t =
      PolyKernel.actionAt world
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
          (v2WireFactory_legal w)) start t := by
  obtain ⟨hW, hSnap⟩ :=
    csluOr2Or3SnapshotCostedPolyAgent_loop_bisim_v2WireFactory w seed world start t
  refine ⟨hW, ?_⟩
  let lSnap : world.State × CsluOr2Or3Snapshot w :=
    PolyKernel.loop world (csluOr2Or3SnapshotCostedPolyAgent w seed).agent start t
  let lV2 : world.State × Acorn.V2.Agent.WireState w :=
    PolyKernel.loop world
      (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
        (v2WireFactory_legal w)) start t
  have hW' : lSnap.1 = lV2.1 := hW
  have hSnap' : lSnap.2 = (lV2.2.cslu, (lV2.2.or2, lV2.2.or3)) := hSnap
  change (csluOr2Or3SnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
    (Acorn.V2.Agent.v2WireFactory.step w lV2.2 (world.percept lV2.1)).1
  rw [hW']
  exact (csluOr2Or3SnapshotStep_eq_v2WireStep w lSnap.2 lV2.2 (world.percept lV2.1) hSnap').1

theorem csluOr2Or3SnapshotCostedPolyAgent_trace_eq_v2WireFactory (w : WireInterface)
    (seed : UInt64) (ps : List (PolyPercept w.iface)) :
    (runCsluOr2Or3CheckpointedTrace w (csluOr2Or3SnapshotInit w seed) ps).1 =
      (runFactoryTrace Acorn.V2.Agent.v2WireFactory w
        (Acorn.V2.Agent.v2WireFactory.init w seed) ps).1 :=
  (csluOr2Or3_checkpoint_resume_trace_eq w seed ps).1.trans
    (v2WireFactory_trace_eq_csluOr2Or3 w seed ps).symm

theorem v2WireFactory_toKernel_loop_bisim_csluOr2Or3 (seed : UInt64)
    (world : Kernel.World r2a2CapTenDoorFixed) (start : world.State) :
    ∀ t : Nat,
      (Kernel.loop world
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
        start t).1 =
      (Kernel.loop world
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel start t).1 ∧
      (Kernel.loop world
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
        start t).2 =
        let sV2 := (Kernel.loop world
          (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
            (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel start t).2
        (sV2.cslu, (sV2.or2, sV2.or3))
  | 0 => by
    change start = start ∧
      csluOr2Or3SnapshotInit r2a2CapTenDoorWire seed =
        ((Acorn.V2.Agent.v2WireFactory.init r2a2CapTenDoorWire seed).cslu,
          ((Acorn.V2.Agent.v2WireFactory.init r2a2CapTenDoorWire seed).or2,
           (Acorn.V2.Agent.v2WireFactory.init r2a2CapTenDoorWire seed).or3))
    refine ⟨rfl, ?_⟩
    unfold csluOr2Or3SnapshotInit
    exact Prod.ext (v2Init_cslu_eq_snapshotInit r2a2CapTenDoorWire seed).symm
      (Prod.ext (Subtype.ext (v2Init_or2_eq r2a2CapTenDoorWire seed).symm)
        (Subtype.ext (v2Init_or3_eq r2a2CapTenDoorWire seed).symm))
  | t + 1 => by
    obtain ⟨hW, hSnap⟩ := v2WireFactory_toKernel_loop_bisim_csluOr2Or3 seed world start t
    unfold Kernel.loop Kernel.interact
    dsimp only
    let lSnap : world.State × CsluOr2Or3Snapshot r2a2CapTenDoorWire := Kernel.loop world
      (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel start t
    let lV2 : world.State × Acorn.V2.Agent.WireState r2a2CapTenDoorWire := Kernel.loop world
      (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
        (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel start t
    let pSnap : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lSnap.1)
    let pV2 : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lV2.1)
    change (world.step lSnap.1 (csluOr2Or3SnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).1 =
      world.step lV2.1 (Acorn.V2.Agent.v2WireFactory.step r2a2CapTenDoorWire lV2.2 pV2).1) ∧
      (csluOr2Or3SnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).2 =
        ((Acorn.V2.Agent.v2WireFactory.step r2a2CapTenDoorWire lV2.2 pV2).2.cslu,
          ((Acorn.V2.Agent.v2WireFactory.step r2a2CapTenDoorWire lV2.2 pV2).2.or2,
           (Acorn.V2.Agent.v2WireFactory.step r2a2CapTenDoorWire lV2.2 pV2).2.or3))
    have hW' : lSnap.1 = lV2.1 := hW
    have hP' : pSnap = pV2 := by dsimp only [pSnap, pV2]; rw [hW']
    have hSnap' : lSnap.2 = (lV2.2.cslu, (lV2.2.or2, lV2.2.or3)) := hSnap
    rw [hW', hP']
    have hStep := csluOr2Or3SnapshotStep_eq_v2WireStep r2a2CapTenDoorWire lSnap.2 lV2.2 pV2 hSnap'
    exact ⟨congrArg (world.step lV2.1) hStep.1, hStep.2⟩

theorem v2WireFactory_tenDoor_beyondCapacity_unsolved_tight_via_csluOr2Or3 (seed : UInt64)
    (margin cycle : Nat) :
    ∃ assignment : Fin (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (csluOr2Or3TenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
            (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel cycle slot := by
  obtain ⟨assignment, hMem, hNot⟩ :=
    csluOr2Or3Snapshot_tenDoor_beyondCapacity_unsolved_tight seed margin cycle
  refine ⟨assignment, hMem, fun hV2 => hNot fun slot => ?_⟩
  rcases hV2 slot with ⟨step, hLo, hHi, hGoal⟩
  let bits := csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 :=
    (v2WireFactory_toKernel_loop_bisim_csluOr2Or3 seed camp st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 =
      slot ∧ _
  rw [hStateEq]
  exact hGoal

theorem v2WireFactory_tenDoor_beyondCapacity_solved_bound_tight_via_csluOr2Or3 (seed : UInt64)
    (margin cycle : Nat)
    (solved : Finset (Fin (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10))
    (each : ∀ assignment ∈ solved, ∀ slot,
      SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
        (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin) assignment
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel cycle slot) :
    solved.card ≤ 2 ^ (csluOr2Or3StateBitsTight r2a2CapTenDoorWire) *
        1 ^ (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) ∧
      2 ^ margin * solved.card <
        10 ^ (csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin + 1) := by
  refine csluOr2Or3Snapshot_tenDoor_beyondCapacity_solved_bound_tight seed margin cycle solved ?_
  intro assignment hMem slot
  rcases each assignment hMem slot with ⟨step, hLo, hHi, hGoal⟩
  let bits := csluOr2Or3StateBitsTight r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 :=
    (v2WireFactory_toKernel_loop_bisim_csluOr2Or3 seed camp st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (csluOr2Or3SnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 =
      slot ∧ _
  rw [hStateEq]
  exact hGoal

theorem v2WireFactory_twoStep_reward_adapts_via_csluOr2Or3 (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    let s0 := Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed
    let s1 := (Acorn.V2.Agent.v2WireFactory.step w s0 (r2a2CapEmptyPercept w .zero)).2
    let s2Pos := (Acorn.V2.Agent.v2WireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one)).2
    let s2Neg :=
      (Acorn.V2.Agent.v2WireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one.negate)).2
    (Acorn.V2.Agent.v2WireFactory.step w s2Pos (r2a2CapEmptyPercept w .zero)).1 ≠
      (Acorn.V2.Agent.v2WireFactory.step w s2Neg (r2a2CapEmptyPercept w .zero)).1 ∧
    twoStepRewardAdaptScore w
      (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w csluGreedySeed
        (v2WireFactory_legal w)) = 1 := by
  dsimp only
  let p0 := r2a2CapEmptyPercept w .zero
  let pPos := r2a2CapEmptyPercept w Binary32.one
  let pNeg := r2a2CapEmptyPercept w Binary32.one.negate
  have hTrPos := v2WireFactory_trace_eq_csluOr2Or3 w csluGreedySeed [p0, pPos, p0]
  have hTrNeg := v2WireFactory_trace_eq_csluOr2Or3 w csluGreedySeed [p0, pNeg, p0]
  unfold runFactoryTrace at hTrPos hTrNeg
  dsimp only at hTrPos hTrNeg
  have hPosEq :
      (Acorn.V2.Agent.v2WireFactory.step w
        (Acorn.V2.Agent.v2WireFactory.step w
          (Acorn.V2.Agent.v2WireFactory.step w
            (Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 =
      (csluOr2Or3WireFactory.step w
        (csluOr2Or3WireFactory.step w
          (csluOr2Or3WireFactory.step w
            (csluOr2Or3WireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 := by
    have h2 := List.cons.inj hTrPos
    have h1 := List.cons.inj h2.2
    exact (List.cons.inj h1.2).1
  have hNegEq :
      (Acorn.V2.Agent.v2WireFactory.step w
        (Acorn.V2.Agent.v2WireFactory.step w
          (Acorn.V2.Agent.v2WireFactory.step w
            (Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 =
      (csluOr2Or3WireFactory.step w
        (csluOr2Or3WireFactory.step w
          (csluOr2Or3WireFactory.step w
            (csluOr2Or3WireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 := by
    have h2 := List.cons.inj hTrNeg
    have h1 := List.cons.inj h2.2
    exact (List.cons.inj h1.2).1
  have hNe :
      (Acorn.V2.Agent.v2WireFactory.step w
        (Acorn.V2.Agent.v2WireFactory.step w
          (Acorn.V2.Agent.v2WireFactory.step w
            (Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 ≠
      (Acorn.V2.Agent.v2WireFactory.step w
        (Acorn.V2.Agent.v2WireFactory.step w
          (Acorn.V2.Agent.v2WireFactory.step w
            (Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 := by
    rw [hPosEq, hNegEq]
    exact csluOr2Or3WireFactory_twoStep_reward_adapts w hTwo
  refine ⟨hNe, ?_⟩
  unfold twoStepRewardAdaptScore
  simp only [wireFactoryToPolyAgent_initial, wireFactoryToPolyAgent_act]
  exact ite_eq_right hNe

end AcornVerif.CsluOr2Or3PolyWork
