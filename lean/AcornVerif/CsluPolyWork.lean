module

public import AcornVerif.CsluContracts
public import AcornVerif.R2A2CapPolyWork
public import AcornVerif.V2.AgentV2Frame2Bridge

@[expose] public section

namespace AcornVerif.CsluPolyWork

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Features Acorn.Poly Acorn.Wire Acorn.Cslu
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.PolyWork
open AcornVerif.Targets.TrackBRung
open AcornVerif.CsluContracts
open AcornVerif.R2A2CapPolyWork
open AcornVerif.CurrentArithmetic
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2Frame2Bridge

theorem csluKernel_factory_legal (w : WireInterface) :
    ∀ (state : WireState w) (percept : PolyPercept w.iface),
      PolyAction.Legal percept.available (csluKernel.factory.step w state percept).1 := by
  rw [csluKernel_fields.2.1]
  exact csluWireFactory_legal w

private theorem csluKernel_factory_step_eq (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    csluKernel.factory.step w state percept = csluStep w state percept := by
  rw [csluKernel_fields.2.1, csluWireFactory_step_eq]

private theorem csluKernel_factory_step_eq_wire (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    csluKernel.factory.step w state percept = csluWireFactory.step w state percept := by
  rw [csluKernel_fields.2.1]

def csluStateBounds (w : WireInterface) : CodecResourceBounds :=
  (csluStateFormat_boundedExact w).bounds

def csluExactCodec (w : WireInterface) : ExactCodec (CsluSnapshot w) CsluSite where
  format := csluStateFormat w
  exact := (csluStateFormat_boundedExact w).exact
  budget :=
    { maxBytes := (csluStateBounds w).maxBytes
      encodeWorkBound := (csluStateBounds w).maxEncodeSteps
      decodeWorkBound := (csluStateBounds w).maxDecodeSteps
      memoryBoundBytes := (csluStateBounds w).maxHeapBytes }
  encodedBounded := (csluStateFormat_boundedExact w).encodedBounded
  encodeCosted v :=
    repeatCharge (csluStateBounds w).maxEncodeSteps Acorn.R2A2Cap.R2A2CapSite.visit
      (CostedWith.pure ((csluStateFormat w).encode v))
  decodeCosted bytes :=
    repeatCharge (csluStateBounds w).maxDecodeSteps Acorn.R2A2Cap.R2A2CapSite.visit
      (CostedWith.pure ((csluStateFormat w).decode bytes))
  encodeMatches _ :=
    (repeatCharge_val _ Acorn.R2A2Cap.R2A2CapSite.visit _).trans (CostedWith.pure_val _)
  decodeMatches _ :=
    (repeatCharge_val _ Acorn.R2A2Cap.R2A2CapSite.visit _).trans (CostedWith.pure_val _)
  encodeWork κ := (csluStateBounds w).maxEncodeSteps * κ .visit
  decodeWork κ := (csluStateBounds w).maxDecodeSteps * κ .visit
  encodeWithin κ _ :=
    (repeatCharge_within (csluStateBounds w).maxEncodeSteps Acorn.R2A2Cap.R2A2CapSite.visit
      (CostedWith.pure_within _ κ)).mono (Nat.le_of_eq (Nat.add_zero _))
  decodeWithin κ _ :=
    (repeatCharge_within (csluStateBounds w).maxDecodeSteps Acorn.R2A2Cap.R2A2CapSite.visit
      (CostedWith.pure_within _ κ)).mono (Nat.le_of_eq (Nat.add_zero _))
  encodeUnitBound := Nat.le_of_eq (Nat.mul_one _)
  decodeUnitBound := Nat.le_of_eq (Nat.mul_one _)

def csluPolyResourceBudget (w : WireInterface) : PolyResourceBudget where
  maxBytes := (csluStateBounds w).maxBytes
  maxEncodeWork := (csluStateBounds w).maxEncodeSteps
  maxDecodeWork := (csluStateBounds w).maxDecodeSteps
  maxMemoryBytes := (csluStateBounds w).maxHeapBytes
  maxWorkPerStep := (csluWireFactory.envelope w).maxStepWorkUnits.toNat

def csluStateBitsTight (w : WireInterface) : Nat :=
  8 * (csluStateBounds w).maxBytes

theorem csluStateBounds_maxBytes_eq (w : WireInterface) :
    (csluStateBounds w).maxBytes = 20894 + 3353 * w.iface.maxActions.word.toNat := by
  unfold csluStateBounds
  exact csluStateFormat_maxBytes_eq w

theorem csluStateBitsTight_eq (w : WireInterface) :
    csluStateBitsTight w = 8 * (20894 + 3353 * w.iface.maxActions.word.toNat) := by
  unfold csluStateBitsTight
  rw [csluStateBounds_maxBytes_eq w]

def csluWfStepCosted (w : WireInterface)
    (s : { st : WireState w // WellFormedState w st }) (p : PolyPercept w.iface) :
    CostedWith CsluSite (PolyAction w.iface × { st : WireState w // WellFormedState w st }) :=
  CostedWith.bind (csluStepCosted w s.val p) fun _ =>
    let out := csluStep w s.val p
    CostedWith.pure (out.1, ⟨out.2, csluStep_preserves_wellFormed w s.val p s.property⟩)

theorem csluWfStepCosted_work_iff (w : WireInterface)
    (s : { st : WireState w // WellFormedState w st }) (p : PolyPercept w.iface)
    (κ : CostsOf CsluSite) (n : Nat) :
    (csluWfStepCosted w s p).work κ n ↔ (csluStepCosted w s.val p).work κ n := by
  unfold csluWfStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hZ : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    subst hZ
    simpa only [Nat.add_zero] using hHere
  · intro hWork
    exact ⟨n, 0, hWork, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

theorem csluWfStepCosted_val_eq_stepCosted (w : WireInterface)
    (s : { st : WireState w // WellFormedState w st }) (p : PolyPercept w.iface) :
    (csluWfStepCosted w s p).val.1 = (csluStepCosted w s.val p).val.1 ∧
    (csluWfStepCosted w s p).val.2.val = (csluStepCosted w s.val p).val.2 := by
  unfold csluWfStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val, csluStepCosted_val]
  exact ⟨rfl, rfl⟩

def csluWfPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface where
  Memory := { st : WireState w // WellFormedState w st }
  initial := ⟨csluWireFactory.init w seed, csluWireInit_wellFormed w seed⟩
  act s p :=
    let out := csluStep w s.val p
    (out.1, ⟨out.2, csluStep_preserves_wellFormed w s.val p s.property⟩)
  legal s p := csluStep_legal w s.val p

def csluWfCostedPolyAgent (w : WireInterface) (seed : UInt64) : CostedPolyAgent w.iface where
  agent := csluWfPolyAgent w seed
  costSite := CsluSite
  stepCosted := csluWfStepCosted w
  stepMatches s p := by
    unfold csluWfStepCosted csluWfPolyAgent
    dsimp only
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val]

theorem csluWfCostedPolyAgent_loop_eq (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (csluWfCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluKernel.factory w seed
            (csluKernel_factory_legal w)) start t).1 ∧
      (PolyKernel.loop world (csluWfCostedPolyAgent w seed).agent start t).2.val =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluKernel.factory w seed
            (csluKernel_factory_legal w)) start t).2
  | 0 => by
    change start = start ∧ csluWireFactory.init w seed = csluKernel.factory.init w seed
    rw [csluKernel_fields.2.1]
    exact ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hW, hM⟩ := csluWfCostedPolyAgent_loop_eq w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lWf : world.State × { st : WireState w // WellFormedState w st } :=
      PolyKernel.loop world (csluWfCostedPolyAgent w seed).agent start t
    let lRaw : world.State × WireState w :=
      PolyKernel.loop world
        (wireFactoryToPolyAgent csluKernel.factory w seed
          (csluKernel_factory_legal w)) start t
    change (world.step lWf.1 (csluStep w lWf.2.val (world.percept lWf.1)).1 =
      world.step lRaw.1 (csluKernel.factory.step w lRaw.2 (world.percept lRaw.1)).1) ∧
      (csluStep w lWf.2.val (world.percept lWf.1)).2 =
        (csluKernel.factory.step w lRaw.2 (world.percept lRaw.1)).2
    have hW' : lWf.1 = lRaw.1 := hW
    have hM' : lWf.2.val = lRaw.2 := hM
    rw [csluKernel_factory_step_eq, hW', hM']
    exact ⟨rfl, rfl⟩

theorem csluWfCostedPolyAgent_parametricWorkWithin (w : WireInterface) (seed : UInt64) :
    ParametricWorkWithin (csluWfCostedPolyAgent w seed)
      (fun κ => csluStepWork κ (Config.forWire w) w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat) := by
  intro κ s p n hWork
  have hRaw := (csluWfStepCosted_work_iff w s p κ n).mp hWork
  have hWithin := csluStepCosted_within w s.val p κ n hRaw
  rwa [s.property.cfgEq] at hWithin

theorem csluWfCostedPolyAgent_workWithin_envelope (w : WireInterface) (seed : UInt64) :
    WorkWithin (csluWfCostedPolyAgent w seed)
      (csluWireFactory.envelope w).maxStepWorkUnits.toNat := by
  intro s p n hWork
  have hRaw := (csluWfStepCosted_work_iff w s p (fun _ => 1) n).mp hWork
  exact csluWireFactory_envelope_stepWork_sound w s.val p s.property n hRaw

def csluSnapshotStepCosted (w : WireInterface) (snap : CsluSnapshot w)
    (p : PolyPercept w.iface) : CostedWith CsluSite (PolyAction w.iface × CsluSnapshot w) :=
  CostedWith.bind (csluStepCosted w (snap.toState w) p) fun _ =>
    CostedWith.pure (csluSnapshotStep w snap p)

theorem csluSnapshotStepCosted_work_iff (w : WireInterface) (snap : CsluSnapshot w)
    (p : PolyPercept w.iface) (κ : CostsOf CsluSite) (n : Nat) :
    (csluSnapshotStepCosted w snap p).work κ n ↔
      (csluStepCosted w (snap.toState w) p).work κ n := by
  unfold csluSnapshotStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hZ : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    subst hZ
    simpa only [Nat.add_zero] using hHere
  · intro hWork
    exact ⟨n, 0, hWork, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

def csluSnapshotPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface where
  Memory := CsluSnapshot w
  initial := csluSnapshotInit w seed
  act := csluSnapshotStep w
  legal := csluSnapshotStep_legal w

def csluSnapshotCostedPolyAgent (w : WireInterface) (seed : UInt64) :
    CostedPolyAgent w.iface where
  agent := csluSnapshotPolyAgent w seed
  costSite := CsluSite
  stepCosted := csluSnapshotStepCosted w
  stepMatches snap p := by
    unfold csluSnapshotStepCosted csluSnapshotPolyAgent
    dsimp only
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val]

theorem csluSnapshotCostedPolyAgent_loop_bisim (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (csluSnapshotCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluKernel.factory w seed
            (csluKernel_factory_legal w)) start t).1 ∧
      CsluStateEquiv w
        ((PolyKernel.loop world (csluSnapshotCostedPolyAgent w seed).agent start t).2.toState w)
        (PolyKernel.loop world
          (wireFactoryToPolyAgent csluKernel.factory w seed
            (csluKernel_factory_legal w)) start t).2
  | 0 => by
    change start = start ∧
      CsluStateEquiv w ((csluSnapshotInit w seed).toState w) (csluKernel.factory.init w seed)
    rw [csluKernel_fields.2.1]
    exact ⟨rfl, csluSnapshotInit_equiv w seed⟩
  | t + 1 => by
    obtain ⟨hW, hEq⟩ := csluSnapshotCostedPolyAgent_loop_bisim w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lSnap : world.State × CsluSnapshot w :=
      PolyKernel.loop world (csluSnapshotPolyAgent w seed) start t
    let lRaw : world.State × WireState w := PolyKernel.loop world
      (wireFactoryToPolyAgent csluKernel.factory w seed (csluKernel_factory_legal w)) start t
    change (world.step lSnap.1 (csluSnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
      world.step lRaw.1 (csluKernel.factory.step w lRaw.2 (world.percept lRaw.1)).1) ∧
      CsluStateEquiv w
        ((csluSnapshotStep w lSnap.2 (world.percept lSnap.1)).2.toState w)
        (csluKernel.factory.step w lRaw.2 (world.percept lRaw.1)).2
    have hW' : lSnap.1 = lRaw.1 := hW
    have hEq' : CsluStateEquiv w (lSnap.2.toState w) lRaw.2 := hEq
    rw [csluKernel_factory_step_eq_wire, hW']
    have hStep := csluSnapshotStep_equiv w lSnap.2 lRaw.2 (world.percept lRaw.1) hEq'
    exact ⟨congrArg (world.step lRaw.1) hStep.1, hStep.2⟩

theorem csluSnapshotCostedPolyAgent_loop_eq (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) (t : Nat) :
    (PolyKernel.loop world (csluSnapshotCostedPolyAgent w seed).agent start t).1 =
      (PolyKernel.loop world
        (wireFactoryToPolyAgent csluKernel.factory w seed
          (csluKernel_factory_legal w)) start t).1 ∧
    PolyKernel.actionAt world (csluSnapshotCostedPolyAgent w seed).agent start t =
      PolyKernel.actionAt world
        (wireFactoryToPolyAgent csluKernel.factory w seed
          (csluKernel_factory_legal w)) start t := by
  obtain ⟨hW, hEq⟩ := csluSnapshotCostedPolyAgent_loop_bisim w seed world start t
  refine ⟨hW, ?_⟩
  let lSnap : world.State × CsluSnapshot w :=
    PolyKernel.loop world (csluSnapshotCostedPolyAgent w seed).agent start t
  let lRaw : world.State × WireState w :=
    PolyKernel.loop world
      (wireFactoryToPolyAgent csluKernel.factory w seed (csluKernel_factory_legal w)) start t
  have hW' : lSnap.1 = lRaw.1 := hW
  have hEq' : CsluStateEquiv w (lSnap.2.toState w) lRaw.2 := hEq
  change (csluSnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
    (csluKernel.factory.step w lRaw.2 (world.percept lRaw.1)).1
  rw [hW', csluKernel_factory_step_eq_wire]
  exact (csluSnapshotStep_equiv w lSnap.2 lRaw.2 (world.percept lRaw.1) hEq').1

theorem csluSnapshotCostedPolyAgent_parametricWorkWithin (w : WireInterface) (seed : UInt64) :
    ParametricWorkWithin (csluSnapshotCostedPolyAgent w seed)
      (fun κ => csluStepWork κ (Config.forWire w) w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat) := by
  intro κ snap p n hWork
  have hRaw := (csluSnapshotStepCosted_work_iff w snap p κ n).mp hWork
  have hWf := snap.toState_wellFormed w
  have hWithin := csluStepCosted_within w (snap.toState w) p κ n hRaw
  rwa [hWf.cfgEq] at hWithin

theorem csluSnapshotCostedPolyAgent_workWithin_envelope (w : WireInterface) (seed : UInt64) :
    WorkWithin (csluSnapshotCostedPolyAgent w seed)
      (csluWireFactory.envelope w).maxStepWorkUnits.toNat := by
  intro snap p n hWork
  have hRaw := (csluSnapshotStepCosted_work_iff w snap p (fun _ => 1) n).mp hWork
  exact csluWireFactory_envelope_stepWork_sound w (snap.toState w) p (snap.toState_wellFormed w)
    n hRaw

def csluSnapshotPolyWorkAgent (w : WireInterface) (seed : UInt64) : PolyWorkAgent w.iface where
  toCostedPolyAgent := csluSnapshotCostedPolyAgent w seed
  maxWorkPerStep := (csluWireFactory.envelope w).maxStepWorkUnits.toNat
  workWithin := csluSnapshotCostedPolyAgent_workWithin_envelope w seed

theorem csluSnapshotCostedPolyAgent_codecWithin (w : WireInterface) (seed : UInt64) :
    PolyCodecWithin (csluSnapshotCostedPolyAgent w seed).agent
      (csluStateBounds w).maxBytes (csluStateBounds w).maxEncodeSteps
      (csluStateBounds w).maxDecodeSteps (csluStateBounds w).maxHeapBytes :=
  ⟨CsluSite, csluExactCodec w, le_rfl, le_rfl, le_rfl, le_rfl,
    (csluStateBounds w).bytesLeHeap⟩

theorem csluSnapshotCostedPolyAgent_resourceBounded (w : WireInterface) (seed : UInt64) :
    ResourceBoundedPolyAgent (csluSnapshotCostedPolyAgent w seed)
      (csluPolyResourceBudget w) :=
  ⟨csluSnapshotCostedPolyAgent_codecWithin w seed,
    csluSnapshotCostedPolyAgent_workWithin_envelope w seed⟩

theorem csluSnapshotCostedPolyAgent_memoryBitsWithin_tight (w : WireInterface) (seed : UInt64) :
    MemoryBitsWithin (csluSnapshotCostedPolyAgent w seed).agent (csluStateBitsTight w) :=
  (csluSnapshotCostedPolyAgent_resourceBounded w seed).memoryBitsWithin_tight

private theorem bind_work_ge_left {σ α β : Type} {a : CostedWith σ α} {b : α → CostedWith σ β}
    {κ : CostsOf σ} {lo n : Nat} (hWork : (CostedWith.bind a b).work κ n)
    (hLo : ∀ m, a.work κ m → lo ≤ m) : lo ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, hA, _, rfl⟩
  exact Nat.le_trans (hLo here hA) (Nat.le_add_right here later)

private theorem bind_work_ge_right {σ α β : Type} {a : CostedWith σ α} {b : α → CostedWith σ β}
    {κ : CostsOf σ} {lo n : Nat} (hWork : (CostedWith.bind a b).work κ n)
    (hLo : ∀ m, (b a.val).work κ m → lo ≤ m) : lo ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, _, hB, rfl⟩
  exact Nat.le_trans (hLo later hB) (Nat.le_add_left later here)

private theorem bind_work_ge_add {σ α β : Type} {a : CostedWith σ α} {b : α → CostedWith σ β}
    {κ : CostsOf σ} {lo1 lo2 n : Nat} (hWork : (CostedWith.bind a b).work κ n)
    (hLo1 : ∀ m, a.work κ m → lo1 ≤ m) (hLo2 : ∀ m, (b a.val).work κ m → lo2 ≤ m) :
    lo1 + lo2 ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, hA, hB, rfl⟩
  exact Nat.add_le_add (hLo1 here hA) (hLo2 later hB)

private theorem foldNatRecCosted_unit_work_ge {α : Type} :
    ∀ (rem i : Nat) (acc : α)
      (f : α → Nat → CostedWith CsluSite α) (bodyMin : Nat),
      (∀ a k m, (f a k).work (fun _ => 1) m → bodyMin ≤ m) →
      ∀ n, (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).work (fun _ => 1) n →
        rem * (1 + bodyMin) + 1 ≤ n
  | 0, _, _, _, _, _, n, hWork => by
    unfold Acorn.R2A2Cap.foldNatRecCosted at hWork
    have hEq : n = 1 :=
      (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.visit _ (fun _ => 1) n).mp hWork
    omega
  | rem + 1, i, acc, f, bodyMin, hf, n, hWork => by
    unfold Acorn.R2A2Cap.foldNatRecCosted at hWork
    rcases (CostedWith.charge_work Acorn.R2A2Cap.R2A2CapSite.visit _ (fun _ => 1) n).mp hWork with
      ⟨later, hBind, hN⟩
    have hPair := bind_work_ge_add hBind (hf acc i)
      (foldNatRecCosted_unit_work_ge rem (i + 1) _ f bodyMin hf)
    rw [hN, Nat.succ_mul]
    omega

def csluMinStepUnitWorkFor (w : WireInterface) : Nat :=
  707 + 293 * w.iface.maxActions.word.toNat

def csluMinStepUnitWork : Nat := 1000

private theorem dotWideCosted_unit_work_ge (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (n : Nat)
    (hWork : (dotWideCosted ws xs count base init64).work (fun _ => 1) n) :
    2 * count + 1 ≤ n := by
  unfold dotWideCosted Acorn.R2A2Cap.foldNatCosted at hWork
  have hF := foldNatRecCosted_unit_work_ge count 0 init64 _ 1
    (fun _ _ r hr => by
      have hrEq : r = 1 :=
        (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.readoutDot _ (fun _ => 1) r).mp hr
      omega) n hWork
  omega

theorem recForwardCosted_unit_work_ge (ops : CsluOps) (w : WireInterface)
    (rec : RecState) (obs : Array Binary32) (n : Nat)
    (hWork : (recForwardCosted ops (Config.forWire w) rec obs).work (fun _ => 1) n) :
    577 ≤ n := by
  unfold recForwardCosted Acorn.R2A2Cap.foldNatCosted at hWork
  have hMem : (Config.forWire w).memUnits = 16 := rfl
  have hFan : (Config.forWire w).sparseFanIn = 16 := rfl
  dsimp only at hWork
  rw [hMem] at hWork
  have hUnit : ∀ (acc : Array Binary32 × Array Binary32 × Array Binary32) (i m : Nat),
      (CostedWith.bind (recForwardUnitCosted ops (Config.forWire w) rec obs i)
        fun (g, v, hNext) =>
          CostedWith.op .sparseForward (acc.1.push g, acc.2.1.push v, acc.2.2.push hNext)).work
        (fun _ => 1) m → 35 ≤ m := by
    intro acc i m hm
    refine bind_work_ge_add (lo1 := 34) (lo2 := 1) hm ?_ ?_
    · intro k hk
      unfold recForwardUnitCosted Acorn.R2A2Cap.foldNatCosted at hk
      dsimp only at hk
      rw [hFan] at hk
      refine bind_work_ge_add (lo1 := 33) (lo2 := 1) hk ?_ ?_
      · intro j hj
        have hF := foldNatRecCosted_unit_work_ge 16 0 _ _ 1
          (fun _ _ r hr => by
            have hrEq : r = 1 :=
              (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.sparseForward _ (fun _ => 1) r).mp hr
            omega) j hj
        omega
      · intro j hj
        have hjEq : j = 1 :=
          (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.sparseForward _ (fun _ => 1) j).mp hj
        omega
    · intro k hk
      have hkEq : k = 1 :=
        (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.sparseForward _ (fun _ => 1) k).mp hk
      omega
  have hAll := foldNatRecCosted_unit_work_ge 16 0 _ _ 35 hUnit n hWork
  omega

theorem forwardBankCsluCosted_unit_work_ge (ops : CsluOps) (w : WireInterface)
    (state : WireState w) (obs hNext : Array Binary32) (hCfg : state.cfg = Config.forWire w)
    (n : Nat) (hWork : (forwardBankCsluCosted ops state obs hNext).work (fun _ => 1) n) :
    129 ≤ n := by
  unfold forwardBankCsluCosted Acorn.R2A2Cap.foldNatCosted at hWork
  rw [hCfg] at hWork
  have hBank : (Config.forWire w).baseCfg.bankSize = 64 := by
    unfold Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  dsimp only at hWork
  rw [hBank] at hWork
  have hRow :
      ∀ (acc : Array Binary32 × Array Binary32 × Array Binary32) (u m : Nat),
        (CostedWith.bind
          (CostedWith.ite (decide (u < 64 / 2))
            (fun _ => forwardPool0UnitCosted ops (Config.forWire w) state.sparse obs u)
            (fun _ => forwardPool1UnitCosted ops (Config.forWire w) state.sparse state.cross
              obs hNext u))
          fun (f, p, q) =>
            CostedWith.op .sparseForward (acc.1.push f, acc.2.1.push p, acc.2.2.push q)).work
          (fun _ => 1) m → 1 ≤ m := by
    intro acc u m hm
    refine bind_work_ge_right hm fun k hk => ?_
    have hkEq : k = 1 :=
      (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.sparseForward _ (fun _ => 1) k).mp hk
    omega
  have hAll := foldNatRecCosted_unit_work_ge 64 0 _ _ 1 hRow n hWork
  omega

theorem evalQValuesCsluCosted_unit_work_ge (ops : CsluOps) (w : WireInterface)
    (state : WireState w) (obs feats hNext : Array Binary32) (hCfg : state.cfg = Config.forWire w)
    (n : Nat) (hWork : (evalQValuesCsluCosted ops state obs feats hNext).work (fun _ => 1) n) :
    293 * w.iface.maxActions.word.toNat + 1 ≤ n := by
  unfold evalQValuesCsluCosted Acorn.R2A2Cap.foldNatCosted at hWork
  rw [hCfg] at hWork
  have hObs : (Config.forWire w).baseCfg.obsDim = 64 := by
    unfold Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  have hBank : (Config.forWire w).baseCfg.bankSize = 64 := by
    unfold Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  have hMem : (Config.forWire w).memUnits = 16 := rfl
  dsimp only at hWork
  rw [hObs, hBank, hMem] at hWork
  have hAct : ∀ (out : Array Binary32) (a m : Nat),
      (CostedWith.bind (dotWideCosted state.head.wLin obs 64 (a * 64)
          (Conversion.widen (admitCsluOp ops (Acorn.R2A2Cap.getB32 state.head.wBias a))))
        fun q1 =>
          CostedWith.bind (dotWideCosted state.head.wNl feats 64 (a * 64) q1) fun q2 =>
            CostedWith.bind (dotWideCosted state.memHead.wMem hNext 16 (a * 16) q2) fun q3 =>
              CostedWith.op .readoutDot
                (out.push (admitCsluOp ops (Conversion.narrow q3)))).work (fun _ => 1) m →
        292 ≤ m := by
    intro out a m hm
    have h1 : 129 + 163 ≤ m := bind_work_ge_add (lo1 := 129) (lo2 := 163) hm
      (fun k hk => dotWideCosted_unit_work_ge state.head.wLin obs 64 (a * 64) _ k hk)
      (fun k hk =>
        bind_work_ge_add (lo1 := 129) (lo2 := 34) hk
          (fun j hj => dotWideCosted_unit_work_ge state.head.wNl feats 64 (a * 64) _ j hj)
          (fun j hj =>
            bind_work_ge_add (lo1 := 33) (lo2 := 1) hj
              (fun r hr => dotWideCosted_unit_work_ge state.memHead.wMem hNext 16 (a * 16) _ r hr)
              (fun r hr => by
                have hrEq : r = 1 :=
                  (CostedWith.op_work Acorn.R2A2Cap.R2A2CapSite.readoutDot _ (fun _ => 1) r).mp hr
                omega)))
    omega
  have hAll := foldNatRecCosted_unit_work_ge w.iface.maxActions.word.toNat 0 _ _ 292 hAct n hWork
  omega

theorem csluStepCosted_unit_work_ge_for (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (hWf : WellFormedState w state) (n : Nat)
    (hWork : (csluStepCosted w state percept).work (fun _ => 1) n) :
    csluMinStepUnitWorkFor w ≤ n := by
  rw [csluStepCosted_eq, csluStepCostedWith_eq] at hWork
  refine bind_work_ge_right hWork fun m1 hm1 => ?_
  refine bind_work_ge_left hm1 fun m2 hm2 => ?_
  unfold stepCoreCsluCosted at hm2
  refine bind_work_ge_right hm2 fun m3 hm3 => ?_
  have hAdd : 577 + (129 + (293 * w.iface.maxActions.word.toNat + 1)) ≤ m3 :=
    bind_work_ge_add hm3
      (fun k hk => by
        rw [hWf.cfgEq] at hk
        exact recForwardCosted_unit_work_ge defaultCsluOps w state.mem _ k hk)
      (fun k hk =>
        bind_work_ge_add hk
          (fun j hj =>
            forwardBankCsluCosted_unit_work_ge defaultCsluOps w state _ _ hWf.cfgEq j hj)
          (fun j hj =>
            bind_work_ge_left hj fun r hr =>
              evalQValuesCsluCosted_unit_work_ge defaultCsluOps w state _ _ _ hWf.cfgEq r hr))
  unfold csluMinStepUnitWorkFor
  omega

theorem csluStepCosted_unit_work_ge (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (hWf : WellFormedState w state) (n : Nat)
    (hWork : (csluStepCosted w state percept).work (fun _ => 1) n) :
    csluMinStepUnitWork ≤ n := by
  have hFor := csluStepCosted_unit_work_ge_for w state percept hWf n hWork
  have hPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  unfold csluMinStepUnitWork csluMinStepUnitWorkFor at *
  omega

private theorem csluSnapshotCostedPolyAgent_not_workWithin_of_state (w : WireInterface)
    (seed : UInt64) (snap0 : CsluSnapshot w) {budget : Nat}
    (hLt : budget < csluMinStepUnitWork) :
    ¬ WorkWithin (csluSnapshotCostedPolyAgent w seed) budget := by
  let p0 := defaultPolyPercept w.iface
  obtain ⟨n, hWork, _⟩ :=
    ((csluSnapshotCostedPolyAgent w seed).stepCosted snap0 p0).single (fun _ => 1)
  have hRaw := (csluSnapshotStepCosted_work_iff w snap0 p0 (fun _ => 1) n).mp hWork
  have hGe := csluStepCosted_unit_work_ge w (snap0.toState w) p0
    (snap0.toState_wellFormed w) n hRaw
  exact WorkWithin.not_of_witness snap0 p0 hWork (Nat.lt_of_lt_of_le hLt hGe)

theorem csluSnapshotCostedPolyAgent_not_workWithin_of_lt (w : WireInterface) (seed : UInt64)
    {budget : Nat} (hLt : budget < csluMinStepUnitWork) :
    ¬ WorkWithin (csluSnapshotCostedPolyAgent w seed) budget :=
  csluSnapshotCostedPolyAgent_not_workWithin_of_state w seed (csluSnapshotInit w seed) hLt

theorem csluSnapshotCostedPolyAgent_codec_admitted_work_refused (w : WireInterface)
    (seed : UInt64) {budget : Nat} (hLt : budget < csluMinStepUnitWork) :
    PolyCodecWithin (csluSnapshotCostedPolyAgent w seed).agent
      (csluStateBounds w).maxBytes (csluStateBounds w).maxEncodeSteps
      (csluStateBounds w).maxDecodeSteps (csluStateBounds w).maxHeapBytes ∧
    MemoryBitsWithin (csluSnapshotCostedPolyAgent w seed).agent (csluStateBitsTight w) ∧
    ¬ WorkWithin (csluSnapshotCostedPolyAgent w seed) budget ∧
    ∀ (maxBytes maxEnc maxDec maxMem : Nat),
      ¬ ResourceBoundedPolyAgent (csluSnapshotCostedPolyAgent w seed)
        ⟨maxBytes, maxEnc, maxDec, maxMem, budget⟩ :=
  ⟨csluSnapshotCostedPolyAgent_codecWithin w seed,
    csluSnapshotCostedPolyAgent_memoryBitsWithin_tight w seed,
    csluSnapshotCostedPolyAgent_not_workWithin_of_lt w seed hLt,
    fun _ _ _ _ hRes => csluSnapshotCostedPolyAgent_not_workWithin_of_lt w seed hLt hRes.2⟩

private theorem tenDoor_path_eq (target : Fin 10)
    (actions : Nat → Kernel.Act r2a2CapTenDoorFixed) :
    ∀ t, Kernel.path (tenDoorMemberWorld target) tenDoorOrigin actions t =
      Kernel.path tenDoorRefWorld tenDoorOrigin actions t
  | 0 => rfl
  | t + 1 => by
    change ((Kernel.path (tenDoorMemberWorld target) tenDoorOrigin actions t).1 + 1,
      actions t) =
      ((Kernel.path tenDoorRefWorld tenDoorOrigin actions t).1 + 1, actions t)
    rw [tenDoor_path_eq target actions t]

private theorem tenDoor_path_time (actions : Nat → Kernel.Act r2a2CapTenDoorFixed) :
    ∀ t, (Kernel.path tenDoorRefWorld tenDoorOrigin actions t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (Kernel.path tenDoorRefWorld tenDoorOrigin actions t).1 + 1 = t + 1
    rw [tenDoor_path_time actions t]

def tenDoorBeyondCapacityOfBits (bits margin : Nat) :
    BeyondCapacity r2a2CapTenDoorClass r2a2CapTenDoorGoals 1 (bits + margin) bits margin where
  reference := tenDoorRefWorld
  origin := tenDoorOrigin
  conceals := by
    intro target actions t hUnmet
    change (if (Kernel.path (tenDoorMemberWorld target) tenDoorOrigin actions t).1 = 1 ∧
        (Kernel.path (tenDoorMemberWorld target) tenDoorOrigin actions t).2 = target
      then tenDoorHit else tenDoorQuiet) = tenDoorQuiet
    by_cases hHit : (Kernel.path (tenDoorMemberWorld target) tenDoorOrigin actions t).1 = 1 ∧
        (Kernel.path (tenDoorMemberWorld target) tenDoorOrigin actions t).2 = target
    · exfalso
      have ht : t = 1 := by
        rw [tenDoor_path_eq, tenDoor_path_time] at hHit
        exact hHit.1
      exact hUnmet t (by omega) le_rfl hHit
    · rw [ite_eq_right hHit]
  cover := 1
  covered := by
    intro actions solved hEach
    refine Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ => ?_
    obtain ⟨t₁, _, _, hT₁, hC₁⟩ := hEach c₁ h₁
    obtain ⟨t₂, _, _, hT₂, hC₂⟩ := hEach c₂ h₂
    change (Kernel.path (tenDoorMemberWorld c₁) tenDoorOrigin actions t₁).1 = 1 at hT₁
    change (Kernel.path (tenDoorMemberWorld c₁) tenDoorOrigin actions t₁).2 = c₁ at hC₁
    change (Kernel.path (tenDoorMemberWorld c₂) tenDoorOrigin actions t₂).1 = 1 at hT₂
    change (Kernel.path (tenDoorMemberWorld c₂) tenDoorOrigin actions t₂).2 = c₂ at hC₂
    rw [tenDoor_path_eq, tenDoor_path_time] at hT₁ hT₂
    rw [tenDoor_path_eq] at hC₁ hC₂
    subst hT₁; subst hT₂
    exact hC₁.symm.trans hC₂
  members := (Finset.univ : Finset (Fin 10))
  distinct := fun i _ j _ hne => by
    refine ⟨fun _ => i, 1, .inl ⟨Nat.le_refl 1, Nat.le_refl 1, fun hiff => hne ?_⟩⟩
    have hi : (r2a2CapTenDoorGoals i).satisfied
        (Kernel.path (tenDoorMemberWorld i) tenDoorOrigin (fun _ => i) 1) := ⟨rfl, rfl⟩
    exact (hiff.mp hi).2
  beyond := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one]
    calc 2 ^ (bits + margin)
        < 2 ^ (bits + margin + 1) :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      _ ≤ 10 ^ (bits + margin + 1) :=
          Nat.pow_le_pow_left (by decide) _

def csluTenDoorBeyondCapacity (margin : Nat) :
    BeyondCapacity r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
      (csluStateBitsTight r2a2CapTenDoorWire + margin)
      (csluStateBitsTight r2a2CapTenDoorWire) margin :=
  tenDoorBeyondCapacityOfBits (csluStateBitsTight r2a2CapTenDoorWire) margin

theorem csluTenDoor_resourceBoundedKernel_tight (seed : UInt64) :
    ResourceBoundedKernelAgent (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel
      ⟨csluStateBitsTight r2a2CapTenDoorWire,
        (csluWireFactory.envelope r2a2CapTenDoorWire).maxStepWorkUnits.toNat⟩ :=
  ⟨polyCodecWithin_toKernel_memoryWithin_tight
      (csluSnapshotCostedPolyAgent_codecWithin r2a2CapTenDoorWire seed),
    CostedPolyAgent.toKernel_workWithin
      (csluSnapshotCostedPolyAgent_workWithin_envelope r2a2CapTenDoorWire seed)⟩

theorem csluSnapshot_tenDoor_beyondCapacity_unsolved_tight (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (csluStateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (csluTenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (csluStateBitsTight r2a2CapTenDoorWire + margin) assignment
          (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel cycle slot :=
  beyondCapacity_unsolved_resourceBounded (csluTenDoorBeyondCapacity margin)
    (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (csluTenDoor_resourceBoundedKernel_tight seed) cycle

theorem csluSnapshot_tenDoor_beyondCapacity_solved_bound_tight (seed : UInt64)
    (margin cycle : Nat)
    (solved : Finset (Fin (csluStateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10))
    (each : ∀ assignment ∈ solved, ∀ slot,
      SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
        (csluStateBitsTight r2a2CapTenDoorWire + margin) assignment
        (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel cycle slot) :
    solved.card ≤ 2 ^ (csluStateBitsTight r2a2CapTenDoorWire) *
        1 ^ (csluStateBitsTight r2a2CapTenDoorWire + margin + 1) ∧
      2 ^ margin * solved.card < 10 ^ (csluStateBitsTight r2a2CapTenDoorWire + margin + 1) := by
  have hB := beyondCapacity_solved_bound_resourceBounded (csluTenDoorBeyondCapacity margin)
    (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (csluTenDoor_resourceBoundedKernel_tight seed) cycle solved each
  have hCard : (csluTenDoorBeyondCapacity margin).members.card = 10 := by
    change (Finset.univ : Finset (Fin 10)).card = 10
    exact Fintype.card_fin 10
  have hCov : (csluTenDoorBeyondCapacity margin).cover = 1 := rfl
  rw [hCard, hCov] at hB
  exact hB

theorem csluKernel_toKernel_loop_bisim (seed : UInt64)
    (world : Kernel.World r2a2CapTenDoorFixed) (start : world.State) :
    ∀ t : Nat,
      (Kernel.loop world (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
        start t).1 =
      (Kernel.loop world
        (wireFactoryToPolyAgent csluKernel.factory r2a2CapTenDoorWire seed
          (csluKernel_factory_legal r2a2CapTenDoorWire)).toKernel start t).1 ∧
      CsluStateEquiv r2a2CapTenDoorWire
        ((Kernel.loop world (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
          start t).2.toState r2a2CapTenDoorWire)
        (Kernel.loop world
          (wireFactoryToPolyAgent csluKernel.factory r2a2CapTenDoorWire seed
            (csluKernel_factory_legal r2a2CapTenDoorWire)).toKernel start t).2
  | 0 => by
    change start = start ∧
      CsluStateEquiv r2a2CapTenDoorWire
        ((csluSnapshotInit r2a2CapTenDoorWire seed).toState r2a2CapTenDoorWire)
        (csluKernel.factory.init r2a2CapTenDoorWire seed)
    rw [csluKernel_fields.2.1]
    exact ⟨rfl, csluSnapshotInit_equiv r2a2CapTenDoorWire seed⟩
  | t + 1 => by
    obtain ⟨hW, hEq⟩ := csluKernel_toKernel_loop_bisim seed world start t
    unfold Kernel.loop Kernel.interact
    dsimp only
    let lSnap : world.State × CsluSnapshot r2a2CapTenDoorWire := Kernel.loop world
      (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel start t
    let lRaw : world.State × WireState r2a2CapTenDoorWire := Kernel.loop world
      (wireFactoryToPolyAgent csluKernel.factory r2a2CapTenDoorWire seed
        (csluKernel_factory_legal r2a2CapTenDoorWire)).toKernel start t
    let pSnap : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lSnap.1)
    let pRaw : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lRaw.1)
    change (world.step lSnap.1 (csluSnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).1 =
      world.step lRaw.1 (csluKernel.factory.step r2a2CapTenDoorWire lRaw.2 pRaw).1) ∧
      CsluStateEquiv r2a2CapTenDoorWire
        ((csluSnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).2.toState r2a2CapTenDoorWire)
        (csluKernel.factory.step r2a2CapTenDoorWire lRaw.2 pRaw).2
    have hW' : lSnap.1 = lRaw.1 := hW
    have hP' : pSnap = pRaw := by dsimp only [pSnap, pRaw]; rw [hW']
    have hEq' : CsluStateEquiv r2a2CapTenDoorWire
        (lSnap.2.toState r2a2CapTenDoorWire) lRaw.2 := hEq
    rw [csluKernel_factory_step_eq_wire, hW', hP']
    have hStep := csluSnapshotStep_equiv r2a2CapTenDoorWire lSnap.2 lRaw.2 pRaw hEq'
    exact ⟨congrArg (world.step lRaw.1) hStep.1, hStep.2⟩

theorem csluKernel_tenDoor_beyondCapacity_unsolved_tight (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (csluStateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (csluTenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (csluStateBitsTight r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent csluKernel.factory r2a2CapTenDoorWire seed
            (csluKernel_factory_legal r2a2CapTenDoorWire)).toKernel cycle slot := by
  obtain ⟨assignment, hMem, hNot⟩ :=
    csluSnapshot_tenDoor_beyondCapacity_unsolved_tight seed margin cycle
  refine ⟨assignment, hMem, fun hRaw => hNot fun slot => ?_⟩
  have hS := hRaw slot
  rcases hS with ⟨step, hLo, hHi, hGoal⟩
  let bits := csluStateBitsTight r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent csluKernel.factory r2a2CapTenDoorWire seed
          (csluKernel_factory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 :=
    (csluKernel_toKernel_loop_bisim seed camp st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 = slot ∧ _
  rw [hStateEq]
  exact hGoal

def r2a2CapStateBitsTight (w : WireInterface) : Nat :=
  8 * (r2a2CapStateBounds w).maxBytes

theorem r2a2CapStateBitsTight_eq (w : WireInterface) :
    r2a2CapStateBitsTight w = 8 * (6835 + 2064 * w.iface.maxActions.word.toNat) := by
  unfold r2a2CapStateBitsTight
  rw [r2a2CapStateBounds_maxBytes_eq w]

theorem r2a2CapSnapshotCostedPolyAgent_memoryBitsWithin_tight (w : WireInterface) (seed : UInt64) :
    MemoryBitsWithin (r2a2CapSnapshotCostedPolyAgent w seed).agent (r2a2CapStateBitsTight w) :=
  (r2a2CapSnapshotCostedPolyAgent_resourceBounded w seed).memoryBitsWithin_tight

def r2a2CapTenDoorBeyondCapacityTight (margin : Nat) :
    BeyondCapacity r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
      (r2a2CapStateBitsTight r2a2CapTenDoorWire + margin)
      (r2a2CapStateBitsTight r2a2CapTenDoorWire) margin :=
  tenDoorBeyondCapacityOfBits (r2a2CapStateBitsTight r2a2CapTenDoorWire) margin

theorem r2a2CapTenDoor_resourceBoundedKernel_tight (seed : UInt64) :
    ResourceBoundedKernelAgent (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel
      ⟨r2a2CapStateBitsTight r2a2CapTenDoorWire,
        (Acorn.R2A2Cap.r2a2CapWireFactory.envelope r2a2CapTenDoorWire).maxStepWorkUnits.toNat⟩ :=
  ⟨polyCodecWithin_toKernel_memoryWithin_tight
      (r2a2CapSnapshotCostedPolyAgent_codecWithin r2a2CapTenDoorWire seed),
    CostedPolyAgent.toKernel_workWithin
      (r2a2CapSnapshotCostedPolyAgent_workWithin_envelope r2a2CapTenDoorWire seed)⟩

theorem r2a2CapKernel_tenDoor_beyondCapacity_unsolved_tight (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (r2a2CapStateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (r2a2CapTenDoorBeyondCapacityTight margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (r2a2CapStateBitsTight r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent Acorn.R2A2Cap.r2a2CapKernel.factory r2a2CapTenDoorWire seed
            (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel cycle slot := by
  obtain ⟨assignment, hMem, hNot⟩ :=
    beyondCapacity_unsolved_resourceBounded (r2a2CapTenDoorBeyondCapacityTight margin)
      (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
      (r2a2CapTenDoor_resourceBoundedKernel_tight seed) cycle
  refine ⟨assignment, hMem, fun hRaw => hNot fun slot => ?_⟩
  have hS := hRaw slot
  rcases hS with ⟨step, hLo, hHi, hGoal⟩
  let bits := r2a2CapStateBitsTight r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent Acorn.R2A2Cap.r2a2CapKernel.factory r2a2CapTenDoorWire seed
          (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 :=
    (r2a2CapKernel_toKernel_loop_bisim seed camp st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 =
      slot ∧
    (r2a2CapTenDoorGoals (assignment (Kernel.loop camp
      (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
        st0 tm).1.1)).satisfied
      (Kernel.loop camp
        (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.2.1
  rw [hStateEq]
  exact hGoal

def csluGreedySeed : UInt64 := 0

theorem csluGreedySeed_not_explore (w : WireInterface) :
    (Rng.advance 4 (Rng.Xoshiro256.seed (csluGreedySeed ^^^ 0x9e3779b97f4a7c15))).nextF64.1.less
      (Conversion.widen (Acorn.R2A2Cap.admitOp Acorn.R2A2Cap.defaultR2A2CapOps
        (Acorn.R2A2Cap.Config.forWire w).epsilon)) = false := by
  rw [cfgForWire_epsilon w]
  have hAdEps :
      Acorn.R2A2Cap.admitOp Acorn.R2A2Cap.defaultR2A2CapOps Acorn.R2A2Cap.defaultEpsilon =
        AcornVerif.V2.AgentV2Frame2.defaultInitialEpsilon32 := by
    unfold Acorn.R2A2Cap.admitOp Acorn.R2A2Cap.defaultR2A2CapOps
      AcornVerif.V2.AgentV2Frame2.defaultInitialEpsilon32
    decide
  rw [hAdEps]
  exact csluSeed0_noExplore2

private theorem r2a2CapEmptyPercept_empty_obs (w : WireInterface) (rew : Binary32) :
    (r2a2CapEmptyPercept w rew).obs.tokens = [] ∧
      ∀ i : Fin w.iface.maxScalars, (r2a2CapEmptyPercept w rew).obs.scalarMask.get i = false :=
  ⟨rfl, fun i => by simp [r2a2CapEmptyPercept, Vector.get]⟩

theorem csluWireFactory_twoStep_reward_adapts (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    let s0 := csluWireFactory.init w csluGreedySeed
    let s1 := (csluWireFactory.step w s0 (r2a2CapEmptyPercept w .zero)).2
    let s2Pos := (csluWireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one)).2
    let s2Neg := (csluWireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one.negate)).2
    (csluWireFactory.step w s2Pos (r2a2CapEmptyPercept w .zero)).1 ≠
      (csluWireFactory.step w s2Neg (r2a2CapEmptyPercept w .zero)).1 := by
  dsimp only
  let p0 := r2a2CapEmptyPercept w .zero
  let pPos := r2a2CapEmptyPercept w Binary32.one
  let pNeg := r2a2CapEmptyPercept w Binary32.one.negate
  let r0 := csluWireFactory.init w csluGreedySeed
  let step0 := csluWireFactory.step w r0 p0
  have hSepPos := cslu_probe2_sep w csluGreedySeed p0 pPos true
    (r2a2CapEmptyPercept_empty_obs w .zero).1 (r2a2CapEmptyPercept_empty_obs w .zero).2
    (r2a2CapEmptyPercept_empty_obs w Binary32.one).1
    (r2a2CapEmptyPercept_empty_obs w Binary32.one).2 rfl
  have hSepNeg := cslu_probe2_sep w csluGreedySeed p0 pNeg false
    (r2a2CapEmptyPercept_empty_obs w .zero).1 (r2a2CapEmptyPercept_empty_obs w .zero).2
    (r2a2CapEmptyPercept_empty_obs w Binary32.one.negate).1
    (r2a2CapEmptyPercept_empty_obs w Binary32.one.negate).2 rfl
  dsimp only at hSepPos hSepNeg
  have hPosVal : numerical32 r2a2BiasPos1Const = 1 / 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16
    norm_num
  have hNegVal : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16)
    norm_num
  have hZeroVal : numerical32 Binary32.zero = 0 :=
    AcornVerif.Intent.CsluImplementation.Internal.zero32_val
  have hActPos :
      (csluWireFactory.step w (csluWireFactory.step w step0.2 pPos).2 p0).1 = step0.1 := by
    rw [hSepPos.2.2.2.2.2.2]
    have hQA0 := hSepPos.2.2.2.2.2.1 step0.1
    rw [hSepPos.2.2.2.1] at hQA0
    simp only [↓reduceIte, hPosVal] at hQA0
    have hE0 := abs_le.mp hQA0.2
    have hExOth : ∃ b : Fin w.iface.maxActions.word.toNat, b ≠ step0.1 := by
      by_cases h0 : step0.1.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by
          have h1 : (1 : Nat) = step0.1.val := congrArg Fin.val h
          omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 (congrArg Fin.val h).symm⟩
    obtain ⟨b0, hb0Ne⟩ := hExOth
    have hQB0 := hSepPos.2.2.2.2.2.1 b0
    rw [hSepPos.2.2.2.2.1 b0 hb0Ne, hZeroVal, sub_zero] at hQB0
    have hEB0 := abs_le.mp hQB0.2
    have hS0 := b32_sep_of_numerical w hQB0.1 hQA0.1
      (hQB0.2.trans (by norm_num)) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    refine selectActionRaw_picks_unique_argmax w (Acorn.R2A2Cap.Config.forWire w) _ p0.available
      step0.1 _ (csluGreedySeed_not_explore w) (ActionMask.all_legal step0.1) hS0.2.2.2.1 hS0.2.2.1
      fun b _ hbNe => ?_
    have hQB := hSepPos.2.2.2.2.2.1 b
    rw [hSepPos.2.2.2.2.1 b hbNe, hZeroVal, sub_zero] at hQB
    have hEB := abs_le.mp hQB.2
    have hS := b32_sep_of_numerical w hQB.1 hQA0.1
      (hQB.2.trans (by norm_num)) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    exact ⟨hS.1, hS.2.1, hS.2.2.2.2⟩
  have hActNeg :
      (csluWireFactory.step w (csluWireFactory.step w step0.2 pNeg).2 p0).1 ≠ step0.1 := by
    rw [hSepNeg.2.2.2.2.2.2]
    have hQA0 := hSepNeg.2.2.2.2.2.1 step0.1
    rw [hSepNeg.2.2.2.1] at hQA0
    simp only [Bool.false_eq_true, ↓reduceIte, hNegVal] at hQA0
    have hE0 := abs_le.mp hQA0.2
    refine selectActionRaw_picks_not_worst_gen w _ step0.1 _ hTwo (csluGreedySeed_not_explore w)
      ?_ ?_
    · intro a
      by_cases ha : a = step0.1
      · subst ha
        exact ⟨hQA0.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · have hQA := hSepNeg.2.2.2.2.2.1 a
        rw [hSepNeg.2.2.2.2.1 a ha, hZeroVal, sub_zero] at hQA
        exact ⟨hQA.1, hQA.2.trans (by norm_num)⟩
    · intro a haNe
      have hQA := hSepNeg.2.2.2.2.2.1 a
      rw [hSepNeg.2.2.2.2.1 a haNe, hZeroVal, sub_zero] at hQA
      have hEA := abs_le.mp hQA.2
      linarith
  rw [hActPos]
  exact fun hEq => hActNeg hEq.symm

theorem csluSnapshotCostedPolyAgent_twoStepRewardAdaptScore (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    twoStepRewardAdaptScore w (csluSnapshotCostedPolyAgent w csluGreedySeed).agent = 1 := by
  have hEq0 := csluSnapshotInit_equiv w csluGreedySeed
  have hEq1 := csluSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq0
  have hEq2Pos := csluSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w Binary32.one) hEq1.2
  have hEq2Neg := csluSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w Binary32.one.negate) hEq1.2
  have hEq3Pos := csluSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq2Pos.2
  have hEq3Neg := csluSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq2Neg.2
  have hNeRaw := csluWireFactory_twoStep_reward_adapts w hTwo
  unfold twoStepRewardAdaptScore
  dsimp only [csluSnapshotCostedPolyAgent, csluSnapshotPolyAgent]
  rw [hEq3Pos.1, hEq3Neg.1]
  simp only [hNeRaw, ↓reduceIte]

def csluWorkClass (w : WireInterface) (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    CostedPolyClass w.iface where
  Code := Option Bool
  decode
    | none => csluSnapshotCostedPolyAgent w csluGreedySeed
    | some choice => constChoiceWorkAgent hTwo choice

theorem csluWorkClass_tight_inhabited (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) (choice : Bool)
    {tightWork : Nat} (hTightLo : 1 ≤ tightWork) :
    WithinCostedPolyClass (csluWorkClass w hTwo)
      ⟨(csluStateBounds w).maxBytes, (csluStateBounds w).maxEncodeSteps,
        (csluStateBounds w).maxDecodeSteps, (csluStateBounds w).maxHeapBytes, tightWork⟩
      (constChoiceWorkAgent hTwo choice) := by
  have hBytes : 1 ≤ (csluStateBounds w).maxBytes := by
    rw [csluStateBounds_maxBytes_eq w]
    omega
  have hEnc : 1 ≤ (csluStateBounds w).maxEncodeSteps :=
    Nat.le_trans hBytes (csluStateBounds w).encodeNonTrivial
  have hDec : 1 ≤ (csluStateBounds w).maxDecodeSteps :=
    Nat.le_trans hBytes (csluStateBounds w).decodeNonTrivial
  have hBase : ResourceBoundedPolyAgent (constChoiceWorkAgent hTwo choice) ⟨0, 1, 1, 0, 1⟩ := by
    refine ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
    intro _ percept
    exact CostedWith.op_within () _ (fun _ => 1)
  refine ⟨hBase.mono ⟨Nat.zero_le _, hEnc, hDec, Nat.zero_le _, hTightLo⟩, some choice, rfl⟩

theorem cslu_workOnly_classResourceGap (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {tightWork : Nat} (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < csluMinStepUnitWork) :
    (∃ bounded, WithinCostedPolyClass (csluWorkClass w hTwo)
      ⟨(csluStateBounds w).maxBytes, (csluStateBounds w).maxEncodeSteps,
        (csluStateBounds w).maxDecodeSteps, (csluStateBounds w).maxHeapBytes, tightWork⟩
      bounded) ∧
    ClassResourceGap (csluWorkClass w hTwo) (twoStepRewardAdaptScore w)
      ⟨(csluStateBounds w).maxBytes, (csluStateBounds w).maxEncodeSteps,
        (csluStateBounds w).maxDecodeSteps, (csluStateBounds w).maxHeapBytes, tightWork⟩
      (csluPolyResourceBudget w) := by
  have hLooseGe : tightWork ≤ (csluWireFactory.envelope w).maxStepWorkUnits.toNat := by
    rw [csluWireFactory_envelope_maxStepWorkUnits_eq w]
    unfold csluWireStepUnitWorkBound csluMinStepUnitWork at *
    omega
  refine ⟨⟨constChoiceWorkAgent hTwo false,
      csluWorkClass_tight_inhabited w hTwo false hTightPos⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hLooseGe⟩,
    csluSnapshotCostedPolyAgent w csluGreedySeed,
    ⟨csluSnapshotCostedPolyAgent_resourceBounded w csluGreedySeed, none, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [csluSnapshotCostedPolyAgent_twoStepRewardAdaptScore w hTwo]
  cases code with
  | none =>
    rw [← hEq] at hRes
    exact False.elim (csluSnapshotCostedPolyAgent_not_workWithin_of_lt w csluGreedySeed
      hTightHi hRes.2)
  | some choice =>
    rw [← hEq]
    change twoStepRewardAdaptScore w (constChoiceWorkAgent hTwo choice).agent < 1
    unfold twoStepRewardAdaptScore constChoiceWorkAgent
    simp

theorem cslu_workOnly_workDependent (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {tightWork : Nat} (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < csluMinStepUnitWork) :
    (∃ bounded, WithinCostedPolyClass (csluWorkClass w hTwo)
      ⟨(csluStateBounds w).maxBytes, (csluStateBounds w).maxEncodeSteps,
        (csluStateBounds w).maxDecodeSteps, (csluStateBounds w).maxHeapBytes, tightWork⟩
      bounded) ∧
    ∃ target : ℕ, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent w.iface,
        WithinCostedPolyClass (csluWorkClass w hTwo)
          ⟨(csluStateBounds w).maxBytes, (csluStateBounds w).maxEncodeSteps,
            (csluStateBounds w).maxDecodeSteps, (csluStateBounds w).maxHeapBytes, work⟩
          costed →
        twoStepRewardAdaptScore w costed.agent < target)
      tightWork (csluWireFactory.envelope w).maxStepWorkUnits.toNat :=
  let hGap := cslu_workOnly_classResourceGap w hTwo hTightPos hTightHi
  ⟨hGap.1, hGap.2.workDependent Nat.lt_irrefl⟩

private theorem wireFactoryPolyAgent_loop_eq_toPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (wireFactoryPolyAgent factory w seed) start t).1 =
        (PolyKernel.loop world (wireFactoryToPolyAgent factory w seed hLegal) start t).1 ∧
      (PolyKernel.loop world (wireFactoryPolyAgent factory w seed) start t).2 =
        (PolyKernel.loop world (wireFactoryToPolyAgent factory w seed hLegal) start t).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hW, hM⟩ := wireFactoryPolyAgent_loop_eq_toPolyAgent factory w seed hLegal world start t
    let s1 : world.State := (PolyKernel.loop world (wireFactoryPolyAgent factory w seed) start t).1
    let m1 : AgentState w := (PolyKernel.loop world (wireFactoryPolyAgent factory w seed) start t).2
    let s2 : world.State :=
      (PolyKernel.loop world (wireFactoryToPolyAgent factory w seed hLegal) start t).1
    let m2 : AgentState w :=
      (PolyKernel.loop world (wireFactoryToPolyAgent factory w seed hLegal) start t).2
    have hAct1 : (wireFactoryPolyAgent factory w seed).act m1 (world.percept s1) =
        factory.step w m1 (world.percept s1) :=
      wireFactoryPolyAgent_act_eq factory w seed hLegal m1 (world.percept s1)
    have hAct2 : (wireFactoryToPolyAgent factory w seed hLegal).act m2 (world.percept s2) =
        factory.step w m2 (world.percept s2) :=
      wireFactoryToPolyAgent_act factory w seed hLegal m2 (world.percept s2)
    have hW' : s1 = s2 := hW
    have hM' : m1 = m2 := hM
    change world.step s1 ((wireFactoryPolyAgent factory w seed).act m1 (world.percept s1)).1 =
        world.step s2 ((wireFactoryToPolyAgent factory w seed hLegal).act m2 (world.percept s2)).1 ∧
      ((wireFactoryPolyAgent factory w seed).act m1 (world.percept s1)).2 =
        ((wireFactoryToPolyAgent factory w seed hLegal).act m2 (world.percept s2)).2
    rw [hAct1, hAct2, hW', hM']
    exact ⟨rfl, rfl⟩

private theorem wireFactoryPolyAgent_actionAt_eq_toPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (world : PolyWorld w.iface) (start : world.State) (t : Nat) :
    PolyKernel.actionAt world (wireFactoryPolyAgent factory w seed) start t =
      PolyKernel.actionAt world (wireFactoryToPolyAgent factory w seed hLegal) start t := by
  obtain ⟨hW, hM⟩ := wireFactoryPolyAgent_loop_eq_toPolyAgent factory w seed hLegal world start t
  let s1 : world.State := (PolyKernel.loop world (wireFactoryPolyAgent factory w seed) start t).1
  let m1 : AgentState w := (PolyKernel.loop world (wireFactoryPolyAgent factory w seed) start t).2
  let s2 : world.State :=
    (PolyKernel.loop world (wireFactoryToPolyAgent factory w seed hLegal) start t).1
  let m2 : AgentState w :=
    (PolyKernel.loop world (wireFactoryToPolyAgent factory w seed hLegal) start t).2
  have hAct1 : (wireFactoryPolyAgent factory w seed).act m1 (world.percept s1) =
      factory.step w m1 (world.percept s1) :=
    wireFactoryPolyAgent_act_eq factory w seed hLegal m1 (world.percept s1)
  have hAct2 : (wireFactoryToPolyAgent factory w seed hLegal).act m2 (world.percept s2) =
      factory.step w m2 (world.percept s2) :=
    wireFactoryToPolyAgent_act factory w seed hLegal m2 (world.percept s2)
  have hW' : s1 = s2 := hW
  have hM' : m1 = m2 := hM
  change ((wireFactoryPolyAgent factory w seed).act m1 (world.percept s1)).1 =
    ((wireFactoryToPolyAgent factory w seed hLegal).act m2 (world.percept s2)).1
  rw [hAct1, hAct2, hW', hM']

private theorem wireFactoryToPolyAgent_congr_factory {AgentState : WireInterface → Type}
    {f1 f2 : PolyWireFactory AgentState} (hEq : f1 = f2) (w : WireInterface) (seed : UInt64)
    (hL1 : ∀ m p, PolyAction.Legal p.available (f1.step w m p).1)
    (hL2 : ∀ m p, PolyAction.Legal p.available (f2.step w m p).1) :
    wireFactoryToPolyAgent f1 w seed hL1 = wireFactoryToPolyAgent f2 w seed hL2 := by
  subst hEq
  rfl

theorem csluSnapshotCostedPolyAgent_loop_eq_v2WireFactory (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) (t : Nat) :
    (PolyKernel.loop world (csluSnapshotCostedPolyAgent w seed).agent start t).1 =
      (PolyKernel.loop world
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
          (v2WireFactory_legal w)) start t).1 ∧
    PolyKernel.actionAt world (csluSnapshotCostedPolyAgent w seed).agent start t =
      PolyKernel.actionAt world
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
          (v2WireFactory_legal w)) start t := by
  have hSnap := csluSnapshotCostedPolyAgent_loop_eq w seed world start t
  have hV2 := v2WireFactory_polyKernel_equiv_cslu w world seed start t
  have hCsluPoly := (wireFactoryPolyAgent_loop_eq_toPolyAgent csluWireFactory w seed
    (csluWireFactory_legal w) world start t).1
  have hV2Poly := (wireFactoryPolyAgent_loop_eq_toPolyAgent Acorn.V2.Agent.v2WireFactory w seed
    (v2WireFactory_legal w) world start t).1
  have hCsluAct := wireFactoryPolyAgent_actionAt_eq_toPolyAgent csluWireFactory w seed
    (csluWireFactory_legal w) world start t
  have hV2Act := wireFactoryPolyAgent_actionAt_eq_toPolyAgent Acorn.V2.Agent.v2WireFactory w seed
    (v2WireFactory_legal w) world start t
  have hKernelCslu :
      wireFactoryToPolyAgent csluKernel.factory w seed (csluKernel_factory_legal w) =
        wireFactoryToPolyAgent csluWireFactory w seed (csluWireFactory_legal w) :=
    wireFactoryToPolyAgent_congr_factory csluKernel_fields.2.1 w seed _ _
  rw [hKernelCslu] at hSnap
  refine ⟨?_, ?_⟩
  · calc
      (PolyKernel.loop world (csluSnapshotCostedPolyAgent w seed).agent start t).1
          = (PolyKernel.loop world
              (wireFactoryToPolyAgent csluWireFactory w seed
                (csluWireFactory_legal w)) start t).1 := hSnap.1
      _ = (PolyKernel.loop world (wireFactoryPolyAgent csluWireFactory w seed) start t).1 :=
            hCsluPoly.symm
      _ = (PolyKernel.loop world
            (wireFactoryPolyAgent Acorn.V2.Agent.v2WireFactory w seed) start t).1 := hV2.1.symm
      _ = (PolyKernel.loop world
            (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
              (v2WireFactory_legal w)) start t).1 := hV2Poly
  · calc
      PolyKernel.actionAt world (csluSnapshotCostedPolyAgent w seed).agent start t
          = PolyKernel.actionAt world
              (wireFactoryToPolyAgent csluWireFactory w seed
                (csluWireFactory_legal w)) start t := hSnap.2
      _ = PolyKernel.actionAt world (wireFactoryPolyAgent csluWireFactory w seed) start t :=
            hCsluAct.symm
      _ = PolyKernel.actionAt world
            (wireFactoryPolyAgent Acorn.V2.Agent.v2WireFactory w seed) start t := hV2.2.2.symm
      _ = PolyKernel.actionAt world
            (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory w seed
              (v2WireFactory_legal w)) start t := hV2Act

private theorem runRawTrace_eq_runFactoryTrace (w : WireInterface) :
    ∀ (ps : List (PolyPercept w.iface)) (s : WireState w),
      (runRawTrace w s ps).1 = (runFactoryTrace csluWireFactory w s ps).1
  | [], _ => rfl
  | p :: ps, s => by
    unfold runRawTrace runFactoryTrace
    exact congrArg (List.cons (csluWireFactory.step w s p).1)
      (runRawTrace_eq_runFactoryTrace w ps (csluWireFactory.step w s p).2)

theorem csluSnapshotCostedPolyAgent_trace_eq_v2WireFactory (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) :
    (runCheckpointedTrace w (csluSnapshotInit w seed) ps).1 =
      (runFactoryTrace Acorn.V2.Agent.v2WireFactory w
        (Acorn.V2.Agent.v2WireFactory.init w seed) ps).1 := by
  calc
    (runCheckpointedTrace w (csluSnapshotInit w seed) ps).1
        = (runRawTrace w (csluWireFactory.init w seed) ps).1 :=
          (cslu_checkpoint_resume_trace_eq w seed ps).1
    _ = (runFactoryTrace csluWireFactory w (csluWireFactory.init w seed) ps).1 :=
          runRawTrace_eq_runFactoryTrace w ps (csluWireFactory.init w seed)
    _ = (runFactoryTrace Acorn.V2.Agent.v2WireFactory w
          (Acorn.V2.Agent.v2WireFactory.init w seed) ps).1 :=
          (v2WireFactory_trace_eq_cslu w seed ps).symm

theorem v2WireFactory_twoStep_reward_adapts_via_cslu (w : WireInterface)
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
  have hTrPos := v2WireFactory_trace_eq_cslu w csluGreedySeed [p0, pPos, p0]
  have hTrNeg := v2WireFactory_trace_eq_cslu w csluGreedySeed [p0, pNeg, p0]
  unfold runFactoryTrace at hTrPos hTrNeg
  dsimp only at hTrPos hTrNeg
  have hPosEq :
      (Acorn.V2.Agent.v2WireFactory.step w
        (Acorn.V2.Agent.v2WireFactory.step w
          (Acorn.V2.Agent.v2WireFactory.step w
            (Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 =
      (csluWireFactory.step w
        (csluWireFactory.step w
          (csluWireFactory.step w (csluWireFactory.init w csluGreedySeed) p0).2 pPos).2 p0).1 := by
    have h2 := List.cons.inj hTrPos
    have h1 := List.cons.inj h2.2
    exact (List.cons.inj h1.2).1
  have hNegEq :
      (Acorn.V2.Agent.v2WireFactory.step w
        (Acorn.V2.Agent.v2WireFactory.step w
          (Acorn.V2.Agent.v2WireFactory.step w
            (Acorn.V2.Agent.v2WireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 =
      (csluWireFactory.step w
        (csluWireFactory.step w
          (csluWireFactory.step w (csluWireFactory.init w csluGreedySeed) p0).2 pNeg).2 p0).1 := by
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
    exact csluWireFactory_twoStep_reward_adapts w hTwo
  refine ⟨hNe, ?_⟩
  unfold twoStepRewardAdaptScore
  simp only [wireFactoryToPolyAgent_initial, wireFactoryToPolyAgent_act]
  exact ite_eq_right hNe

private theorem kernel_loop_toKernel_eq_polyLoop {fixed : Features.Interface}
    (world : Kernel.World fixed) (agent : PolyAgent (PolyInterface.ofFixed fixed))
    (start : world.State) :
    ∀ t : Nat,
      (Kernel.loop world agent.toKernel start t).1 =
        (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).1 ∧
      (Kernel.loop world agent.toKernel start t).2 =
        (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hW, hM⟩ := kernel_loop_toKernel_eq_polyLoop world agent start t
    change world.step (Kernel.loop world agent.toKernel start t).1
          (agent.act (Kernel.loop world agent.toKernel start t).2
            (PolyPercept.ofFixed (world.percept (Kernel.loop world agent.toKernel start t).1))).1 =
        world.step (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).1
          (agent.act (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).2
            (PolyPercept.ofFixed
              (world.percept (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).1))).1 ∧
      (agent.act (Kernel.loop world agent.toKernel start t).2
        (PolyPercept.ofFixed (world.percept (Kernel.loop world agent.toKernel start t).1))).2 =
      (agent.act (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).2
        (PolyPercept.ofFixed
          (world.percept (PolyKernel.loop (PolyWorld.ofKernel world) agent start t).1))).2
    rw [hW, hM]
    exact ⟨rfl, rfl⟩

theorem v2WireFactory_tenDoor_beyondCapacity_unsolved_at_csluTightBits
    (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (csluStateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (csluTenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (csluStateBitsTight r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
            (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel cycle slot := by
  obtain ⟨assignment, hMem, hNot⟩ :=
    csluSnapshot_tenDoor_beyondCapacity_unsolved_tight seed margin cycle
  refine ⟨assignment, hMem, fun hRaw => hNot fun slot => ?_⟩
  have hS := hRaw slot
  rcases hS with ⟨step, hLo, hHi, hGoal⟩
  let bits := csluStateBitsTight r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 := by
    rw [(kernel_loop_toKernel_eq_polyLoop camp
        (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent st0 tm).1,
      (kernel_loop_toKernel_eq_polyLoop camp
        (wireFactoryToPolyAgent Acorn.V2.Agent.v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)) st0 tm).1]
    exact (csluSnapshotCostedPolyAgent_loop_eq_v2WireFactory r2a2CapTenDoorWire seed
      (PolyWorld.ofKernel camp) st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 = slot ∧
    (r2a2CapTenDoorGoals (assignment (Kernel.loop camp
      (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1)).satisfied
      (Kernel.loop camp
        (csluSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.2.1
  rw [hStateEq]
  exact hGoal

end AcornVerif.CsluPolyWork
