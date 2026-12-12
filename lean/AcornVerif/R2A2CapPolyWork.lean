module

public import AcornContractsVerif.OnceOnly
public import AcornContractsVerif.PolyWork
public import AcornVerif.R2A2CapContracts
public import AcornVerif.Intent.R2A2CapImplBeta
public import AcornVerif.PortableActivationError
public import AcornContractsVerif.CurrentOperations
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace AcornVerif.R2A2CapPolyWork

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Features Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.PolyWork
open AcornVerif.Targets.TrackBRung
open AcornVerif.R2A2CapContracts
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding AcornVerif.CurrentOperations AcornVerif.PortableActivationError
open AcornVerif.Intent.R2A2CapImplementation
open AcornVerif.Intent.R2A2CapImplementation.Internal
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (unpack pack)

theorem r2a2CapKernel_factory_legal (w : WireInterface) :
    ∀ (state : WireState w) (percept : PolyPercept w.iface),
      PolyAction.Legal percept.available (r2a2CapKernel.factory.step w state percept).1 := by
  rw [r2a2CapKernel_fields.2.1]
  exact r2a2CapWireFactory_legal w

private theorem r2a2CapKernel_factory_step_eq (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    r2a2CapKernel.factory.step w state percept = r2a2CapStep w state percept := by
  rw [r2a2CapKernel_fields.2.1, r2a2CapWireFactory_step_eq]

private theorem r2a2CapKernel_factory_step_eq_wire (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    r2a2CapKernel.factory.step w state percept = r2a2CapWireFactory.step w state percept := by
  rw [r2a2CapKernel_fields.2.1]

def r2a2CapStateBounds (w : WireInterface) : CodecResourceBounds :=
  (r2a2CapStateFormat_boundedExact w).bounds

def r2a2CapExactCodec (w : WireInterface) : ExactCodec (R2A2CapSnapshot w) R2A2CapSite where
  format := r2a2CapStateFormat w
  exact := (r2a2CapStateFormat_boundedExact w).exact
  budget :=
    { maxBytes := (r2a2CapStateBounds w).maxBytes
      encodeWorkBound := (r2a2CapStateBounds w).maxEncodeSteps
      decodeWorkBound := (r2a2CapStateBounds w).maxDecodeSteps
      memoryBoundBytes := (r2a2CapStateBounds w).maxHeapBytes }
  encodedBounded := (r2a2CapStateFormat_boundedExact w).encodedBounded
  encodeCosted v :=
    repeatCharge (r2a2CapStateBounds w).maxEncodeSteps R2A2CapSite.visit
      (CostedWith.pure ((r2a2CapStateFormat w).encode v))
  decodeCosted bytes :=
    repeatCharge (r2a2CapStateBounds w).maxDecodeSteps R2A2CapSite.visit
      (CostedWith.pure ((r2a2CapStateFormat w).decode bytes))
  encodeMatches _ :=
    (repeatCharge_val _ R2A2CapSite.visit _).trans (CostedWith.pure_val _)
  decodeMatches _ :=
    (repeatCharge_val _ R2A2CapSite.visit _).trans (CostedWith.pure_val _)
  encodeWork κ := (r2a2CapStateBounds w).maxEncodeSteps * κ .visit
  decodeWork κ := (r2a2CapStateBounds w).maxDecodeSteps * κ .visit
  encodeWithin κ _ := by
    simpa [Nat.add_zero] using
      repeatCharge_within (r2a2CapStateBounds w).maxEncodeSteps R2A2CapSite.visit
        (CostedWith.pure_within _ κ)
  decodeWithin κ _ := by
    simpa [Nat.add_zero] using
      repeatCharge_within (r2a2CapStateBounds w).maxDecodeSteps R2A2CapSite.visit
        (CostedWith.pure_within _ κ)
  encodeUnitBound := Nat.le_of_eq (Nat.mul_one _)
  decodeUnitBound := Nat.le_of_eq (Nat.mul_one _)

def r2a2CapPolyResourceBudget (w : WireInterface) : PolyResourceBudget where
  maxBytes := (r2a2CapStateBounds w).maxBytes
  maxEncodeWork := (r2a2CapStateBounds w).maxEncodeSteps
  maxDecodeWork := (r2a2CapStateBounds w).maxDecodeSteps
  maxMemoryBytes := (r2a2CapStateBounds w).maxHeapBytes
  maxWorkPerStep := (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat

def r2a2CapStateBits (w : WireInterface) : Nat :=
  8 * ((r2a2CapStateBounds w).maxBytes + 1)

theorem r2a2CapStateBounds_maxBytes_eq (w : WireInterface) :
    (r2a2CapStateBounds w).maxBytes = 6835 + 2064 * w.iface.maxActions.word.toNat := by
  unfold r2a2CapStateBounds
  exact r2a2CapStateFormat_maxBytes_eq w

theorem r2a2CapStateBits_eq (w : WireInterface) :
    r2a2CapStateBits w = 8 * (6836 + 2064 * w.iface.maxActions.word.toNat) := by
  unfold r2a2CapStateBits
  rw [r2a2CapStateBounds_maxBytes_eq w]
  omega

def r2a2CapWfStepCosted (w : WireInterface)
    (s : { st : WireState w // WellFormedState w st }) (p : PolyPercept w.iface) :
    CostedWith R2A2CapSite (PolyAction w.iface × { st : WireState w // WellFormedState w st }) :=
  CostedWith.bind (r2a2CapStepCosted w s.val p) fun _ =>
    let out := r2a2CapStep w s.val p
    CostedWith.pure (out.1, ⟨out.2, r2a2CapStep_preserves_wellFormed w s.val p s.property⟩)

theorem r2a2CapWfStepCosted_work_iff (w : WireInterface)
    (s : { st : WireState w // WellFormedState w st }) (p : PolyPercept w.iface)
    (κ : CostsOf R2A2CapSite) (n : Nat) :
    (r2a2CapWfStepCosted w s p).work κ n ↔ (r2a2CapStepCosted w s.val p).work κ n := by
  unfold r2a2CapWfStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hZ : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    subst hZ
    simpa only [Nat.add_zero] using hHere
  · intro hWork
    exact ⟨n, 0, hWork, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

theorem r2a2CapWfStepCosted_val_eq_stepCosted (w : WireInterface)
    (s : { st : WireState w // WellFormedState w st }) (p : PolyPercept w.iface) :
    (r2a2CapWfStepCosted w s p).val.1 = (r2a2CapStepCosted w s.val p).val.1 ∧
    (r2a2CapWfStepCosted w s p).val.2.val = (r2a2CapStepCosted w s.val p).val.2 := by
  unfold r2a2CapWfStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val, r2a2CapStepCosted_val]
  exact ⟨rfl, rfl⟩

def r2a2CapWfPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface where
  Memory := { st : WireState w // WellFormedState w st }
  initial := ⟨r2a2CapWireFactory.init w seed, r2a2CapWireInit_wellFormed w seed⟩
  act s p :=
    let out := r2a2CapStep w s.val p
    (out.1, ⟨out.2, r2a2CapStep_preserves_wellFormed w s.val p s.property⟩)
  legal s p := r2a2CapStep_legal w s.val p

def r2a2CapWfCostedPolyAgent (w : WireInterface) (seed : UInt64) : CostedPolyAgent w.iface where
  agent := r2a2CapWfPolyAgent w seed
  costSite := R2A2CapSite
  stepCosted := r2a2CapWfStepCosted w
  stepMatches s p := by
    unfold r2a2CapWfStepCosted r2a2CapWfPolyAgent
    dsimp only
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val]

theorem r2a2CapWfCostedPolyAgent_loop_eq (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (r2a2CapWfCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent r2a2CapKernel.factory w seed
            (r2a2CapKernel_factory_legal w)) start t).1 ∧
      (PolyKernel.loop world (r2a2CapWfCostedPolyAgent w seed).agent start t).2.val =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent r2a2CapKernel.factory w seed
            (r2a2CapKernel_factory_legal w)) start t).2
  | 0 => by
    change start = start ∧ r2a2CapWireFactory.init w seed = r2a2CapKernel.factory.init w seed
    rw [r2a2CapKernel_fields.2.1]
    exact ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hW, hM⟩ := r2a2CapWfCostedPolyAgent_loop_eq w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lWf : world.State × { st : WireState w // WellFormedState w st } :=
      PolyKernel.loop world (r2a2CapWfCostedPolyAgent w seed).agent start t
    let lRaw : world.State × WireState w :=
      PolyKernel.loop world
        (wireFactoryToPolyAgent r2a2CapKernel.factory w seed
          (r2a2CapKernel_factory_legal w)) start t
    change (world.step lWf.1 (r2a2CapStep w lWf.2.val (world.percept lWf.1)).1 =
      world.step lRaw.1 (r2a2CapKernel.factory.step w lRaw.2 (world.percept lRaw.1)).1) ∧
      (r2a2CapStep w lWf.2.val (world.percept lWf.1)).2 =
        (r2a2CapKernel.factory.step w lRaw.2 (world.percept lRaw.1)).2
    have hW' : lWf.1 = lRaw.1 := hW
    have hM' : lWf.2.val = lRaw.2 := hM
    rw [r2a2CapKernel_factory_step_eq, hW', hM']
    exact ⟨rfl, rfl⟩

theorem r2a2CapWfCostedPolyAgent_parametricWorkWithin (w : WireInterface) (seed : UInt64) :
    ParametricWorkWithin (r2a2CapWfCostedPolyAgent w seed)
      (fun κ => r2a2CapStepWork κ (Config.forWire w) w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat (Config.forWire w).bankSize) := by
  intro κ s p n hWork
  have hRaw := (r2a2CapWfStepCosted_work_iff w s p κ n).mp hWork
  have hWithin := r2a2CapStepCosted_within w s.val p κ n hRaw
  rw [s.property.cfgEq] at hWithin
  have hRu : s.val.stats.rankUtil.size = (Config.forWire w).bankSize := s.property.rankUtilSize
  rwa [hRu] at hWithin

theorem r2a2CapWfCostedPolyAgent_workWithin_envelope (w : WireInterface) (seed : UInt64) :
    WorkWithin (r2a2CapWfCostedPolyAgent w seed)
      (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat := by
  intro s p n hWork
  have hRaw := (r2a2CapWfStepCosted_work_iff w s p (fun _ => 1) n).mp hWork
  exact r2a2CapWireFactory_envelope_stepWork_sound w s.val p s.property n hRaw

def r2a2CapSnapshotStepCosted (w : WireInterface) (snap : R2A2CapSnapshot w)
    (p : PolyPercept w.iface) : CostedWith R2A2CapSite (PolyAction w.iface × R2A2CapSnapshot w) :=
  CostedWith.bind (r2a2CapStepCosted w (snap.toState w) p) fun _ =>
    CostedWith.pure (r2a2CapSnapshotStep w snap p)

theorem r2a2CapSnapshotStepCosted_work_iff (w : WireInterface) (snap : R2A2CapSnapshot w)
    (p : PolyPercept w.iface) (κ : CostsOf R2A2CapSite) (n : Nat) :
    (r2a2CapSnapshotStepCosted w snap p).work κ n ↔
      (r2a2CapStepCosted w (snap.toState w) p).work κ n := by
  unfold r2a2CapSnapshotStepCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hZ : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    subst hZ
    simpa only [Nat.add_zero] using hHere
  · intro hWork
    exact ⟨n, 0, hWork, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

def r2a2CapSnapshotPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface where
  Memory := R2A2CapSnapshot w
  initial := r2a2CapSnapshotInit w seed
  act := r2a2CapSnapshotStep w
  legal := r2a2CapSnapshotStep_legal w

def r2a2CapSnapshotCostedPolyAgent (w : WireInterface) (seed : UInt64) :
    CostedPolyAgent w.iface where
  agent := r2a2CapSnapshotPolyAgent w seed
  costSite := R2A2CapSite
  stepCosted := r2a2CapSnapshotStepCosted w
  stepMatches snap p := by
    unfold r2a2CapSnapshotStepCosted r2a2CapSnapshotPolyAgent
    dsimp only
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.pure_val]

theorem r2a2CapSnapshotCostedPolyAgent_loop_bisim (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) :
    ∀ t : Nat,
      (PolyKernel.loop world (r2a2CapSnapshotCostedPolyAgent w seed).agent start t).1 =
        (PolyKernel.loop world
          (wireFactoryToPolyAgent r2a2CapKernel.factory w seed
            (r2a2CapKernel_factory_legal w)) start t).1 ∧
      StateEquiv w
        ((PolyKernel.loop world (r2a2CapSnapshotCostedPolyAgent w seed).agent start t).2.toState w)
        (PolyKernel.loop world
          (wireFactoryToPolyAgent r2a2CapKernel.factory w seed
            (r2a2CapKernel_factory_legal w)) start t).2
  | 0 => by
    change start = start ∧
      StateEquiv w ((r2a2CapSnapshotInit w seed).toState w) (r2a2CapKernel.factory.init w seed)
    rw [r2a2CapKernel_fields.2.1]
    exact ⟨rfl, r2a2CapSnapshotInit_equiv w seed⟩
  | t + 1 => by
    obtain ⟨hW, hEq⟩ := r2a2CapSnapshotCostedPolyAgent_loop_bisim w seed world start t
    unfold PolyKernel.loop PolyKernel.interact
    dsimp only
    let lSnap : world.State × R2A2CapSnapshot w :=
      PolyKernel.loop world (r2a2CapSnapshotPolyAgent w seed) start t
    let lRaw : world.State × WireState w := PolyKernel.loop world
      (wireFactoryToPolyAgent r2a2CapKernel.factory w seed (r2a2CapKernel_factory_legal w)) start t
    change (world.step lSnap.1 (r2a2CapSnapshotStep w lSnap.2 (world.percept lSnap.1)).1 =
      world.step lRaw.1 (r2a2CapKernel.factory.step w lRaw.2 (world.percept lRaw.1)).1) ∧
      StateEquiv w
        ((r2a2CapSnapshotStep w lSnap.2 (world.percept lSnap.1)).2.toState w)
        (r2a2CapKernel.factory.step w lRaw.2 (world.percept lRaw.1)).2
    have hW' : lSnap.1 = lRaw.1 := hW
    have hEq' : StateEquiv w (lSnap.2.toState w) lRaw.2 := hEq
    rw [r2a2CapKernel_factory_step_eq_wire, hW']
    have hStep := r2a2CapSnapshotStep_equiv w lSnap.2 lRaw.2 (world.percept lRaw.1) hEq'
    exact ⟨congrArg (world.step lRaw.1) hStep.1, hStep.2⟩

theorem r2a2CapSnapshotCostedPolyAgent_parametricWorkWithin (w : WireInterface) (seed : UInt64) :
    ParametricWorkWithin (r2a2CapSnapshotCostedPolyAgent w seed)
      (fun κ => r2a2CapStepWork κ (Config.forWire w) w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat (Config.forWire w).bankSize) := by
  intro κ snap p n hWork
  have hRaw := (r2a2CapSnapshotStepCosted_work_iff w snap p κ n).mp hWork
  have hWf := snap.toState_wellFormed w
  have hWithin := r2a2CapStepCosted_within w (snap.toState w) p κ n hRaw
  rw [hWf.cfgEq] at hWithin
  have hRu : (snap.toState w).stats.rankUtil.size = (Config.forWire w).bankSize := hWf.rankUtilSize
  rwa [hRu] at hWithin

theorem r2a2CapSnapshotCostedPolyAgent_workWithin_envelope (w : WireInterface) (seed : UInt64) :
    WorkWithin (r2a2CapSnapshotCostedPolyAgent w seed)
      (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat := by
  intro snap p n hWork
  have hRaw := (r2a2CapSnapshotStepCosted_work_iff w snap p (fun _ => 1) n).mp hWork
  exact r2a2CapWireFactory_envelope_stepWork_sound w (snap.toState w) p (snap.toState_wellFormed w)
    n hRaw

def r2a2CapSnapshotPolyWorkAgent (w : WireInterface) (seed : UInt64) : PolyWorkAgent w.iface where
  toCostedPolyAgent := r2a2CapSnapshotCostedPolyAgent w seed
  maxWorkPerStep := (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat
  workWithin := r2a2CapSnapshotCostedPolyAgent_workWithin_envelope w seed

theorem r2a2CapSnapshotCostedPolyAgent_codecWithin (w : WireInterface) (seed : UInt64) :
    PolyCodecWithin (r2a2CapSnapshotCostedPolyAgent w seed).agent
      (r2a2CapStateBounds w).maxBytes (r2a2CapStateBounds w).maxEncodeSteps
      (r2a2CapStateBounds w).maxDecodeSteps (r2a2CapStateBounds w).maxHeapBytes :=
  ⟨R2A2CapSite, r2a2CapExactCodec w, le_rfl, le_rfl, le_rfl, le_rfl,
    (r2a2CapStateBounds w).bytesLeHeap⟩

theorem r2a2CapSnapshotCostedPolyAgent_resourceBounded (w : WireInterface) (seed : UInt64) :
    ResourceBoundedPolyAgent (r2a2CapSnapshotCostedPolyAgent w seed)
      (r2a2CapPolyResourceBudget w) :=
  ⟨r2a2CapSnapshotCostedPolyAgent_codecWithin w seed,
    r2a2CapSnapshotCostedPolyAgent_workWithin_envelope w seed⟩

theorem r2a2CapSnapshotCostedPolyAgent_memoryBitsWithin (w : WireInterface) (seed : UInt64) :
    MemoryBitsWithin (r2a2CapSnapshotCostedPolyAgent w seed).agent (r2a2CapStateBits w) :=
  polyCodecWithin_memoryBitsWithin (r2a2CapSnapshotCostedPolyAgent_codecWithin w seed)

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

private theorem foldFanInHalfRecCosted_unit_work_ge {α : Type} (obsDim u kOff : Nat) :
    ∀ (rem k : Nat) (row : List Nat) (acc : α)
      (f : α → Nat → Nat → CostedWith R2A2CapSite α) (bodyMin : Nat),
      (∀ a j idx m, (f a j idx).work (fun _ => 1) m → bodyMin ≤ m) →
      ∀ n, (foldFanInHalfRecCosted obsDim u kOff rem k row acc f).work (fun _ => 1) n →
        rem * (1 + bodyMin) + 1 ≤ n
  | 0, _, _, _, _, _, _, n, hWork => by
    unfold foldFanInHalfRecCosted at hWork
    have hEq : n = 1 := (CostedWith.op_work R2A2CapSite.visit _ (fun _ => 1) n).mp hWork
    omega
  | rem + 1, k, row, acc, f, bodyMin, hf, n, hWork => by
    unfold foldFanInHalfRecCosted at hWork
    dsimp only at hWork
    rcases (CostedWith.charge_work R2A2CapSite.visit _ (fun _ => 1) n).mp hWork with
      ⟨later, hBind, hN⟩
    have hPair := bind_work_ge_add hBind (hf acc k _)
      (foldFanInHalfRecCosted_unit_work_ge obsDim u kOff rem (k + 1) _ _ f bodyMin hf)
    rw [hN, Nat.succ_mul]
    omega

private theorem foldRowsRecCosted_unit_work_ge {α : Type} :
    ∀ (rem u : Nat) (rows : List (List Nat)) (acc : α)
      (f : α → Nat → List Nat → CostedWith R2A2CapSite α) (bodyMin : Nat),
      (∀ a k row m, (f a k row).work (fun _ => 1) m → bodyMin ≤ m) →
      ∀ n, (foldRowsRecCosted rem u rows acc f).work (fun _ => 1) n →
        rem * (1 + bodyMin) + 1 ≤ n
  | 0, _, _, _, _, _, _, n, hWork => by
    unfold foldRowsRecCosted at hWork
    have hEq : n = 1 := (CostedWith.op_work R2A2CapSite.visit _ (fun _ => 1) n).mp hWork
    omega
  | rem + 1, u, rows, acc, f, bodyMin, hf, n, hWork => by
    unfold foldRowsRecCosted at hWork
    dsimp only at hWork
    rcases (CostedWith.charge_work R2A2CapSite.visit _ (fun _ => 1) n).mp hWork with
      ⟨later, hBind, hN⟩
    have hPair := bind_work_ge_add hBind (hf acc u _)
      (foldRowsRecCosted_unit_work_ge rem (u + 1) _ _ f bodyMin hf)
    rw [hN, Nat.succ_mul]
    omega

def r2a2CapMinStepUnitWork : Nat := 2305

theorem forwardBankCosted_unit_work_ge (ops : R2A2CapOps) (w : WireInterface)
    (state : AgentState w) (obs : Array Binary32) (hCfg : state.cfg = Config.forWire w)
    (n : Nat) (hWork : (forwardBankCosted ops state obs).work (fun _ => 1) n) :
    r2a2CapMinStepUnitWork ≤ n := by
  unfold forwardBankCosted at hWork
  rw [hCfg] at hWork
  have hFan : (Config.forWire w).fanIn / 2 = 8 := by unfold Config.forWire; dsimp only
  have hBank : (Config.forWire w).bankSize = 64 := by unfold Config.forWire; dsimp only
  dsimp only at hWork
  rw [hFan, hBank] at hWork
  have hRow :
      ∀ (acc : Array Binary32 × Array Binary32 × Array Binary32) (u : Nat)
        (row : List Nat) (m : Nat),
        (CostedWith.bind
          (foldFanInHalfRecCosted (Config.forWire w).obsDim u 0 8 0 row
            (getB32 state.sparse.valB u) fun s k idx =>
            CostedWith.op .sparseForward
              (admitOp ops (s.add ((getB32 state.sparse.valW (u * 8 + k)).mul
                (getB32 obs idx)))))
          fun (pSum, qRow) =>
            CostedWith.bind
              (foldFanInHalfRecCosted (Config.forWire w).obsDim u 8 8 0 qRow
                (getB32 state.sparse.gateB u) fun s k idx =>
                CostedWith.op .sparseForward
                  (admitOp ops (s.add ((getB32 state.sparse.gateW (u * 8 + k)).mul
                    (getB32 obs idx)))))
              fun (qSum, _) =>
                let act := sparseUnitOp ops (unitKindOf u) pSum qSum
                CostedWith.op .sparseForward
                  (acc.1.push act, acc.2.1.push pSum, acc.2.2.push qSum)).work
          (fun _ => 1) m → 35 ≤ m := by
    intro acc u row m hm
    have h1 : 17 + 18 ≤ m := bind_work_ge_add (lo1 := 17) (lo2 := 18) hm
      (fun k hk => by
        have hF := foldFanInHalfRecCosted_unit_work_ge (Config.forWire w).obsDim u 0 8 0 row _ _ 1
          (fun _ _ _ j hj => by
            have hjEq : j = 1 :=
              (CostedWith.op_work R2A2CapSite.sparseForward _ (fun _ => 1) j).mp hj
            omega) k hk
        omega)
      (fun k hk => by
        have h2 : 17 + 1 ≤ k := bind_work_ge_add (lo1 := 17) (lo2 := 1) hk
          (fun j hj => by
            have hF := foldFanInHalfRecCosted_unit_work_ge (Config.forWire w).obsDim u 8 8 0 _ _ _ 1
              (fun _ _ _ r hr => by
                have hrEq : r = 1 :=
                  (CostedWith.op_work R2A2CapSite.sparseForward _ (fun _ => 1) r).mp hr
                omega) j hj
            omega)
          (fun j hj => by
            have hjEq : j = 1 :=
              (CostedWith.op_work R2A2CapSite.sparseForward _ (fun _ => 1) j).mp hj
            omega)
        omega)
    omega
  have hAll := foldRowsRecCosted_unit_work_ge 64 0 (Config.forWire w).fanInIndices _ _ 35 hRow
    n hWork
  unfold r2a2CapMinStepUnitWork
  omega

theorem r2a2CapStepCosted_unit_work_ge (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (hWf : WellFormedState w state) (n : Nat)
    (hWork : (r2a2CapStepCosted w state percept).work (fun _ => 1) n) :
    r2a2CapMinStepUnitWork ≤ n := by
  rw [r2a2CapStepCosted_eq_with, r2a2CapStepCostedWith_eq] at hWork
  refine bind_work_ge_right hWork fun m1 hm1 => ?_
  refine bind_work_ge_left hm1 fun m2 hm2 => ?_
  unfold stepCoreCosted at hm2
  refine bind_work_ge_right hm2 fun m3 hm3 => ?_
  refine bind_work_ge_left hm3 fun m4 hm4 => ?_
  exact forwardBankCosted_unit_work_ge defaultR2A2CapOps w state _ hWf.cfgEq m4 hm4

private theorem r2a2CapSnapshotCostedPolyAgent_not_workWithin_of_state (w : WireInterface)
    (seed : UInt64) (snap0 : R2A2CapSnapshot w) {budget : Nat}
    (hLt : budget < r2a2CapMinStepUnitWork) :
    ¬ WorkWithin (r2a2CapSnapshotCostedPolyAgent w seed) budget := by
  let p0 := defaultPolyPercept w.iface
  obtain ⟨n, hWork, _⟩ :=
    ((r2a2CapSnapshotCostedPolyAgent w seed).stepCosted snap0 p0).single (fun _ => 1)
  have hRaw := (r2a2CapSnapshotStepCosted_work_iff w snap0 p0 (fun _ => 1) n).mp hWork
  have hGe := r2a2CapStepCosted_unit_work_ge w (snap0.toState w) p0
    (snap0.toState_wellFormed w) n hRaw
  exact WorkWithin.not_of_witness snap0 p0 hWork (Nat.lt_of_lt_of_le hLt hGe)

theorem r2a2CapSnapshotCostedPolyAgent_not_workWithin_of_lt (w : WireInterface) (seed : UInt64)
    {budget : Nat} (hLt : budget < r2a2CapMinStepUnitWork) :
    ¬ WorkWithin (r2a2CapSnapshotCostedPolyAgent w seed) budget :=
  r2a2CapSnapshotCostedPolyAgent_not_workWithin_of_state w seed (r2a2CapSnapshotInit w seed) hLt

theorem r2a2CapSnapshotCostedPolyAgent_codec_admitted_work_refused (w : WireInterface)
    (seed : UInt64) {budget : Nat} (hLt : budget < r2a2CapMinStepUnitWork) :
    PolyCodecWithin (r2a2CapSnapshotCostedPolyAgent w seed).agent
      (r2a2CapStateBounds w).maxBytes (r2a2CapStateBounds w).maxEncodeSteps
      (r2a2CapStateBounds w).maxDecodeSteps (r2a2CapStateBounds w).maxHeapBytes ∧
    MemoryBitsWithin (r2a2CapSnapshotCostedPolyAgent w seed).agent (r2a2CapStateBits w) ∧
    ¬ WorkWithin (r2a2CapSnapshotCostedPolyAgent w seed) budget ∧
    ∀ (maxBytes maxEnc maxDec maxMem : Nat),
      ¬ ResourceBoundedPolyAgent (r2a2CapSnapshotCostedPolyAgent w seed)
        ⟨maxBytes, maxEnc, maxDec, maxMem, budget⟩ :=
  ⟨r2a2CapSnapshotCostedPolyAgent_codecWithin w seed,
    r2a2CapSnapshotCostedPolyAgent_memoryBitsWithin w seed,
    r2a2CapSnapshotCostedPolyAgent_not_workWithin_of_lt w seed hLt,
    fun _ _ _ _ hRes => r2a2CapSnapshotCostedPolyAgent_not_workWithin_of_lt w seed hLt hRes.2⟩

def r2a2CapTenDoorFixed : Features.Interface where
  symbols := ⟨1, by decide, by decide⟩
  signals := []
  actions := ⟨10, by decide⟩
  words := 0
  feedback := 0
  timing := .synchronized

def r2a2CapTenDoorWire : WireInterface where
  iface := PolyInterface.ofFixed r2a2CapTenDoorFixed
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

def r2a2CapTenDoorPercept (achieved : Bool) (reward : Binary32) :
    Features.Percept r2a2CapTenDoorFixed where
  frame :=
    { words := []
      bounded := Nat.zero_le 0
      clear := fun _ h => nomatch h
      symbols := Vector.replicate 1 0
      signals := .nil
      potentials := Vector.replicate Acorn.FeatureConstants.skillCount false
      achieved := achieved }
  reward := reward

def tenDoorQuiet : Features.Percept r2a2CapTenDoorFixed :=
  r2a2CapTenDoorPercept false Binary32.zero

def tenDoorHit : Features.Percept r2a2CapTenDoorFixed :=
  r2a2CapTenDoorPercept true Binary32.one

def tenDoorRefWorld : Kernel.World r2a2CapTenDoorFixed where
  State := Nat × Fin 10
  step s a := (s.1 + 1, a)
  percept _ := tenDoorQuiet

def tenDoorMemberWorld (target : Fin 10) : Kernel.World r2a2CapTenDoorFixed where
  State := Nat × Fin 10
  step s a := (s.1 + 1, a)
  percept s := if s.1 = 1 ∧ s.2 = target then tenDoorHit else tenDoorQuiet

def tenDoorOrigin : Nat × Fin 10 := (0, ⟨0, by decide⟩)

abbrev r2a2CapTenDoorClass : Kernel.WorldClass r2a2CapTenDoorFixed where
  Index := Fin 10
  world := tenDoorMemberWorld
  start _ := tenDoorOrigin

def r2a2CapTenDoorGoals : r2a2CapTenDoorClass.Goals :=
  fun target => ⟨fun s => s.1 = 1 ∧ s.2 = target, 1⟩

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

def r2a2CapTenDoorBeyondCapacity (margin : Nat) :
    BeyondCapacity r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
      (r2a2CapStateBits r2a2CapTenDoorWire + margin)
      (r2a2CapStateBits r2a2CapTenDoorWire) margin where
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
    calc 2 ^ (r2a2CapStateBits r2a2CapTenDoorWire + margin)
        < 2 ^ (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      _ ≤ 10 ^ (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) :=
          Nat.pow_le_pow_left (by decide) _

theorem r2a2CapTenDoor_resourceBoundedKernel (seed : UInt64) :
    ResourceBoundedKernelAgent (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel
      ⟨r2a2CapStateBits r2a2CapTenDoorWire,
        (r2a2CapWireFactory.envelope r2a2CapTenDoorWire).maxStepWorkUnits.toNat⟩ :=
  (r2a2CapSnapshotCostedPolyAgent_resourceBounded r2a2CapTenDoorWire seed).toKernel

theorem r2a2CapSnapshot_tenDoor_beyondCapacity_unsolved (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (r2a2CapTenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (r2a2CapStateBits r2a2CapTenDoorWire + margin) assignment
          (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel cycle slot :=
  beyondCapacity_unsolved_polyResourceBounded (r2a2CapTenDoorBeyondCapacity margin)
    (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed) le_rfl
    (r2a2CapSnapshotCostedPolyAgent_resourceBounded r2a2CapTenDoorWire seed) cycle

theorem r2a2CapSnapshot_tenDoor_beyondCapacity_solved_bound (seed : UInt64) (margin cycle : Nat)
    (solved : Finset (Fin (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) → Fin 10))
    (each : ∀ assignment ∈ solved, ∀ slot,
      SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
        (r2a2CapStateBits r2a2CapTenDoorWire + margin) assignment
        (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel cycle slot) :
    solved.card ≤ 2 ^ (r2a2CapStateBits r2a2CapTenDoorWire) *
        1 ^ (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) ∧
      2 ^ margin * solved.card < 10 ^ (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) := by
  have hB := beyondCapacity_solved_bound_resourceBounded (r2a2CapTenDoorBeyondCapacity margin)
    (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (r2a2CapTenDoor_resourceBoundedKernel seed) cycle solved each
  have hCard : (r2a2CapTenDoorBeyondCapacity margin).members.card = 10 := by
    change (Finset.univ : Finset (Fin 10)).card = 10
    exact Fintype.card_fin 10
  have hCov : (r2a2CapTenDoorBeyondCapacity margin).cover = 1 := rfl
  rw [hCard, hCov] at hB
  exact hB

theorem r2a2CapKernel_toKernel_loop_bisim (seed : UInt64)
    (world : Kernel.World r2a2CapTenDoorFixed) (start : world.State) :
    ∀ t : Nat,
      (Kernel.loop world (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
        start t).1 =
      (Kernel.loop world
        (wireFactoryToPolyAgent r2a2CapKernel.factory r2a2CapTenDoorWire seed
          (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel start t).1 ∧
      StateEquiv r2a2CapTenDoorWire
        ((Kernel.loop world (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel
          start t).2.toState r2a2CapTenDoorWire)
        (Kernel.loop world
          (wireFactoryToPolyAgent r2a2CapKernel.factory r2a2CapTenDoorWire seed
            (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel start t).2
  | 0 => by
    change start = start ∧
      StateEquiv r2a2CapTenDoorWire
        ((r2a2CapSnapshotInit r2a2CapTenDoorWire seed).toState r2a2CapTenDoorWire)
        (r2a2CapKernel.factory.init r2a2CapTenDoorWire seed)
    rw [r2a2CapKernel_fields.2.1]
    exact ⟨rfl, r2a2CapSnapshotInit_equiv r2a2CapTenDoorWire seed⟩
  | t + 1 => by
    obtain ⟨hW, hEq⟩ := r2a2CapKernel_toKernel_loop_bisim seed world start t
    unfold Kernel.loop Kernel.interact
    dsimp only
    let lSnap : world.State × R2A2CapSnapshot r2a2CapTenDoorWire := Kernel.loop world
      (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel start t
    let lRaw : world.State × WireState r2a2CapTenDoorWire := Kernel.loop world
      (wireFactoryToPolyAgent r2a2CapKernel.factory r2a2CapTenDoorWire seed
        (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel start t
    let pSnap : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lSnap.1)
    let pRaw : PolyPercept r2a2CapTenDoorWire.iface := PolyPercept.ofFixed (world.percept lRaw.1)
    change (world.step lSnap.1 (r2a2CapSnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).1 =
      world.step lRaw.1 (r2a2CapKernel.factory.step r2a2CapTenDoorWire lRaw.2 pRaw).1) ∧
      StateEquiv r2a2CapTenDoorWire
        ((r2a2CapSnapshotStep r2a2CapTenDoorWire lSnap.2 pSnap).2.toState r2a2CapTenDoorWire)
        (r2a2CapKernel.factory.step r2a2CapTenDoorWire lRaw.2 pRaw).2
    have hW' : lSnap.1 = lRaw.1 := hW
    have hP' : pSnap = pRaw := by dsimp only [pSnap, pRaw]; rw [hW']
    have hEq' : StateEquiv r2a2CapTenDoorWire (lSnap.2.toState r2a2CapTenDoorWire) lRaw.2 := hEq
    rw [r2a2CapKernel_factory_step_eq_wire, hW', hP']
    have hStep := r2a2CapSnapshotStep_equiv r2a2CapTenDoorWire lSnap.2 lRaw.2 pRaw hEq'
    exact ⟨congrArg (world.step lRaw.1) hStep.1, hStep.2⟩

theorem r2a2CapKernel_tenDoor_beyondCapacity_unsolved (seed : UInt64) (margin cycle : Nat) :
    ∃ assignment : Fin (r2a2CapStateBits r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (r2a2CapTenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (r2a2CapStateBits r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent r2a2CapKernel.factory r2a2CapTenDoorWire seed
            (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel cycle slot := by
  obtain ⟨assignment, hMem, hNot⟩ :=
    r2a2CapSnapshot_tenDoor_beyondCapacity_unsolved seed margin cycle
  refine ⟨assignment, hMem, fun hRaw => hNot fun slot => ?_⟩
  have hS := hRaw slot
  rcases hS with ⟨step, hLo, hHi, hGoal⟩
  let bits := r2a2CapStateBits r2a2CapTenDoorWire + margin
  let camp := campaign r2a2CapTenDoorClass 1 bits assignment
  let st0 := campaignStart r2a2CapTenDoorClass 1 bits assignment
  let tm := campaignTime 1 bits cycle slot + step
  have hStateEq :
      (Kernel.loop camp
        (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1 =
      (Kernel.loop camp
        (wireFactoryToPolyAgent r2a2CapKernel.factory r2a2CapTenDoorWire seed
          (r2a2CapKernel_factory_legal r2a2CapTenDoorWire)).toKernel st0 tm).1 :=
    (r2a2CapKernel_toKernel_loop_bisim seed camp st0 tm).1
  refine ⟨step, hLo, hHi, ?_⟩
  dsimp only [Kernel.stateAt] at hGoal ⊢
  change (Kernel.loop camp
      (r2a2CapSnapshotCostedPolyAgent r2a2CapTenDoorWire seed).agent.toKernel st0 tm).1.1 = slot ∧ _
  rw [hStateEq]
  exact hGoal

def r2a2CapEmptyPercept (w : WireInterface) (rew : Binary32) : PolyPercept w.iface where
  obs :=
    { tokens := []
      tokensBounded := Nat.zero_le w.iface.maxTokens
      scalars := Vector.replicate w.iface.maxScalars (Bounded32.project unitSigned .zero)
      scalarMask := Vector.replicate w.iface.maxScalars false }
  available := ActionMask.all w.iface.maxActions
  reward := rew
  signals := Vector.replicate w.iface.signalCount .zero

def twoStepRewardAdaptScore (w : WireInterface) (agent : PolyAgent w.iface) : ℕ :=
  let s1 := (agent.act agent.initial (r2a2CapEmptyPercept w .zero)).2
  let s2Pos := (agent.act s1 (r2a2CapEmptyPercept w Binary32.one)).2
  let s2Neg := (agent.act s1 (r2a2CapEmptyPercept w Binary32.one.negate)).2
  let aPos := (agent.act s2Pos (r2a2CapEmptyPercept w .zero)).1
  let aNeg := (agent.act s2Neg (r2a2CapEmptyPercept w .zero)).1
  if aPos = aNeg then 0 else 1

private def IsSignedZero (x : Binary32) : Prop :=
  x = .zero ∨ x = ⟨0x80000000⟩

private theorem isSignedZero_finite {x : Binary32} (hx : IsSignedZero x) : x.Finite := by
  rcases hx with rfl | rfl <;> decide

private theorem isSignedZero_numerical {x : Binary32} (hx : IsSignedZero x) :
    numerical32 x = 0 := by
  rcases hx with rfl | rfl <;> decide

private theorem isSignedZero_of_finite_numerical {x : Binary32} (hFin : x.Finite)
    (hVal : numerical32 x = 0) : IsSignedZero x := by
  have hzFin : Binary32.zero.Finite := by decide
  have hzVal : numerical32 Binary32.zero = 0 := by decide
  have hLe1 : x.key ≤ Binary32.zero.key :=
    (numerical32_order x .zero hFin hzFin).mp (by rw [hVal, hzVal])
  have hLe2 : Binary32.zero.key ≤ x.key :=
    (numerical32_order .zero x hzFin hFin).mp (by rw [hVal, hzVal])
  have hKey0 : x.key = 0 := by
    have hzKey : Binary32.zero.key = 0 := by decide
    omega
  have hMag0 : x.magnitude = 0 := by
    unfold Binary32.key at hKey0
    by_cases hs : x.Negative <;> simp [hs] at hKey0 <;> omega
  have hAnd : (x.bits &&& 0x7fffffff).toNat = 0 := hMag0
  have hMod : x.bits.toNat % 2 ^ 31 = 0 := by
    have hEq := Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
    rw [UInt32.toNat_and] at hAnd
    exact hEq.symm.trans hAnd
  have hLt : x.bits.toNat < 2 ^ 32 := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31 := by omega
  rcases hCases with h0 | hNeg
  · left
    cases x with
    | mk bits =>
      exact congrArg Binary32.mk (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
  · right
    cases x with
    | mk bits =>
      exact congrArg Binary32.mk (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNeg))

private theorem mul_isSignedZero_right {a b : Binary32} (ha : a.Finite) (hb : IsSignedZero b) :
    IsSignedZero (a.mul b) := by
  have hRes := mul32_zero_val_right a b ha (isSignedZero_finite hb) (isSignedZero_numerical hb)
  exact isSignedZero_of_finite_numerical hRes.1 hRes.2

private theorem add_isSignedZero {a b : Binary32} (ha : IsSignedZero a) (hb : IsSignedZero b) :
    IsSignedZero (a.add b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; decide
  · left; decide
  · left; decide
  · right; decide

private theorem zero_add_isSignedZero {b : Binary32} (hb : IsSignedZero b) :
    Binary32.zero.add b = Binary32.zero := by
  rcases hb with rfl | rfl <;> decide

private theorem admit32_isSignedZero {a : Binary32} (ha : IsSignedZero a) :
    IsSignedZero (admit32 a) := by
  rcases ha with rfl | rfl
  · left; decide
  · right; decide

private theorem tanh_isSignedZero {p : Binary32} (hp : IsSignedZero p) :
    Portable.tanh p = .zero := by
  rcases hp with rfl | rfl <;> decide

private theorem sparseUnit32_isSignedZero (k : UnitKind) {p q : Binary32}
    (hp : IsSignedZero p) (hq : IsSignedZero q) :
    IsSignedZero (sparseUnit32 k p q) := by
  unfold sparseUnit32
  dsimp only
  have hTanhP : Portable.tanh (admit32 p) = .zero := tanh_isSignedZero (admit32_isSignedZero hp)
  cases k with
  | bilinear =>
    dsimp only
    have hTanhQ : Portable.tanh (admit32 q) = .zero := tanh_isSignedZero (admit32_isSignedZero hq)
    rw [hTanhP, hTanhQ]
    left
    decide
  | tanhGlu =>
    dsimp only
    rw [hTanhP]
    have hSigFin : (Portable.sigmoid (admit32 q)).Finite :=
      sigmoid_finite (admit32 q) (isSignedZero_finite (admit32_isSignedZero hq))
    have hMul := mul32_zero_left (Portable.sigmoid (admit32 q)) hSigFin
    exact admit32_isSignedZero (isSignedZero_of_finite_numerical hMul.1 hMul.2)

private theorem encodeObs_empty_zero_aux {maxTokens maxScalars : Nat} (cfg : Config)
    (obs : StructuredObs maxTokens maxScalars)
    (hTokNil : obs.tokens = [])
    (hMaskFalse : ∀ i : Fin maxScalars, obs.scalarMask.get i = false) :
    ∀ idx, getB32 (encodeObs defaultR2A2CapOps cfg obs) idx = .zero := by
  intro idx
  have hNarrowZero : admitOp defaultR2A2CapOps (narrowTanh64 PortableTrig.zero64) = .zero := by
    unfold admitOp defaultR2A2CapOps
    decide
  unfold encodeObs encodeObsCosted replicateArrayCosted
  simp only [costedBind_val, CostedWith.pure_val, CostedWith.replicate_val, CostedWith.foldl_val,
    foldNatCosted_val, hTokNil, List.foldl_nil, foldNat]
  let tokArr := (Vector.replicate (max 1 cfg.tokenBuckets) PortableTrig.zero64).toArray
  let scalArr := (Vector.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64).toArray
  let fScal : (Array Binary64 × Array Binary64) → Nat → (Array Binary64 × Array Binary64) :=
    fun acc i =>
      (CostedWith.op (σ := R2A2CapSite) .encodeScalar
        (if hI : i < maxScalars then
          let idx : Fin maxScalars := ⟨i, hI⟩
          if obs.scalarMask.get idx = true then
            let b := i % max 1 cfg.scalarBuckets
            let vArr := if h : b < acc.1.size then
              acc.1.set b ((acc.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
              else acc.1
            let mArr := if h : b < acc.2.size then
              acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h else acc.2
            (vArr, mArr)
          else acc
        else acc)).val
  have hScalConst : foldNatRec maxScalars 0 (scalArr, scalArr) fScal = (scalArr, scalArr) := by
    refine foldNatRec_const maxScalars 0 (scalArr, scalArr) fScal fun k => ?_
    dsimp only [fScal]
    rw [CostedWith.op_val]
    by_cases hI : k < maxScalars
    · have hGetF := hMaskFalse ⟨k, hI⟩
      simp only [hI, ↓reduceDIte, hGetF, Bool.false_eq_true, ↓reduceIte]
    · simp only [hI, ↓reduceDIte]
  let fOut : Array Binary32 → Nat → Array Binary32 := fun out k =>
    (CostedWith.op (σ := R2A2CapSite) .encodeOut
      (out.push (admitOp defaultR2A2CapOps (narrowTanh64
        (if hTok : k < tokArr.size then tokArr[k]'hTok
         else if hVal : k - tokArr.size <
             (foldNatRec maxScalars 0 (scalArr, scalArr) fScal).1.size then
           (foldNatRec maxScalars 0 (scalArr, scalArr) fScal).1[k - tokArr.size]'hVal
         else
           let mIdx := k - (tokArr.size + (foldNatRec maxScalars 0 (scalArr, scalArr) fScal).1.size)
           if hM : mIdx < (foldNatRec maxScalars 0 (scalArr, scalArr) fScal).2.size then
             (foldNatRec maxScalars 0 (scalArr, scalArr) fScal).2[mIdx]'hM
           else PortableTrig.zero64))))).val
  change getB32 (foldNatRec cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fOut) idx = .zero
  have hStep : ∀ (out : Array Binary32) (k : Nat), fOut out k = out.push .zero := by
    intro out k
    dsimp only [fOut]
    rw [CostedWith.op_val, hScalConst]
    dsimp only
    have hRaw :
        (if hTok : k < tokArr.size then tokArr[k]'hTok
         else if hVal : k - tokArr.size < scalArr.size then scalArr[k - tokArr.size]'hVal
         else if hM : k - (tokArr.size + scalArr.size) < scalArr.size then
           scalArr[k - (tokArr.size + scalArr.size)]'hM
         else PortableTrig.zero64) = PortableTrig.zero64 := by
      split
      · simp [tokArr, Vector.toArray_replicate]
      · split
        · simp [scalArr, Vector.toArray_replicate]
        · split
          · simp [scalArr, Vector.toArray_replicate]
          · rfl
    rw [hRaw, hNarrowZero]
  have hSz : (foldNatRec cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fOut).size = cfg.obsDim := by
    have h := foldNatRec_size_push cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fOut
      (fun a k => by rw [hStep a k, Array.size_push])
    simpa using h
  unfold getB32
  split
  · rename_i hlt
    have hOpt := foldNatRec_push_const cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) .zero fOut hStep idx
      (by have hE : (@Array.mkEmpty Binary32 cfg.obsDim).size = 0 := rfl
          rw [hE, Nat.zero_add, ← hSz]; exact hlt)
      (fun j hj => by simp at hj)
    have hGet : (foldNatRec cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fOut)[idx]? =
        some ((foldNatRec cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fOut)[idx]'hlt) :=
      Array.getElem?_eq_getElem hlt
    rw [hGet] at hOpt
    exact Option.some.inj hOpt
  · rfl

private theorem encodeObs_empty_zero (w : WireInterface) :
    ∀ idx, getB32 (encodeObs defaultR2A2CapOps (Config.forWire w)
      (r2a2CapEmptyPercept w .zero).obs) idx = .zero :=
  encodeObs_empty_zero_aux (Config.forWire w) (r2a2CapEmptyPercept w .zero).obs rfl
    (fun i => by simp [r2a2CapEmptyPercept, Vector.get])

private theorem foldFanInHalfRecCosted_preserves_signedZero {obsDim u kOff : Nat} :
    ∀ (rem k : Nat) (row : List Nat) (acc : Binary32)
      (f : Binary32 → Nat → Nat → CostedWith R2A2CapSite Binary32),
      IsSignedZero acc →
      (∀ s j idx, IsSignedZero s → IsSignedZero (f s j idx).val) →
      IsSignedZero (foldFanInHalfRecCosted obsDim u kOff rem k row acc f).val.1
  | 0, _, _, acc, _, hAcc, _ => by
    unfold foldFanInHalfRecCosted
    simpa only [CostedWith.op_val] using hAcc
  | rem + 1, k, row, acc, f, hAcc, hStep => by
    unfold foldFanInHalfRecCosted
    dsimp only
    rw [CostedWith.charge_val, costedBind_val]
    exact foldFanInHalfRecCosted_preserves_signedZero rem (k + 1) _ _ f (hStep acc k _ hAcc) hStep

private theorem foldRowsRecCosted_preserves_all {α : Type} (P : α → Prop) :
    ∀ (rem u : Nat) (rows : List (List Nat)) (acc : α)
      (f : α → Nat → List Nat → CostedWith R2A2CapSite α),
      P acc → (∀ a k row, P a → P (f a k row).val) →
      P (foldRowsRecCosted rem u rows acc f).val
  | 0, _, _, acc, _, hAcc, _ => by
    unfold foldRowsRecCosted
    simpa only [CostedWith.op_val] using hAcc
  | rem + 1, u, rows, acc, f, hAcc, hStep => by
    unfold foldRowsRecCosted
    dsimp only
    rw [CostedWith.charge_val, costedBind_val]
    exact foldRowsRecCosted_preserves_all P rem (u + 1) _ _ f (hStep acc u _ hAcc) hStep

private theorem arrayAll_push {α : Type} {P : α → Prop} {arr : Array α} {x : α}
    (hArr : ArrayAll P arr) (hx : P x) : ArrayAll P (arr.push x) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hLt : i < arr.size
  · rw [Array.getElem_push_lt hLt]
    exact hArr i hLt
  · have hEq : i = arr.size := by omega
    subst hEq
    rw [Array.getElem_push_eq]
    exact hx

private theorem getB32_finite_of_all {arr : Array Binary32} (hFin : ArrayAll Binary32.Finite arr)
    (idx : Nat) : (getB32 arr idx).Finite := by
  unfold getB32
  split
  · exact hFin idx _
  · decide

private theorem forwardBank_zeroObs_signedZero (w : WireInterface) (state : AgentState w)
    (obs : Array Binary32)
    (hValW : ArrayAll Binary32.Finite state.sparse.valW)
    (hGateW : ArrayAll Binary32.Finite state.sparse.gateW)
    (hValB : ∀ u, getB32 state.sparse.valB u = .zero)
    (hGateB : ∀ u, getB32 state.sparse.gateB u = .zero)
    (hObs : ∀ i, getB32 obs i = .zero) :
    ∀ idx, IsSignedZero (getB32 (forwardBankCosted defaultR2A2CapOps state obs).val.1 idx) := by
  have hAll : ArrayAll IsSignedZero (forwardBankCosted defaultR2A2CapOps state obs).val.1 := by
    unfold forwardBankCosted
    refine foldRowsRecCosted_preserves_all
      (fun t : Array Binary32 × Array Binary32 × Array Binary32 => ArrayAll IsSignedZero t.1)
      state.cfg.bankSize 0 state.cfg.fanInIndices _ _
      (fun i hi => by simp at hi) ?_
    intro acc u row hAcc
    simp only [costedBind_val, CostedWith.op_val]
    let pRes := (foldFanInHalfRecCosted state.cfg.obsDim u 0 (state.cfg.fanIn / 2) 0 row
        (getB32 state.sparse.valB u) fun s k idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps (s.add ((getB32 state.sparse.valW
              (u * (state.cfg.fanIn / 2) + k)).mul (getB32 obs idx))))).val
    have hP : IsSignedZero pRes.1 := by
      refine foldFanInHalfRecCosted_preserves_signedZero _ _ _ _ _ (Or.inl (hValB u)) ?_
      intro s j idx hs
      rw [CostedWith.op_val, hObs idx]
      exact admit32_isSignedZero (add_isSignedZero hs
        (mul_isSignedZero_right (getB32_finite_of_all hValW _) (Or.inl rfl)))
    have hQ : IsSignedZero (foldFanInHalfRecCosted state.cfg.obsDim u (state.cfg.fanIn / 2)
        (state.cfg.fanIn / 2) 0 pRes.2 (getB32 state.sparse.gateB u) fun s k idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps (s.add ((getB32 state.sparse.gateW
              (u * (state.cfg.fanIn / 2) + k)).mul (getB32 obs idx))))).val.1 := by
      refine foldFanInHalfRecCosted_preserves_signedZero _ _ _ _ _ (Or.inl (hGateB u)) ?_
      intro s j idx hs
      rw [CostedWith.op_val, hObs idx]
      exact admit32_isSignedZero (add_isSignedZero hs
        (mul_isSignedZero_right (getB32_finite_of_all hGateW _) (Or.inl rfl)))
    exact arrayAll_push hAcc (sparseUnit32_isSignedZero (unitKindOf u) hP hQ)
  intro idx
  unfold getB32
  split
  · exact hAll idx _
  · exact Or.inl rfl

private theorem updateWeightSlice_zero_of_signedZero (wLo wHi td scale : Binary32)
    (count base : Nat) (xs ws betas hs : Array Binary32)
    (hSatZero : Binary32.zero.saturate wLo wHi = .zero)
    (hAiTdFin : ∀ k, k < count →
      ((admitOp defaultR2A2CapOps
        ((stepSizeOp defaultR2A2CapOps (getB32 betas (base + k))).mul scale)).mul td).Finite)
    (hWsZero : ∀ idx, getB32 ws idx = .zero)
    (hXsZero : ∀ i, IsSignedZero (getB32 xs i)) :
    ∀ idx, getB32 (updateWeightSliceCosted defaultR2A2CapOps wLo wHi td scale count base
      xs ws betas hs).val.1 idx = .zero := by
  have hInv : ∀ (rem i : Nat) (acc : Array Binary32 × Array Binary32),
      i + rem = count →
      (∀ idx, getB32 acc.1 idx = .zero) →
      ∀ idx, getB32 (foldNatRecCosted rem i acc fun (wArr, hArr) k =>
        let pos := base + k
        let xi := getB32 xs k
        let ai := admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps (getB32 betas pos)).mul scale)
        let wNew := ((getB32 wArr pos).add ((ai.mul td).mul xi)).saturate wLo wHi
        let decay := clampNonnegOp defaultR2A2CapOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 hArr pos).mul decay).add ((ai.mul td).mul xi)).saturate wLo wHi
        CostedWith.op .weightUpdate
          (setB32 wArr pos wNew, setB32 hArr pos hNew)).val.1 idx = .zero := by
    intro rem
    induction rem with
    | zero =>
      intro i acc _ hAcc idx
      unfold foldNatRecCosted
      rw [CostedWith.op_val]
      exact hAcc idx
    | succ rem ih =>
      intro i acc hSum hAcc idx
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val]
      refine ih (i + 1) _ (by omega) ?_ idx
      intro j
      rw [CostedWith.op_val]
      dsimp only
      let pos := base + i
      let xi := getB32 xs i
      let ai := admitOp defaultR2A2CapOps
        ((stepSizeOp defaultR2A2CapOps (getB32 betas pos)).mul scale)
      have hProdZero : IsSignedZero ((ai.mul td).mul xi) :=
        mul_isSignedZero_right (hAiTdFin i (by omega)) (hXsZero i)
      have hWNew : (((getB32 acc.1 pos).add ((ai.mul td).mul xi)).saturate wLo wHi) = .zero := by
        rw [hAcc pos, zero_add_isSignedZero hProdZero, hSatZero]
      rw [hWNew]
      unfold setB32 getB32
      split
      · rename_i hPosLt
        split
        · rename_i hJ
          by_cases hEq : j = pos
          · subst hEq
            exact Array.getElem_set_self hPosLt
          · have hJLt : j < acc.1.size := by simpa [Array.size_set] using hJ
            rw [Array.getElem_set_ne hPosLt hJLt (Ne.symm hEq)]
            have hOrig := hAcc j
            unfold getB32 at hOrig
            simpa [hJLt] using hOrig
        · rfl
      · exact hAcc j
  unfold updateWeightSliceCosted foldNatCosted
  exact hInv count 0 (ws, hs) (Nat.zero_add count) hWsZero

private theorem updateBlockBetas_zero_const (cfg : Config) (block : Block)
    (count base : Nat) (td b0 : Binary32) (xs betas hs vs : Array Binary32)
    (hRange : base + count ≤ betas.size)
    (hStepB0 : ∀ z, IsSignedZero z → updateBeta32 cfg block b0 z = b0)
    (hEtaZero : (cfg.etaOf block).less .zero = false)
    (hStepB0Fin : (stepSize32 b0).Finite)
    (hBetas : ArrayAll (· = b0) betas)
    (hXsZero : ∀ i, IsSignedZero (getB32 xs i)) :
    let res := (updateBlockBetasCosted defaultR2A2CapOps cfg block count base td xs betas hs vs).val
    res.1.size = betas.size ∧ ArrayAll (· = b0) res.1 ∧ res.2.2.1 = Binary32.one := by
  have hInv : ∀ (rem i : Nat) (acc : Array Binary32 × Binary32 × Array Binary32),
      i + rem = count →
      acc.1.size = betas.size →
      ArrayAll (· = b0) acc.1 →
      acc.2.1 = .zero →
      let out := (foldNatRecCosted rem i acc fun (bArr, s, vArr) k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
        let term := admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (s.add term),
            setB32 vArr idx vNew)).val
      out.1.size = betas.size ∧ ArrayAll (· = b0) out.1 ∧ out.2.1 = .zero := by
    intro rem
    induction rem with
    | zero =>
      intro i acc _ hSz hB hS
      unfold foldNatRecCosted
      rw [CostedWith.op_val]
      exact ⟨hSz, hB, hS⟩
    | succ rem ih =>
      intro i acc hSum hSz hB hS
      rcases acc with ⟨bArr, s, vArr⟩
      dsimp only at hSz hB hS
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val]
      let idx := base + i
      let xi := getB32 xs i
      have hIdxLt : idx < bArr.size := by rw [hSz]; omega
      have hGetB0 : getB32 bArr idx = b0 := by
        unfold getB32
        simp only [hIdxLt, ↓reduceDIte]
        exact hB idx hIdxLt
      have hAbsXi : (abs32 xi == .zero) = true := by
        dsimp only [xi]
        rcases hXsZero i with h1 | h1 <;> rw [h1] <;> decide
      have hDbEq : computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx) =
          (getB32 vArr idx, .zero) := by
        unfold computeDb
        simp only [hAbsXi, ↓reduceIte]
      have hBNewEq : updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) .zero = b0 := by
        change updateBeta32 cfg block (getB32 bArr idx) .zero = b0
        rw [hGetB0]
        exact hStepB0 .zero (Or.inl rfl)
      have hXiSq : xi.mul xi = .zero := by
        dsimp only [xi]
        rcases hXsZero i with h1 | h1 <;> rw [h1] <;> decide
      have hTermZ : IsSignedZero (admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps b0).mul (xi.mul xi))) := by
        rw [hXiSq]
        exact admit32_isSignedZero (mul_isSignedZero_right hStepB0Fin (Or.inl rfl))
      have hNextAcc2 : admitOp defaultR2A2CapOps (s.add
          (admitOp defaultR2A2CapOps
            ((stepSizeOp defaultR2A2CapOps b0).mul (xi.mul xi)))) = .zero := by
        rw [hS, zero_add_isSignedZero hTermZ]
        unfold admitOp defaultR2A2CapOps
        decide
      have hStepVal :
          (let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx)
           let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
           let term := admitOp defaultR2A2CapOps
             ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
           CostedWith.op R2A2CapSite.metaBeta
             (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (s.add term),
               setB32 vArr idx vNew)).val =
          (setB32 bArr idx b0, .zero, setB32 vArr idx (getB32 vArr idx)) := by
        rw [hDbEq]
        dsimp only
        rw [CostedWith.op_val, hBNewEq, hNextAcc2]
      change let out := (foldNatRecCosted rem (i + 1)
          (let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 vArr idx)
           let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 bArr idx) dB
           let term := admitOp defaultR2A2CapOps
             ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
           CostedWith.op R2A2CapSite.metaBeta
             (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (s.add term),
               setB32 vArr idx vNew)).val _).val
        out.1.size = betas.size ∧ ArrayAll (· = b0) out.1 ∧ out.2.1 = .zero
      rw [hStepVal]
      refine ih (i + 1) _ (by omega) ?_ ?_ rfl
      · dsimp only
        unfold setB32
        simp only [hIdxLt, ↓reduceDIte, Array.size_set]
        exact hSz
      · dsimp only
        unfold setB32
        simp only [hIdxLt, ↓reduceDIte]
        intro j hj
        by_cases hEq : j = idx
        · subst hEq
          exact Array.getElem_set_self hIdxLt
        · have hJLt : j < bArr.size := by simpa [Array.size_set] using hj
          rw [Array.getElem_set_ne hIdxLt hJLt (Ne.symm hEq)]
          exact hB j hJLt
  unfold updateBlockBetasCosted foldNatCosted
  simp only [costedBind_val]
  have hLoop := hInv count 0 (betas, .zero, vs) (Nat.zero_add count) rfl hBetas rfl
  rcases hLoop with ⟨hSz1, hB1, hEff⟩
  rw [hEff, CostedWith.ite_val]
  simp only [hEtaZero, Bool.false_eq_true, ↓reduceIte]
  rw [CostedWith.op_val]
  exact ⟨hSz1, hB1, rfl⟩

private theorem evalQValues_eq_wBias_of_zero_lin_nl (w : WireInterface) (state : AgentState w)
    (obs feats : Array Binary32)
    (hLin : ∀ i, getB32 state.head.wLin i = .zero)
    (hNl : ∀ i, getB32 state.head.wNl i = .zero) :
    ∀ a : Fin w.iface.maxActions.word.toNat,
      getB32 (evalQValuesCosted defaultR2A2CapOps state obs feats).val a.val =
        getB32 state.head.wBias a.val := by
  let fStep : Array Binary32 → Nat → Array Binary32 := fun out k =>
    (let linBase := k * state.cfg.obsDim
     let nlBase := k * state.cfg.bankSize
     let q0 := getB32 state.head.wBias k
     CostedWith.bind
       (foldNatCosted state.cfg.obsDim q0 fun s i =>
         let wi := getB32 state.head.wLin (linBase + i)
         CostedWith.op .readoutDot
           (if wi == .zero then s
            else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 obs i)))))
       fun q1 =>
         CostedWith.bind
           (foldNatCosted state.cfg.bankSize q1 fun s u =>
             let wu := getB32 state.head.wNl (nlBase + u)
             CostedWith.op .readoutDot
               (if wu == .zero then s
                else admitOp defaultR2A2CapOps (s.add (wu.mul (getB32 feats u)))))
           fun q2 => CostedWith.op .readoutDot (out.push q2)).val
  have hStep : ∀ (out : Array Binary32) (a : Nat),
      fStep out a = out.push (getB32 state.head.wBias a) := by
    intro out a
    dsimp only [fStep]
    simp only [costedBind_val, CostedWith.op_val, foldNatCosted_val, foldNat]
    have hQ1 : foldNatRec state.cfg.obsDim 0 (getB32 state.head.wBias a)
        (fun s i =>
          if getB32 state.head.wLin (a * state.cfg.obsDim + i) == .zero then s
          else admitOp defaultR2A2CapOps
            (s.add ((getB32 state.head.wLin (a * state.cfg.obsDim + i)).mul (getB32 obs i)))) =
        getB32 state.head.wBias a := by
      refine foldNatRec_const _ 0 _ _ fun i => ?_
      rw [hLin]
      simp
    rw [hQ1]
    have hQ2 : foldNatRec state.cfg.bankSize 0 (getB32 state.head.wBias a)
        (fun s u =>
          if getB32 state.head.wNl (a * state.cfg.bankSize + u) == .zero then s
          else admitOp defaultR2A2CapOps
            (s.add ((getB32 state.head.wNl (a * state.cfg.bankSize + u)).mul (getB32 feats u)))) =
        getB32 state.head.wBias a := by
      refine foldNatRec_const _ 0 _ _ fun u => ?_
      rw [hNl]
      simp
    rw [hQ2]
  have hPush : ∀ (rem i : Nat) (arr : Array Binary32) (f : Array Binary32 → Nat → Array Binary32),
      (∀ out k, f out k = out.push (getB32 state.head.wBias k)) →
      arr.size = i →
      (∀ j, j < i → arr[j]? = some (getB32 state.head.wBias j)) →
      (foldNatRec rem i arr f).size = i + rem ∧
      ∀ j, j < i + rem → (foldNatRec rem i arr f)[j]? = some (getB32 state.head.wBias j) := by
    intro rem
    induction rem with
    | zero =>
      intro i arr f _ hSz hPrev
      refine ⟨by simpa [foldNatRec] using hSz, fun j hj => ?_⟩
      simpa [foldNatRec] using hPrev j (by omega)
    | succ rem ih =>
      intro i arr f hf hSz hPrev
      unfold foldNatRec
      have hNext := ih (i + 1) (f arr i) f hf
        (by rw [hf, Array.size_push, hSz])
        (fun j hj => by
          rw [hf]
          by_cases hLt : j < arr.size
          · have hLtP : j < (arr.push (getB32 state.head.wBias i)).size := by
              rw [Array.size_push]; omega
            rw [Array.getElem?_eq_getElem hLtP, Array.getElem_push_lt hLt,
              ← Array.getElem?_eq_getElem hLt]
            exact hPrev j (by omega)
          · have hEq : j = arr.size := by omega
            subst hEq
            have hLtP : arr.size < (arr.push (getB32 state.head.wBias i)).size := by
              rw [Array.size_push]; omega
            rw [Array.getElem?_eq_getElem hLtP, Array.getElem_push_eq, hSz])
      refine ⟨by omega, fun j hj => ?_⟩
      exact hNext.2 j (by omega)
  intro a
  unfold evalQValuesCosted
  rw [foldNatCosted_val]
  unfold foldNat
  change getB32 (foldNatRec w.iface.maxActions.word.toNat 0
    (Array.mkEmpty w.iface.maxActions.word.toNat) fStep) a.val = getB32 state.head.wBias a.val
  have hRes := hPush w.iface.maxActions.word.toNat 0
    (Array.mkEmpty w.iface.maxActions.word.toNat) fStep hStep rfl (fun j hj => by omega)
  unfold getB32
  have hLt : a.val < (foldNatRec w.iface.maxActions.word.toNat 0
      (Array.mkEmpty w.iface.maxActions.word.toNat) fStep).size := by
    rw [hRes.1, Nat.zero_add]
    exact a.isLt
  simp only [hLt, ↓reduceDIte]
  have hOpt := hRes.2 a.val (by rw [Nat.zero_add]; exact a.isLt)
  rw [Array.getElem?_eq_getElem hLt] at hOpt
  exact Option.some.inj hOpt

def biasStepFormula (bInit hInit vInit wInit rew qAct qPrev : Binary32) : Binary32 :=
  let betaMaxBias := Portable.ln defaultEtaBias
  let tdRaw := rew.add ((defaultGamma.mul qAct).sub qPrev)
  let td := tdRaw.project ⟨0x43800000⟩
  let g := admit32 ((td.mul Binary32.one).mul hInit)
  let vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vInit (abs32 g)
  let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
  let lin := admit32 (defaultMetaStep.mul u)
  let dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
  let bBias0 := ((admit32 bInit).add (admit32 dB)).saturate defaultBetaMin betaMaxBias
  let aBias0 := stepSize32 bBias0
  let effABias :=
    if defaultEtaBias.less aBias0 then
      admit32 (aBias0.mul (admit32 (defaultEtaBias.div aBias0)))
    else aBias0
  (wInit.add (effABias.mul td)).saturate defaultWeightBound.negate defaultWeightBound

set_option maxRecDepth 8192 in
private theorem twoStepBiasNewConst_eq_biasStepFormula :
    twoStepBiasNewConst =
      biasStepFormula
        (((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)).saturate
          defaultBetaMin (Portable.ln defaultEtaBias))
        .zero .zero .zero Binary32.one .zero .zero := by
  decide

def twoStepBiasNegConst : Binary32 :=
  biasStepFormula
    (((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)).saturate
      defaultBetaMin (Portable.ln defaultEtaBias))
    .zero .zero .zero Binary32.one.negate .zero .zero

private theorem binary32_eq_of_finite_numerical_ne_zero {x y : Binary32}
    (hx : x.Finite) (hy : y.Finite) (hVal : numerical32 x = numerical32 y)
    (hNe : numerical32 x ≠ 0) : x = y := by
  have hLe1 : x.key ≤ y.key := (numerical32_order x y hx hy).mp (le_of_eq hVal)
  have hLe2 : y.key ≤ x.key := (numerical32_order y x hy hx).mp (le_of_eq hVal.symm)
  have hKey : x.key = y.key := le_antisymm hLe1 hLe2
  have hMagNe : x.magnitude ≠ 0 := by
    intro h0
    have hSz : IsSignedZero x := by
      have hAnd : (x.bits &&& 0x7fffffff).toNat = 0 := h0
      have hMod : x.bits.toNat % 2 ^ 31 = 0 := by
        have hEq := Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
        rw [UInt32.toNat_and] at hAnd
        exact hEq.symm.trans hAnd
      have hLt : x.bits.toNat < 2 ^ 32 := x.bits.toNat_lt
      have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31 := by omega
      rcases hCases with hZ | hN
      · left
        cases x with
        | mk b =>
          exact congrArg Binary32.mk (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hZ))
      · right
        cases x with
        | mk b =>
          exact congrArg Binary32.mk (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hN))
    exact hNe (isSignedZero_numerical hSz)
  have hMagEq : x.magnitude = y.magnitude := by
    unfold Binary32.key at hKey
    by_cases hsx : x.Negative <;> by_cases hsy : y.Negative <;>
      simp [hsx, hsy] at hKey <;> omega
  have hSignEq : x.Negative ↔ y.Negative := by
    unfold Binary32.key at hKey
    by_cases hsx : x.Negative <;> by_cases hsy : y.Negative <;>
      simp [hsx, hsy] at hKey ⊢ <;> omega
  have hLow : x.bits.toNat % 2 ^ 31 = y.bits.toNat % 2 ^ 31 := by
    have hxA : (x.bits &&& 0x7fffffff).toNat = x.bits.toNat % 2 ^ 31 := by
      rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
    have hyA : (y.bits &&& 0x7fffffff).toNat = y.bits.toNat % 2 ^ 31 := by
      rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod y.bits.toNat 31
    exact hxA.symm.trans (hMagEq.trans hyA)
  have hHi : x.bits.toNat / 2 ^ 31 = y.bits.toNat / 2 ^ 31 := by
    have hNegIff : ∀ z : Binary32, z.Negative ↔ 2 ^ 31 ≤ z.bits.toNat := fun _ => Iff.rfl
    have hxLt := x.bits.toNat_lt
    have hyLt := y.bits.toNat_lt
    by_cases hs : x.Negative
    · have h1 := (hNegIff x).mp hs
      have h2 := (hNegIff y).mp (hSignEq.mp hs)
      omega
    · have h1 : ¬ 2 ^ 31 ≤ x.bits.toNat := fun h => hs ((hNegIff x).mpr h)
      have h2 : ¬ 2 ^ 31 ≤ y.bits.toNat := fun h => hs (hSignEq.mpr ((hNegIff y).mpr h))
      omega
  have hNatEq : x.bits.toNat = y.bits.toNat := by omega
  cases x with
  | mk xb =>
    cases y with
    | mk yb =>
      exact congrArg Binary32.mk (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNatEq))

private theorem binary32_sub_finite_of_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hBound : |numerical32 a - numerical32 b| ≤ 512) : (a.sub b).Finite := by
  have ln := (canonical32 a ha).2.1
  have rn := (canonical32 b hb).2.1
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 a) (decoded32 b) ln rn 9
    (by
      have h9 : (2 : ℚ) ^ (9 : Int) = 512 := by norm_num
      rw [h9]
      exact hBound)
  have hErr : |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
      (numerical32 a - numerical32 b)| ≤ 1 := by
    have hR : (2 : ℚ) ^ (max ((9 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent) / 2 ≤ 1 := by
      norm_num [Format.mantissaBits, Format.minExponent]
    exact hOp.2.trans hR
  have hFits : ModelFits Format.binary32
      (UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 10
      (by decide)
    have hTri := abs_add_le
      (unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
        (numerical32 a - numerical32 b)) (numerical32 a - numerical32 b)
    rw [sub_add_cancel] at hTri
    have h10 : (2 : ℚ) ^ (10 : Int) = 1024 := by norm_num
    rw [h10]
    linarith only [hTri, hErr, hBound]
  have hDec : decoded32 (a.sub b) =
      UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits a.bits).unpack
        (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite _).mp (by rw [hDec]; exact model_normalized_finite _ _ hOp.1)

private theorem updateBeta32_add_signedZero_eq (w : WireInterface) (b : Block)
    (x z : Binary32) (hxFin : x.Finite)
    (hxLo : numerical32 (Config.forWire w).betaMin ≤ numerical32 x)
    (hxHi : numerical32 x ≤ numerical32 ((Config.forWire w).betaMaxOf b))
    (hz : IsSignedZero z) :
    updateBeta32 (Config.forWire w) b x z = x := by
  have hMaxHi : numerical32 ((Config.forWire w).betaMaxOf b) ≤ -1 := by
    cases b with
    | linear => rw [forWire_betaMaxOf_linear]; exact etaLin_ln_spec.2.2.2.1
    | nonlinear => rw [forWire_betaMaxOf_nonlinear]; exact etaNl_ln_spec.2.2.2.1
    | bias => rw [forWire_betaMaxOf_bias]; exact etaBias_ln_spec.2.2.2.1
  have hxLo16 : (-16 : ℚ) ≤ numerical32 x := by
    rwa [forWire_betaMin, defaultBetaMin_val] at hxLo
  have hAz := admit32_isSignedZero hz
  have hAzFin : (admit32 z).Finite := isSignedZero_finite hAz
  have hAzVal : numerical32 (admit32 z) = 0 := isSignedZero_numerical hAz
  have hAbs : |numerical32 x + numerical32 (admit32 z)| ≤ 8589934592 := by
    rw [hAzVal, add_zero, abs_le]
    exact ⟨by linarith only [hxLo16], by linarith only [hxHi, hMaxHi]⟩
  have hAddFin : (x.add (admit32 z)).Finite :=
    (binary32_rounded_add x (admit32 z) hxFin hAzFin hAbs).1
  have hAddVal : numerical32 (x.add (admit32 z)) = numerical32 x := by
    have hRne := binary32_add_roundNearestEven x (admit32 z) hxFin hAzFin hAddFin
    rw [hAzVal, Rat.cast_zero, add_zero, roundNearestEven_exact32 x hxFin] at hRne
    exact Rat.cast_injective hRne
  have hAddEq : x.add (admit32 z) = x :=
    binary32_eq_of_finite_numerical_ne_zero hAddFin hxFin hAddVal
      (by linarith only [hAddVal, hxHi, hMaxHi])
  have hEx := updateBeta32_exact w b x z
  dsimp only at hEx
  rw [admit32_of_finite x hxFin, hAddEq] at hEx
  exact hEx.2.2.2.2 hxFin hxLo hxHi

private theorem twoStepBias_bounds :
    twoStepBiasNewConst.Finite ∧
      (1 / 64 : ℚ) < numerical32 twoStepBiasNewConst ∧
      numerical32 twoStepBiasNewConst < 1 / 10 ∧
    twoStepBiasNegConst.Finite ∧
      (-1 / 10 : ℚ) < numerical32 twoStepBiasNegConst ∧
      numerical32 twoStepBiasNegConst < -(1 / 64 : ℚ) := by
  let lnA := Portable.ln defaultAlphaInitBias
  have hLn := PortableLnError.ln_error defaultAlphaInitBias (by decide)
    (by rw [defaultAlphaInitBias_val]; norm_num)
  have hLog2 := PortableExpError.log2_bounds
  have hLogEq : Real.log (numerical32 defaultAlphaInitBias : ℝ) = -(4 * Real.log 2) := by
    rw [defaultAlphaInitBias_val]
    push_cast
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have hLogLo : (-2773 / 1000 : ℝ) < Real.log (numerical32 defaultAlphaInitBias : ℝ) := by
    rw [hLogEq]; linarith only [hLog2.2]
  have hLogHi : Real.log (numerical32 defaultAlphaInitBias : ℝ) < -2772 / 1000 := by
    rw [hLogEq]; linarith only [hLog2.1]
  have hUlpLn : ulp Format.binary32 (Real.log (numerical32 defaultAlphaInitBias : ℝ)) ≤
      (2 : ℝ) ^ (-21 : Int) :=
    ulp32_le_m21 (by
      have h4 : (2 : ℝ) ^ (2 : Int) = 4 := by norm_num
      rw [h4, abs_le]; exact ⟨by linarith only [hLogLo], by linarith only [hLogHi]⟩)
  have hLnErr : |(numerical32 lnA : ℝ) - Real.log (numerical32 defaultAlphaInitBias : ℝ)| ≤
      1 / 2097152 := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have h21 : (2 : ℝ) ^ (-21 : Int) = 1 / 2097152 := by norm_num
    exact hLn.2.1.trans ((mul_le_mul_of_nonneg_right hC
      (ulp_pos Format.binary32 _).le).trans (by rw [← h21]; simpa using hUlpLn))
  have hLnB := abs_le.mp hLnErr
  have hLnLoR : (-278 / 100 : ℝ) < (numerical32 lnA : ℝ) := by linarith only [hLogLo, hLnB.1]
  have hLnHiR : (numerical32 lnA : ℝ) < -277 / 100 := by linarith only [hLogHi, hLnB.2]
  have hLnLoQ : (-16 : ℚ) ≤ numerical32 lnA := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith only [hLnLoR]
  have hExpLnAHi : Real.exp (numerical32 lnA : ℝ) ≤ 7 / 100 := by
    let δ : ℝ := (numerical32 lnA : ℝ) - Real.log (numerical32 defaultAlphaInitBias : ℝ)
    have hδLe : δ ≤ 1 / 2097152 := hLnB.2
    have hSplit : Real.exp (numerical32 lnA : ℝ) = (1 / 16 : ℝ) * Real.exp δ := by
      have hSum : (numerical32 lnA : ℝ) = Real.log (1 / 16 : ℝ) + δ := by
        dsimp only [δ]
        rw [defaultAlphaInitBias_val]; push_cast; ring
      rw [hSum, Real.exp_add, Real.exp_log (by norm_num)]
    have hExpδ : Real.exp δ ≤ 11 / 10 := by
      have h1 : 1 - δ ≤ Real.exp (-δ) := by
        have h := Real.add_one_le_exp (-δ); linarith only [h]
      have hInv : Real.exp δ = (Real.exp (-δ))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [hInv]
      exact inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num; linarith only [hδLe]) h1)
    rw [hSplit]
    linarith only [hExpδ]
  have hExpLnALo : (1 / 32 : ℝ) ≤ Real.exp (numerical32 lnA : ℝ) := by
    have h5 : (2 : ℝ) ^ (-5 : Int) = 1 / 32 := by norm_num
    rw [← h5]
    exact exp_zpow_log2_le (k := (-5 : Int)) (by push_cast; linarith only [hLnLoR, hLog2.1])
  have hLnLeMax : numerical32 lnA ≤ numerical32 (Portable.ln defaultEtaBias) := by
    apply (Rat.cast_le (K := ℝ)).mp
    apply Real.exp_le_exp.mp
    have hEtaLo := (abs_le.mp etaBias_ln_spec.2.2.2.2.2.2).1
    rw [defaultEtaBias_val] at hEtaLo; push_cast at hEtaLo
    linarith only [hExpLnAHi, hEtaLo]
  let cfg := Config.forWire probeWire
  let bInit := updateBeta32 cfg .bias lnA .zero
  let b0 := updateBeta32 cfg .bias bInit .zero
  have hbInitEq : bInit = lnA :=
    updateBeta32_add_signedZero_eq probeWire .bias lnA .zero hLn.1
      (by rw [forWire_betaMin, defaultBetaMin_val]; exact hLnLoQ)
      (by rw [forWire_betaMaxOf_bias]; exact hLnLeMax) (Or.inl rfl)
  have hb0Eq : b0 = lnA := by
    dsimp only [b0]
    rw [hbInitEq]
    exact hbInitEq
  have hSt := stepSize32_exp_error probeWire .bias lnA hLn.1
    (by rw [forWire_betaMin, defaultBetaMin_val]; exact hLnLoQ)
    (by rw [forWire_betaMaxOf_bias]; exact hLnLeMax)
  have hUlpExp : ulp Format.binary32 (Real.exp (numerical32 lnA : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) :=
    ulp32_le_m24 (by
      rw [abs_of_pos (Real.exp_pos _)]
      have hHalf : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by norm_num
      rw [hHalf]; linarith only [hExpLnAHi])
  have hStErr : |(numerical32 (stepSize32 lnA) : ℝ) - Real.exp (numerical32 lnA : ℝ)| ≤
      1 / 10000 := by
    have hSmall : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 10000 := by
      norm_num
    exact hSt.2.2.trans ((mul_le_mul_of_nonneg_left hUlpExp (by norm_num)).trans hSmall)
  have hStB := abs_le.mp hStErr
  have hStLo : (1 / 64 : ℚ) < numerical32 (stepSize32 lnA) := by
    apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hExpLnALo, hStB.1]
  have hStHi : numerical32 (stepSize32 lnA) < 71 / 1000 := by
    apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hExpLnAHi, hStB.2]
  have hNotOver : defaultEtaBias.less (stepSize32 b0) = false := by
    rw [hb0Eq]
    have hEtaFin : defaultEtaBias.Finite := by decide
    rw [numerical32_less _ _ hEtaFin hSt.1, defaultEtaBias_val]
    exact decide_eq_false (by linarith only [hStHi])
  let eff := stepSize32 lnA
  have hEffFin : eff.Finite := hSt.1
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  have hOneFin : Binary32.one.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hNegOneFin : Binary32.one.negate.Finite := by decide
  have hNegOneVal : numerical32 Binary32.one.negate = -1 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  have hHiFin : defaultWeightBound.Finite := by decide
  have hLoFin : defaultWeightBound.negate.Finite := by decide
  have hLoVal : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hTdPos : (Binary32.one.add ((defaultGamma.mul Binary32.zero).sub Binary32.zero)).project
      ⟨0x43800000⟩ = Binary32.one := by decide
  have hTdNeg : (Binary32.one.negate.add ((defaultGamma.mul Binary32.zero).sub
      Binary32.zero)).project ⟨0x43800000⟩ = Binary32.one.negate := by decide
  have hG0Pos : admit32 ((Binary32.one.mul Binary32.one).mul Binary32.zero) =
      Binary32.zero := by decide
  have hG0Neg : admit32 ((Binary32.one.negate.mul Binary32.one).mul Binary32.zero) =
      ⟨0x80000000⟩ := by decide
  have hV0Pos : maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
      Binary32.zero (abs32 Binary32.zero) = Binary32.zero := by decide
  have hV0Neg : maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
      Binary32.zero (abs32 ⟨0x80000000⟩) = Binary32.zero := by decide
  have hU0Pos : maxEmaNorm defaultR2A2CapOps defaultNormMin Binary32.zero Binary32.zero =
      Binary32.zero := by decide
  have hU0Neg : maxEmaNorm defaultR2A2CapOps defaultNormMin ⟨0x80000000⟩ Binary32.zero =
      Binary32.zero := by decide
  have hLin0 : admit32 (defaultMetaStep.mul Binary32.zero) = Binary32.zero := by decide
  have hDb0 : admit32 (Binary32.zero.sub
      (admit32 (defaultItoKappa.mul (Binary32.zero.mul Binary32.zero)))) = Binary32.zero := by
    decide
  have hb0Form :
      ((admit32 (((admit32 lnA).add (admit32 .zero)).saturate defaultBetaMin
        (Portable.ln defaultEtaBias))).add (admit32 .zero)).saturate
        defaultBetaMin (Portable.ln defaultEtaBias) = b0 := by
    dsimp only [b0, bInit, updateBeta32]
    rw [forWire_betaMin, forWire_betaMaxOf_bias]
  have hMul1 := binary32_rounded_mul eff .one hEffFin hOneFin
    (by rw [hOneVal, mul_one, abs_le]; exact ⟨by linarith only [hStLo], by linarith only [hStHi]⟩)
  have hMul1Eq : numerical32 (eff.mul .one) = numerical32 eff := by
    have hRne := binary32_mul_roundNearestEven eff .one hEffFin hOneFin hMul1.1
    rw [hOneVal, Rat.cast_one, mul_one, roundNearestEven_exact32 eff hEffFin] at hRne
    exact Rat.cast_injective hRne
  have hAdd1 := binary32_rounded_add .zero (eff.mul .one) hZFin hMul1.1
    (by
      rw [hZVal, zero_add, hMul1Eq, abs_le]
      exact ⟨by linarith only [hStLo], by linarith only [hStHi]⟩)
  have hAdd1Eq : numerical32 (Binary32.zero.add (eff.mul .one)) = numerical32 eff := by
    have hRne := binary32_add_roundNearestEven .zero (eff.mul .one) hZFin hMul1.1 hAdd1.1
    rw [hZVal, Rat.cast_zero, zero_add, roundNearestEven_exact32 (eff.mul .one) hMul1.1] at hRne
    exact (Rat.cast_injective hRne).trans hMul1Eq
  have hPosEq : twoStepBiasNewConst = Binary32.zero.add (eff.mul .one) := by
    rw [twoStepBiasNewConst_eq_biasStepFormula]
    dsimp only [biasStepFormula]
    rw [hTdPos, hG0Pos, hV0Pos, hU0Pos, hLin0, hDb0, hb0Form, hNotOver]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb0Eq]
    exact (saturate32_exact defaultWeightBound.negate defaultWeightBound _ hLoFin hHiFin
      (by rw [hLoVal, defaultWeightBound_val]; norm_num)).2.2.2.2.2.2.2
      hAdd1.1 (by rw [hLoVal, hAdd1Eq]; linarith only [hStLo])
      (by rw [defaultWeightBound_val, hAdd1Eq]; linarith only [hStHi])
  have hMulN := binary32_rounded_mul eff Binary32.one.negate hEffFin hNegOneFin
    (by rw [hNegOneVal, mul_neg_one, abs_neg, abs_le]
        exact ⟨by linarith only [hStLo], by linarith only [hStHi]⟩)
  have hMulNRel : |numerical32 (eff.mul Binary32.one.negate) - (-numerical32 eff)| ≤
      1 / 10000 := by
    have hRel := binary32_mul_relative eff Binary32.one.negate hEffFin hNegOneFin hMulN.1
    rw [hNegOneVal, mul_neg_one] at hRel
    have hAbs : |-numerical32 eff| ≤ 1 := by
      rw [abs_neg, abs_le]; exact ⟨by linarith only [hStLo], by linarith only [hStHi]⟩
    have hTiny : (1 : ℚ) / 2 ^ 150 ≤ 1 / 20000 := by norm_num
    linarith only [hRel, hAbs, hTiny]
  have hMulNB := abs_le.mp hMulNRel
  have hMulNLo : (-8 / 100 : ℚ) < numerical32 (eff.mul Binary32.one.negate) := by
    linarith only [hMulNB.1, hStHi]
  have hMulNHi : numerical32 (eff.mul Binary32.one.negate) < -(1 / 65 : ℚ) := by
    linarith only [hMulNB.2, hStLo]
  have hAddN := binary32_rounded_add .zero (eff.mul Binary32.one.negate) hZFin hMulN.1
    (by
      rw [hZVal, zero_add, abs_le]
      exact ⟨by linarith only [hMulNLo], by linarith only [hMulNHi]⟩)
  have hAddNEq : numerical32 (Binary32.zero.add (eff.mul Binary32.one.negate)) =
      numerical32 (eff.mul Binary32.one.negate) := by
    have hRne := binary32_add_roundNearestEven .zero (eff.mul Binary32.one.negate)
      hZFin hMulN.1 hAddN.1
    rw [hZVal, Rat.cast_zero, zero_add,
      roundNearestEven_exact32 (eff.mul Binary32.one.negate) hMulN.1] at hRne
    exact Rat.cast_injective hRne
  have hNegEq : twoStepBiasNegConst = Binary32.zero.add (eff.mul Binary32.one.negate) := by
    dsimp only [twoStepBiasNegConst, biasStepFormula]
    rw [hTdNeg, hG0Neg, hV0Neg, hU0Neg, hLin0, hDb0, hb0Form, hNotOver]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb0Eq]
    exact (saturate32_exact defaultWeightBound.negate defaultWeightBound _ hLoFin hHiFin
      (by rw [hLoVal, defaultWeightBound_val]; norm_num)).2.2.2.2.2.2.2
      hAddN.1 (by rw [hLoVal, hAddNEq]; linarith only [hMulNLo])
      (by rw [defaultWeightBound_val, hAddNEq]; linarith only [hMulNHi])
  have hMulNHi64 : numerical32 (eff.mul Binary32.one.negate) < -(1 / 64 : ℚ) := by
    have hStLo32 : (1 / 33 : ℚ) < numerical32 eff := by
      apply (Rat.cast_lt (K := ℝ)).mp; push_cast; linarith only [hExpLnALo, hStB.1]
    linarith only [hMulNB.2, hStLo32]
  rw [hPosEq, hNegEq]
  exact ⟨hAdd1.1, by rw [hAdd1Eq]; exact hStLo, by rw [hAdd1Eq]; linarith only [hStHi],
    hAddN.1, by rw [hAddNEq]; linarith only [hMulNLo], by rw [hAddNEq]; exact hMulNHi64⟩

private theorem twoStepBias_order_facts :
    Binary32.zero.less twoStepBiasNewConst = true ∧
    twoStepBiasNewConst.less .zero = false ∧
    twoStepBiasNewConst.less twoStepBiasNewConst = false ∧
    twoStepBiasNegConst.less .zero = true ∧
    Binary32.zero.less twoStepBiasNegConst = false ∧
    Binary32.zero.less .zero = false ∧
    twoStepBiasNegConst.less twoStepBiasNegConst = false := by
  rcases twoStepBias_bounds with ⟨hPFin, hPLo, _, hNFin, _, hNHi⟩
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · rw [numerical32_less _ _ hZFin hPFin, hZVal]; exact decide_eq_true (by linarith only [hPLo])
  · rw [numerical32_less _ _ hPFin hZFin, hZVal]; exact decide_eq_false (by linarith only [hPLo])
  · rw [numerical32_less _ _ hPFin hPFin]; exact decide_eq_false (lt_irrefl _)
  · rw [numerical32_less _ _ hNFin hZFin, hZVal]; exact decide_eq_true (by linarith only [hNHi])
  · rw [numerical32_less _ _ hZFin hNFin, hZVal]; exact decide_eq_false (by linarith only [hNHi])
  · rw [numerical32_less _ _ hNFin hNFin]; exact decide_eq_false (lt_irrefl _)

private theorem twoStepBias_tie_facts (w : WireInterface) :
    selectTie32 (Config.forWire w) twoStepBiasNewConst twoStepBiasNewConst = true ∧
    selectTie32 (Config.forWire w) .zero twoStepBiasNewConst = false ∧
    selectTie32 (Config.forWire w) .zero .zero = true ∧
    selectTie32 (Config.forWire w) twoStepBiasNegConst .zero = false := by
  rcases twoStepBias_bounds with ⟨hPFin, hPLo, hPHi, hNFin, hNLo, hNHi⟩
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  have hTieVal := defaultTieWindow_val
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [selectTie32_iff w _ _ hPFin hPFin]
    have hSubFin : (twoStepBiasNewConst.sub twoStepBiasNewConst).Finite :=
      binary32_sub_finite_of_small _ _ hPFin hPFin (by simp)
    have hSub0 : numerical32 (twoStepBiasNewConst.sub twoStepBiasNewConst) = 0 := by
      have hRne := binary32_sub_roundNearestEven _ _ hPFin hPFin hSubFin
      rw [sub_self, ← Rat.cast_zero, ← hZVal, roundNearestEven_exact32 .zero hZFin] at hRne
      exact (Rat.cast_injective hRne).trans hZVal
    rw [hSub0, hTieVal]
    exact ⟨hSubFin, by norm_num, by norm_num⟩
  · rw [Bool.eq_false_iff]
    intro hT
    rcases (selectTie32_iff w .zero twoStepBiasNewConst hZFin hPFin).mp hT with
      ⟨hSubFin, _, hLe⟩
    have hSubEq : numerical32 (twoStepBiasNewConst.sub .zero) =
        numerical32 twoStepBiasNewConst := by
      have hRne := binary32_sub_roundNearestEven _ _ hPFin hZFin hSubFin
      rw [hZVal, Rat.cast_zero, sub_zero, roundNearestEven_exact32 _ hPFin] at hRne
      exact Rat.cast_injective hRne
    rw [hSubEq, hTieVal] at hLe
    linarith only [hPLo, hLe]
  · unfold selectTie32 Config.forWire
    dsimp only
    decide
  · rw [Bool.eq_false_iff]
    intro hT
    rcases (selectTie32_iff w twoStepBiasNegConst .zero hNFin hZFin).mp hT with
      ⟨hSubFin, _, hLe⟩
    have hSubRel := binary32_sub_relative .zero twoStepBiasNegConst hZFin hNFin hSubFin
    rw [hZVal, zero_sub] at hSubRel
    have hErr : |numerical32 (Binary32.zero.sub twoStepBiasNegConst) -
        (-numerical32 twoStepBiasNegConst)| ≤ 1 / 1000 := by
      have hAbs : |-numerical32 twoStepBiasNegConst| ≤ 1 := by
        rw [abs_neg, abs_le]; exact ⟨by linarith only [hNLo], by linarith only [hNHi]⟩
      have hTiny : (1 : ℚ) / 2 ^ 150 ≤ 1 / 2000 := by norm_num
      linarith only [hSubRel, hAbs, hTiny]
    have hLoB := (abs_le.mp hErr).1
    rw [hTieVal] at hLe
    linarith only [hLoB, hNHi, hLe]

private theorem selectActionRaw_rng (ops : R2A2CapOps) (w : WireInterface) (cfg : Config)
    (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256) :
    (selectActionRawCosted ops cfg qVals mask rng).val.2 = Rng.advance 2 rng := by
  unfold selectActionRawCosted pickFromArray Rng.Xoshiro256.nextF64 Rng.advance
  simp only [costedBind_val, CostedWith.op_val]
  split <;> (split <;> rfl)

private theorem initRandomWeights_rng (ops : R2A2CapOps) (count : Nat) (rng : Rng.Xoshiro256) :
    (initRandomWeights ops count rng).2 = Rng.advance count rng := by
  have hRec : ∀ (rem i : Nat) (arr : Array Binary32) (r : Rng.Xoshiro256),
      (foldNatRec rem i (arr, r) fun acc _ =>
        let (wt, nextRng) := smallInitWeight ops acc.2
        (acc.1.push wt, nextRng)).2 = Rng.advance rem r := by
    intro rem
    induction rem with
    | zero => intro i arr r; rfl
    | succ rem ih =>
      intro i arr r
      unfold foldNatRec smallInitWeight Rng.Xoshiro256.nextF64 Rng.advance
      exact ih (i + 1) _ r.next.2
  unfold initRandomWeights foldNat
  exact hRec count 0 (Array.mkEmpty count) rng

private theorem agentState_initialWith_rng (ops : R2A2CapOps) (w : WireInterface)
    (cfg : Config) (seed : UInt64) :
    (AgentState.initialWith ops w cfg seed).rng =
      Rng.advance (cfg.bankSize * (cfg.fanIn / 2) + cfg.bankSize * (cfg.fanIn / 2))
        (Rng.Xoshiro256.seed seed) := by
  unfold AgentState.initialWith
  dsimp only
  rw [initRandomWeights_rng, initRandomWeights_rng, ← Rng.advance_add]

private theorem r2a2CapInit_rng (w : WireInterface) (seed : UInt64) :
    (r2a2CapWireFactory.init w seed).rng = Rng.advance 1024 (Rng.Xoshiro256.seed seed) := by
  rw [r2a2CapWireFactory_init_eq]
  unfold AgentState.initial
  rw [agentState_initialWith_rng]
  exact congrArg (fun n => Rng.advance n (Rng.Xoshiro256.seed seed))
    (by unfold Config.forWire; dsimp only)

private theorem r2a2CapStep_early_rng (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface)
    (hLt : state.stepCount + 1 < state.cfg.maturity) (hAcc : state.gtAccrual = .zero) :
    (r2a2CapStep w state percept).2.rng = Rng.advance 2 state.rng := by
  rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
  unfold stepCoreCosted stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  let obs := (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps state obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps state obs fwd.1).val
  let sel := (selectActionRawCosted defaultR2A2CapOps state.cfg qVals percept.available
    state.rng).val
  let act := if percept.available.allowed[sel.1] = true then sel.1
    else percept.available.firstLegal
  let qAct := getB32 qVals act.val
  let st1 : AgentState w := { state with rng := sel.2 }
  let st2 := (match st1.prev with
    | none => CostedWith.pure (σ := R2A2CapSite) st1
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp
          (applyRewNorm defaultR2A2CapOps st1.cfg st1.sigmaR
            (admitOp defaultR2A2CapOps percept.reward)))
        fun rn =>
          learnFromPrevCosted defaultR2A2CapOps { st1 with sigmaR := rn.1 } pr rn.2 qAct).val
  let st3 := (updateUtilitiesCosted defaultR2A2CapOps st2 fwd.1).val
  have hSt2Props : st2.rng = sel.2 ∧ st2.cfg = state.cfg ∧ st2.stepCount = state.stepCount ∧
      st2.gtAccrual = .zero := by
    dsimp only [st2]
    cases hP : st1.prev with
    | none =>
      simp only [CostedWith.pure_val]
      exact ⟨rfl, rfl, rfl, hAcc⟩
    | some pr =>
      unfold learnFromPrevCosted
      simp only [costedBind_val, CostedWith.op_val]
      exact ⟨rfl, rfl, rfl, hAcc⟩
  have hSt3Props : st3.rng = sel.2 ∧ st3.cfg = state.cfg ∧ st3.stepCount = state.stepCount ∧
      st3.gtAccrual = .zero := by
    dsimp only [st3]
    unfold updateUtilitiesCosted
    simp only [costedBind_val, CostedWith.op_val]
    exact hSt2Props
  have hNotLe : ¬ st3.cfg.maturity ≤ st3.stepCount + 1 := by
    rw [hSt3Props.2.1, hSt3Props.2.2.1]
    omega
  have hAdmitZero : (⟨admitWord32 Binary32.zero.bits⟩ : Binary32) = .zero := by decide
  have hZeroLess : Binary32.zero.less Binary32.one = true := by decide
  have hGtRng : (applyGtReplacementCosted defaultR2A2CapOps
      { st3 with stepCount := st3.stepCount + 1 }).val.1.rng = sel.2 := by
    unfold applyGtReplacementCosted admitOp defaultR2A2CapOps
    simp only [CostedWith.ite_val, CostedWith.op_val, hNotLe, hSt3Props.2.2.2, hAdmitZero,
      hZeroLess, ↓reduceIte]
    exact hSt3Props.1
  change (applyGtReplacementCosted defaultR2A2CapOps
    { st3 with stepCount := st3.stepCount + 1 }).val.1.rng = _
  rw [hGtRng]
  exact selectActionRaw_rng defaultR2A2CapOps w state.cfg qVals percept.available state.rng

def r2a2CapGreedySeed : UInt64 := 0

private theorem r2a2CapGreedySeed_advance_1028 :
    Rng.advance 1028 (Rng.Xoshiro256.seed r2a2CapGreedySeed) =
      ⟨0x5df1724108e628ec, 0x08e2defc7648275c, 0x472e9efe08e3eb6e, 0x75795df34cd43357⟩ := by
  have h0 : Rng.Xoshiro256.seed r2a2CapGreedySeed =
      ⟨0x6e789e6aa1b965f4, 0x06c45d188009454f, 0xf88bb8a8724c81ec, 0x1b39896a51a8749b⟩ := by
    decide
  have h1 : Rng.advance 64
      ⟨0x6e789e6aa1b965f4, 0x06c45d188009454f, 0xf88bb8a8724c81ec, 0x1b39896a51a8749b⟩ =
      ⟨0xd001ddc059e00f12, 0x1d8ae15d28c62c9b, 0x56f9cf053f8fc677, 0x629bcd7d3f03e3f7⟩ := by
    decide
  have h2 : Rng.advance 64
      ⟨0xd001ddc059e00f12, 0x1d8ae15d28c62c9b, 0x56f9cf053f8fc677, 0x629bcd7d3f03e3f7⟩ =
      ⟨0xc2aedc66f984dd23, 0xcd3c092116451308, 0x5fdabd01ff0e8207, 0x935aefae670973be⟩ := by
    decide
  have h3 : Rng.advance 64
      ⟨0xc2aedc66f984dd23, 0xcd3c092116451308, 0x5fdabd01ff0e8207, 0x935aefae670973be⟩ =
      ⟨0xdbcab1eac211ebca, 0x1ac25f0290a9b336, 0xe5e80f17ac91b87d, 0x0924ffdbf6f3cee3⟩ := by
    decide
  have h4 : Rng.advance 64
      ⟨0xdbcab1eac211ebca, 0x1ac25f0290a9b336, 0xe5e80f17ac91b87d, 0x0924ffdbf6f3cee3⟩ =
      ⟨0x419be3461d85c99b, 0xdbd056a11d544809, 0x184c42b53e35400b, 0x960942f56a83264b⟩ := by
    decide
  have h5 : Rng.advance 64
      ⟨0x419be3461d85c99b, 0xdbd056a11d544809, 0x184c42b53e35400b, 0x960942f56a83264b⟩ =
      ⟨0xb12635a5fa92ee63, 0xb5e7580a2d1d1335, 0x6fc44cd42503265e, 0x8385b500937923a4⟩ := by
    decide
  have h6 : Rng.advance 64
      ⟨0xb12635a5fa92ee63, 0xb5e7580a2d1d1335, 0x6fc44cd42503265e, 0x8385b500937923a4⟩ =
      ⟨0xe14f6b8f48dae481, 0x9706947064f3c0a2, 0x7b970b6cfe2d1041, 0x851997638150f381⟩ := by
    decide
  have h7 : Rng.advance 64
      ⟨0xe14f6b8f48dae481, 0x9706947064f3c0a2, 0x7b970b6cfe2d1041, 0x851997638150f381⟩ =
      ⟨0x1c04659230219f1b, 0x2a34ab5ca1cb4d71, 0xc708df7c8c982c31, 0x5ab76b2b7ba9c944⟩ := by
    decide
  have h8 : Rng.advance 64
      ⟨0x1c04659230219f1b, 0x2a34ab5ca1cb4d71, 0xc708df7c8c982c31, 0x5ab76b2b7ba9c944⟩ =
      ⟨0xd82aca7ad460a841, 0xba49e70f07a2fa9a, 0x7f0d2ddc552d66ab, 0x999765c69fba1df9⟩ := by
    decide
  have h9 : Rng.advance 64
      ⟨0xd82aca7ad460a841, 0xba49e70f07a2fa9a, 0x7f0d2ddc552d66ab, 0x999765c69fba1df9⟩ =
      ⟨0xa346669df1c9e408, 0xcf0976d2ab1f20ca, 0xb05a3b195d5d35b7, 0x546d996ed526d502⟩ := by
    decide
  have h10 : Rng.advance 64
      ⟨0xa346669df1c9e408, 0xcf0976d2ab1f20ca, 0xb05a3b195d5d35b7, 0x546d996ed526d502⟩ =
      ⟨0x6c80f18b1121c987, 0x94152e4a311e75e3, 0x4827ffea44d3b043, 0x704a56cd8c5ca870⟩ := by
    decide
  have h11 : Rng.advance 64
      ⟨0x6c80f18b1121c987, 0x94152e4a311e75e3, 0x4827ffea44d3b043, 0x704a56cd8c5ca870⟩ =
      ⟨0xec7445fc3ed2fe38, 0xc575adab7ae7f8e1, 0x27beb498054da1b5, 0x3a2835e1ae6402f7⟩ := by
    decide
  have h12 : Rng.advance 64
      ⟨0xec7445fc3ed2fe38, 0xc575adab7ae7f8e1, 0x27beb498054da1b5, 0x3a2835e1ae6402f7⟩ =
      ⟨0xd4674f814654965b, 0x176757d2669f0e37, 0x6e0a628f50252af3, 0xe0cb708dce570c14⟩ := by
    decide
  have h13 : Rng.advance 64
      ⟨0xd4674f814654965b, 0x176757d2669f0e37, 0x6e0a628f50252af3, 0xe0cb708dce570c14⟩ =
      ⟨0xf62b2df28278a1e6, 0xfbc321341106595f, 0xd2db669a679e77ef, 0x74a7c8e4c6e35725⟩ := by
    decide
  have h14 : Rng.advance 64
      ⟨0xf62b2df28278a1e6, 0xfbc321341106595f, 0xd2db669a679e77ef, 0x74a7c8e4c6e35725⟩ =
      ⟨0x2dcf537f7d7a31df, 0x3b8b9750491ea85b, 0x80fd661b76788418, 0x5267d12610065687⟩ := by
    decide
  have h15 : Rng.advance 64
      ⟨0x2dcf537f7d7a31df, 0x3b8b9750491ea85b, 0x80fd661b76788418, 0x5267d12610065687⟩ =
      ⟨0x49a193c95e82292b, 0x40b348c683e3dab4, 0x8d351bbdc4e89769, 0xe86450d2861ea8ed⟩ := by
    decide
  have h16 : Rng.advance 64
      ⟨0x49a193c95e82292b, 0x40b348c683e3dab4, 0x8d351bbdc4e89769, 0xe86450d2861ea8ed⟩ =
      ⟨0x4d98b61dc3b443eb, 0x3dba64704ce7da98, 0xb4676ff0ecf20d08, 0x184ebc0dda65e791⟩ := by
    decide
  have h17 : Rng.advance 4
      ⟨0x4d98b61dc3b443eb, 0x3dba64704ce7da98, 0xb4676ff0ecf20d08, 0x184ebc0dda65e791⟩ =
      ⟨0x5df1724108e628ec, 0x08e2defc7648275c, 0x472e9efe08e3eb6e, 0x75795df34cd43357⟩ := by
    decide
  have hStep : ∀ (a b : Nat) (r r1 r2 : Rng.Xoshiro256),
      Rng.advance a r = r1 → Rng.advance b r1 = r2 → Rng.advance (a + b) r = r2 := by
    intro a b r r1 r2 ha hb
    rw [Rng.advance_add, ha, hb]
  rw [h0]
  have s128 := hStep 64 64 _ _ _ h1 h2
  have s192 := hStep 128 64 _ _ _ s128 h3
  have s256 := hStep 192 64 _ _ _ s192 h4
  have s320 := hStep 256 64 _ _ _ s256 h5
  have s384 := hStep 320 64 _ _ _ s320 h6
  have s448 := hStep 384 64 _ _ _ s384 h7
  have s512 := hStep 448 64 _ _ _ s448 h8
  have s576 := hStep 512 64 _ _ _ s512 h9
  have s640 := hStep 576 64 _ _ _ s576 h10
  have s704 := hStep 640 64 _ _ _ s640 h11
  have s768 := hStep 704 64 _ _ _ s704 h12
  have s832 := hStep 768 64 _ _ _ s768 h13
  have s896 := hStep 832 64 _ _ _ s832 h14
  have s960 := hStep 896 64 _ _ _ s896 h15
  have s1024 := hStep 960 64 _ _ _ s960 h16
  exact hStep 1024 4 _ _ _ s1024 h17

private theorem r2a2CapGreedySeed_not_explore :
    (Rng.advance 1028 (Rng.Xoshiro256.seed r2a2CapGreedySeed)).nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps defaultEpsilon)) = false := by
  rw [r2a2CapGreedySeed_advance_1028]
  unfold admitOp defaultR2A2CapOps
  decide

private theorem selectAction_pos_eq (w : WireInterface)
    (qVals : Array Binary32) (a0 : Fin w.iface.maxActions.word.toNat)
    (rng : Rng.Xoshiro256)
    (hGreedy : rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps defaultEpsilon)) = false)
    (hA0 : getB32 qVals a0.val = twoStepBiasNewConst)
    (hOther : ∀ i, i < w.iface.maxActions.word.toNat → i ≠ a0.val → getB32 qVals i = .zero) :
    (selectActionRawCosted defaultR2A2CapOps (Config.forWire w) qVals
      (ActionMask.all w.iface.maxActions) rng).val.1 = a0 := by
  let mask := ActionMask.all w.iface.maxActions
  have hFacts := twoStepBias_order_facts
  have hTies := twoStepBias_tie_facts w
  have hFirst : (firstLegalCosted mask).val.val < w.iface.maxActions.word.toNat :=
    (firstLegalCosted mask).val.isLt
  have hBestStep : ∀ (rem i : Nat) (best : Binary32),
      i + rem = w.iface.maxActions.word.toNat →
      (best = twoStepBiasNewConst ∨ best = .zero) →
      (a0.val < i → best = twoStepBiasNewConst) →
      foldNatRec rem i best (fun b k =>
        if h : k < w.iface.maxActions.word.toNat then
          if mask.allowed[(⟨k, h⟩ : Fin w.iface.maxActions.word.toNat)] = true then
            if b.less (getB32 qVals k) then getB32 qVals k else b
          else b
        else b) = twoStepBiasNewConst := by
    intro rem
    induction rem with
    | zero =>
      intro i best hSum _ hGot
      unfold foldNatRec
      exact hGot (by have := a0.isLt; omega)
    | succ rem ih =>
      intro i best hSum hDom hGot
      unfold foldNatRec
      dsimp only
      have hiLt : i < w.iface.maxActions.word.toNat := by omega
      have hAllow : mask.allowed[(⟨i, hiLt⟩ : Fin w.iface.maxActions.word.toNat)] = true :=
        ActionMask.all_legal ⟨i, hiLt⟩
      simp only [hiLt, ↓reduceDIte, hAllow, ↓reduceIte]
      by_cases hEq : i = a0.val
      · have hQi : getB32 qVals i = twoStepBiasNewConst := by rw [hEq]; exact hA0
        rw [hQi]
        rcases hDom with hB | hB
        · simp only [hB, hFacts.2.2.1, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inl rfl) (fun _ => rfl)
        · simp only [hB, hFacts.1, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inl rfl) (fun _ => rfl)
      · rw [hOther i hiLt hEq]
        rcases hDom with hB | hB
        · simp only [hB, hFacts.2.1, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inl rfl) (fun _ => rfl)
        · simp only [hB, hFacts.2.2.2.2.2.1, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inr rfl) (fun hLt =>
            False.elim (by
              have hA0Lt : a0.val < i := by omega
              have hContra := hGot hA0Lt
              rw [hB] at hContra
              have hPos := hFacts.1
              rw [← hContra, hFacts.2.2.2.2.2.1] at hPos
              exact Bool.false_ne_true hPos))
  have hQMax :
      foldNatRec w.iface.maxActions.word.toNat 0 (getB32 qVals (firstLegalCosted mask).val.val)
        (fun b k =>
          if h : k < w.iface.maxActions.word.toNat then
            if mask.allowed[(⟨k, h⟩ : Fin w.iface.maxActions.word.toNat)] = true then
              if b.less (getB32 qVals k) then getB32 qVals k else b
            else b
          else b) = twoStepBiasNewConst := by
    refine hBestStep w.iface.maxActions.word.toNat 0 _ (Nat.zero_add _) ?_ (fun h => by omega)
    by_cases hEq : (firstLegalCosted mask).val.val = a0.val
    · left; rw [hEq]; exact hA0
    · right; exact hOther _ hFirst hEq
  have hTiedStep : ∀ (rem i : Nat)
      (acc : Array (Fin w.iface.maxActions.word.toNat) ×
        Array (Fin w.iface.maxActions.word.toNat)),
      i + rem = w.iface.maxActions.word.toNat →
      (∀ x ∈ acc.1.toList, x = a0) →
      (a0.val < i → 0 < acc.1.size) →
      let out := foldNatRec rem i acc (fun (tAcc, lAcc) k =>
        if h : k < w.iface.maxActions.word.toNat then
          let a : Fin w.iface.maxActions.word.toNat := ⟨k, h⟩
          if mask.allowed[a] = true then
            let tAcc' := if selectTieOp defaultR2A2CapOps (Config.forWire w)
                (getB32 qVals k) twoStepBiasNewConst then tAcc.push a else tAcc
            (tAcc', lAcc.push a)
          else (tAcc, lAcc)
        else (tAcc, lAcc))
      0 < out.1.size ∧ ∀ x ∈ out.1.toList, x = a0 := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hSum hAll hPos
      unfold foldNatRec
      exact ⟨hPos (by have := a0.isLt; omega), hAll⟩
    | succ rem ih =>
      intro i acc hSum hAll hPos
      unfold foldNatRec
      dsimp only
      have hiLt : i < w.iface.maxActions.word.toNat := by omega
      have hAllow : mask.allowed[(⟨i, hiLt⟩ : Fin w.iface.maxActions.word.toNat)] = true :=
        ActionMask.all_legal ⟨i, hiLt⟩
      simp only [hiLt, ↓reduceDIte, hAllow, ↓reduceIte]
      by_cases hEq : i = a0.val
      · have hFinEq : (⟨i, hiLt⟩ : Fin w.iface.maxActions.word.toNat) = a0 := Fin.ext hEq
        have hTie : selectTieOp defaultR2A2CapOps (Config.forWire w) (getB32 qVals i)
            twoStepBiasNewConst = true := by
          change selectTie32 (Config.forWire w) (getB32 qVals i) twoStepBiasNewConst = true
          rw [hEq, hA0]
          exact hTies.1
        simp only [hTie, ↓reduceIte]
        refine ih (i + 1) _ (by omega) ?_ (fun _ => by simp [Array.size_push])
        intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx1 | hx2
        · exact hAll x hx1
        · exact hx2.trans hFinEq
      · have hTie : selectTieOp defaultR2A2CapOps (Config.forWire w) (getB32 qVals i)
            twoStepBiasNewConst = false := by
          change selectTie32 (Config.forWire w) (getB32 qVals i) twoStepBiasNewConst = false
          rw [hOther i hiLt hEq]
          exact hTies.2.1
        simp only [hTie, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) _ (by omega) hAll (fun hLt => hPos (by omega))
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val, foldNatCosted_val, foldNat]
  let qMax := foldNatRec w.iface.maxActions.word.toNat 0
    (getB32 qVals (firstLegalCosted mask).val.val) (fun b k =>
      if h : k < w.iface.maxActions.word.toNat then
        if mask.allowed[(⟨k, h⟩ : Fin w.iface.maxActions.word.toNat)] = true then
          if b.less (getB32 qVals k) then getB32 qVals k else b
        else b
      else b)
  let tl := foldNatRec w.iface.maxActions.word.toNat 0 (#[], #[]) (fun (tAcc, lAcc) k =>
    if h : k < w.iface.maxActions.word.toNat then
      let a : Fin w.iface.maxActions.word.toNat := ⟨k, h⟩
      if mask.allowed[a] = true then
        let tAcc' := if selectTieOp defaultR2A2CapOps (Config.forWire w)
            (getB32 qVals k) qMax then tAcc.push a else tAcc
        (tAcc', lAcc.push a)
      else (tAcc, lAcc)
    else (tAcc, lAcc))
  change (if rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps (Config.forWire w).epsilon)) then
    pickFromArray tl.2 (firstLegalCosted mask).val rng.nextF64.2
  else
    pickFromArray tl.1 (firstLegalCosted mask).val rng.nextF64.2).1 = a0
  have hQMax' : qMax = twoStepBiasNewConst := hQMax
  have hEps : (Config.forWire w).epsilon = defaultEpsilon := rfl
  rw [hEps, hGreedy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hTied : 0 < tl.1.size ∧ ∀ x ∈ tl.1.toList, x = a0 := by
    dsimp only [tl]
    rw [hQMax']
    exact hTiedStep w.iface.maxActions.word.toNat 0 (#[], #[]) (Nat.zero_add _)
      (fun _ h => by simp at h) (fun h => by omega)
  unfold pickFromArray
  simp only [hTied.1, ↓reduceDIte]
  exact hTied.2 _ (Array.getElem_mem_toList _)

private theorem selectAction_neg_ne (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    (qVals : Array Binary32) (a0 : Fin w.iface.maxActions.word.toNat)
    (rng : Rng.Xoshiro256)
    (hGreedy : rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps defaultEpsilon)) = false)
    (hA0 : getB32 qVals a0.val = twoStepBiasNegConst)
    (hOther : ∀ i, i < w.iface.maxActions.word.toNat → i ≠ a0.val → getB32 qVals i = .zero) :
    (selectActionRawCosted defaultR2A2CapOps (Config.forWire w) qVals
      (ActionMask.all w.iface.maxActions) rng).val.1 ≠ a0 := by
  let mask := ActionMask.all w.iface.maxActions
  have hFacts := twoStepBias_order_facts
  have hTies := twoStepBias_tie_facts w
  have hFirst : (firstLegalCosted mask).val.val < w.iface.maxActions.word.toNat :=
    (firstLegalCosted mask).val.isLt
  obtain ⟨b0, hb0Lt, hb0Ne⟩ : ∃ b0 : Nat, b0 < w.iface.maxActions.word.toNat ∧ b0 ≠ a0.val := by
    by_cases h0 : a0.val = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, fun h => h0 h.symm⟩
  have hBestStep : ∀ (rem i : Nat) (best : Binary32),
      i + rem = w.iface.maxActions.word.toNat →
      (best = twoStepBiasNegConst ∨ best = .zero) →
      (b0 < i → best = .zero) →
      foldNatRec rem i best (fun b k =>
        if h : k < w.iface.maxActions.word.toNat then
          if mask.allowed[(⟨k, h⟩ : Fin w.iface.maxActions.word.toNat)] = true then
            if b.less (getB32 qVals k) then getB32 qVals k else b
          else b
        else b) = .zero := by
    intro rem
    induction rem with
    | zero =>
      intro i best hSum _ hGot
      unfold foldNatRec
      exact hGot (by omega)
    | succ rem ih =>
      intro i best hSum hDom hGot
      unfold foldNatRec
      dsimp only
      have hiLt : i < w.iface.maxActions.word.toNat := by omega
      have hAllow : mask.allowed[(⟨i, hiLt⟩ : Fin w.iface.maxActions.word.toNat)] = true :=
        ActionMask.all_legal ⟨i, hiLt⟩
      simp only [hiLt, ↓reduceDIte, hAllow, ↓reduceIte]
      by_cases hEq : i = a0.val
      · have hQi : getB32 qVals i = twoStepBiasNegConst := by rw [hEq]; exact hA0
        rw [hQi]
        rcases hDom with hB | hB
        · simp only [hB, hFacts.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inl rfl) (fun hLt =>
            False.elim (by
              have hb0I : b0 < i := by omega
              have hContra := hGot hb0I
              rw [hB] at hContra
              have hNeg := hFacts.2.2.2.1
              rw [hContra, hFacts.2.2.2.2.2.1] at hNeg
              exact Bool.false_ne_true hNeg))
        · simp only [hB, hFacts.2.2.2.2.1, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inr rfl) (fun _ => rfl)
      · rw [hOther i hiLt hEq]
        rcases hDom with hB | hB
        · simp only [hB, hFacts.2.2.2.1, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inr rfl) (fun _ => rfl)
        · simp only [hB, hFacts.2.2.2.2.2.1, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ (by omega) (Or.inr rfl) (fun _ => rfl)
  have hQMax :
      foldNatRec w.iface.maxActions.word.toNat 0 (getB32 qVals (firstLegalCosted mask).val.val)
        (fun b k =>
          if h : k < w.iface.maxActions.word.toNat then
            if mask.allowed[(⟨k, h⟩ : Fin w.iface.maxActions.word.toNat)] = true then
              if b.less (getB32 qVals k) then getB32 qVals k else b
            else b
          else b) = .zero := by
    refine hBestStep w.iface.maxActions.word.toNat 0 _ (Nat.zero_add _) ?_ (fun h => by omega)
    by_cases hEq : (firstLegalCosted mask).val.val = a0.val
    · left; rw [hEq]; exact hA0
    · right; exact hOther _ hFirst hEq
  have hTiedStep : ∀ (rem i : Nat)
      (acc : Array (Fin w.iface.maxActions.word.toNat) ×
        Array (Fin w.iface.maxActions.word.toNat)),
      i + rem = w.iface.maxActions.word.toNat →
      (∀ x ∈ acc.1.toList, x ≠ a0) →
      (b0 < i → 0 < acc.1.size) →
      let out := foldNatRec rem i acc (fun (tAcc, lAcc) k =>
        if h : k < w.iface.maxActions.word.toNat then
          let a : Fin w.iface.maxActions.word.toNat := ⟨k, h⟩
          if mask.allowed[a] = true then
            let tAcc' := if selectTieOp defaultR2A2CapOps (Config.forWire w)
                (getB32 qVals k) .zero then tAcc.push a else tAcc
            (tAcc', lAcc.push a)
          else (tAcc, lAcc)
        else (tAcc, lAcc))
      0 < out.1.size ∧ ∀ x ∈ out.1.toList, x ≠ a0 := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hSum hAll hPos
      unfold foldNatRec
      exact ⟨hPos (by omega), hAll⟩
    | succ rem ih =>
      intro i acc hSum hAll hPos
      unfold foldNatRec
      dsimp only
      have hiLt : i < w.iface.maxActions.word.toNat := by omega
      have hAllow : mask.allowed[(⟨i, hiLt⟩ : Fin w.iface.maxActions.word.toNat)] = true :=
        ActionMask.all_legal ⟨i, hiLt⟩
      simp only [hiLt, ↓reduceDIte, hAllow, ↓reduceIte]
      by_cases hEq : i = a0.val
      · have hTie : selectTieOp defaultR2A2CapOps (Config.forWire w) (getB32 qVals i) .zero =
            false := by
          change selectTie32 (Config.forWire w) (getB32 qVals i) .zero = false
          rw [hEq, hA0]
          exact hTies.2.2.2
        simp only [hTie, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) _ (by omega) hAll (fun hLt => hPos (by omega))
      · have hTie : selectTieOp defaultR2A2CapOps (Config.forWire w) (getB32 qVals i) .zero =
            true := by
          change selectTie32 (Config.forWire w) (getB32 qVals i) .zero = true
          rw [hOther i hiLt hEq]
          exact hTies.2.2.1
        simp only [hTie, ↓reduceIte]
        refine ih (i + 1) _ (by omega) ?_ (fun _ => by simp [Array.size_push])
        intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx1 | hx2
        · exact hAll x hx1
        · subst hx2
          intro hCon
          exact hEq (congrArg Fin.val hCon)
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val, foldNatCosted_val, foldNat]
  let qMax := foldNatRec w.iface.maxActions.word.toNat 0
    (getB32 qVals (firstLegalCosted mask).val.val) (fun b k =>
      if h : k < w.iface.maxActions.word.toNat then
        if mask.allowed[(⟨k, h⟩ : Fin w.iface.maxActions.word.toNat)] = true then
          if b.less (getB32 qVals k) then getB32 qVals k else b
        else b
      else b)
  let tl := foldNatRec w.iface.maxActions.word.toNat 0 (#[], #[]) (fun (tAcc, lAcc) k =>
    if h : k < w.iface.maxActions.word.toNat then
      let a : Fin w.iface.maxActions.word.toNat := ⟨k, h⟩
      if mask.allowed[a] = true then
        let tAcc' := if selectTieOp defaultR2A2CapOps (Config.forWire w)
            (getB32 qVals k) qMax then tAcc.push a else tAcc
        (tAcc', lAcc.push a)
      else (tAcc, lAcc)
    else (tAcc, lAcc))
  change (if rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps (Config.forWire w).epsilon)) then
    pickFromArray tl.2 (firstLegalCosted mask).val rng.nextF64.2
  else
    pickFromArray tl.1 (firstLegalCosted mask).val rng.nextF64.2).1 ≠ a0
  have hQMax' : qMax = .zero := hQMax
  have hEps : (Config.forWire w).epsilon = defaultEpsilon := rfl
  rw [hEps, hGreedy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hTied : 0 < tl.1.size ∧ ∀ x ∈ tl.1.toList, x ≠ a0 := by
    dsimp only [tl]
    rw [hQMax']
    exact hTiedStep w.iface.maxActions.word.toNat 0 (#[], #[]) (Nat.zero_add _)
      (fun _ h => by simp at h) (fun h => by omega)
  unfold pickFromArray
  simp only [hTied.1, ↓reduceDIte]
  exact hTied.2 _ (Array.getElem_mem_toList _)

private theorem stepCoreUpdate_none_noGt (w : WireInterface) (state : AgentState w)
    (obs feats pPre qPre : Array Binary32) (action : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Rng.Xoshiro256) (rew : Binary32)
    (hPrev : state.prev = none) (hAcc : state.gtAccrual = .zero)
    (hNotLe : ¬ state.cfg.maturity ≤ state.stepCount + 1) :
    let out := (stepCoreUpdateCosted defaultR2A2CapOps w state obs feats pPre qPre
      action qAct rng1 rew).val.2
    out.head = state.head ∧ out.stepCount = state.stepCount + 1 ∧ out.gtAccrual = .zero ∧
    out.sigmaR = state.sigmaR ∧
    out.prev = some (PrevRecord.mk obs feats pPre qPre action qAct) := by
  cases state with
  | mk cfg rng stepCount gtAccrual sigmaR sparse head stats prev =>
    dsimp only at hPrev hAcc hNotLe ⊢
    subst hPrev
    unfold stepCoreUpdateCosted
    simp only [costedBind_val, CostedWith.op_val, CostedWith.pure_val]
    let st1 : AgentState w :=
      AgentState.mk cfg rng1 stepCount gtAccrual sigmaR sparse head stats none
    let st3 := (updateUtilitiesCosted defaultR2A2CapOps st1 feats).val
    have hSt3Head : st3.head = head := by
      dsimp only [st3]; unfold updateUtilitiesCosted
      simp only [costedBind_val, CostedWith.op_val]; rfl
    have hSt3Cfg : st3.cfg = cfg := by
      dsimp only [st3]; unfold updateUtilitiesCosted
      simp only [costedBind_val, CostedWith.op_val]; rfl
    have hSt3Step : st3.stepCount = stepCount := by
      dsimp only [st3]; unfold updateUtilitiesCosted
      simp only [costedBind_val, CostedWith.op_val]; rfl
    have hSt3Acc : st3.gtAccrual = .zero := by
      dsimp only [st3]; unfold updateUtilitiesCosted
      simp only [costedBind_val, CostedWith.op_val]
      exact hAcc
    have hSt3Sig : st3.sigmaR = sigmaR := by
      dsimp only [st3]; unfold updateUtilitiesCosted
      simp only [costedBind_val, CostedWith.op_val]; rfl
    have hNotLe3 : ¬ st3.cfg.maturity ≤ st3.stepCount + 1 := by
      rw [hSt3Cfg, hSt3Step]; exact hNotLe
    have hAdmitZero : (⟨admitWord32 Binary32.zero.bits⟩ : Binary32) = .zero := by decide
    have hZeroLess : Binary32.zero.less Binary32.one = true := by decide
    have hGtEq : (applyGtReplacementCosted defaultR2A2CapOps
        { st3 with stepCount := st3.stepCount + 1 }).val =
        ({ st3 with stepCount := st3.stepCount + 1, gtAccrual := .zero }, none) := by
      unfold applyGtReplacementCosted admitOp defaultR2A2CapOps
      simp only [CostedWith.ite_val, CostedWith.op_val, hNotLe3, hSt3Acc, hAdmitZero,
        hZeroLess, ↓reduceIte]
    change let res := (applyGtReplacementCosted defaultR2A2CapOps
        { st3 with stepCount := st3.stepCount + 1 }).val
      let prevTrip := match res.2 with
        | none => (feats, pPre, qPre)
        | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
      res.1.head = head ∧ res.1.stepCount = stepCount + 1 ∧ res.1.gtAccrual = .zero ∧
      res.1.sigmaR = sigmaR ∧
      some (PrevRecord.mk obs prevTrip.1 prevTrip.2.1 prevTrip.2.2 action qAct) =
        some (PrevRecord.mk obs feats pPre qPre action qAct)
    dsimp only
    rw [hGtEq]
    exact ⟨hSt3Head, by rw [hSt3Step], rfl, hSt3Sig, rfl⟩

private theorem stepCoreUpdate_some_noGt (w : WireInterface) (state : AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat)
    (obs feats pPre qPre : Array Binary32) (action : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Rng.Xoshiro256) (rew : Binary32)
    (hPrev : state.prev = some pr) (hAcc : state.gtAccrual = .zero)
    (hNotLe : ¬ state.cfg.maturity ≤ state.stepCount + 1) :
    let rn := applyRewNorm defaultR2A2CapOps state.cfg state.sigmaR rew
    (stepCoreUpdateCosted defaultR2A2CapOps w state obs feats pPre qPre
      action qAct rng1 rew).val.2.head =
    (learnFromPrevCosted defaultR2A2CapOps { state with rng := rng1, sigmaR := rn.1 }
      pr rn.2 qAct).val.head := by
  cases state with
  | mk cfg rng stepCount gtAccrual sigmaR sparse head stats prev =>
    dsimp only at hPrev hAcc hNotLe ⊢
    subst hPrev
    unfold stepCoreUpdateCosted
    simp only [costedBind_val, CostedWith.op_val]
    let rn := applyRewNorm defaultR2A2CapOps cfg sigmaR rew
    let st1 : AgentState w :=
      AgentState.mk cfg rng1 stepCount gtAccrual rn.1 sparse head stats (some pr)
    let st2 := (learnFromPrevCosted defaultR2A2CapOps st1 pr rn.2 qAct).val
    let st3 := (updateUtilitiesCosted defaultR2A2CapOps st2 feats).val
    have hSt3Head : st3.head = st2.head := by
      dsimp only [st3]; unfold updateUtilitiesCosted; simp only [costedBind_val, CostedWith.op_val]
    have hSt3Cfg : st3.cfg = cfg := by
      dsimp only [st3, st2]; unfold updateUtilitiesCosted learnFromPrevCosted
      simp only [costedBind_val, CostedWith.op_val]; rfl
    have hSt3Step : st3.stepCount = stepCount := by
      dsimp only [st3, st2]; unfold updateUtilitiesCosted learnFromPrevCosted
      simp only [costedBind_val, CostedWith.op_val]; rfl
    have hSt3Acc : st3.gtAccrual = .zero := by
      dsimp only [st3, st2]; unfold updateUtilitiesCosted learnFromPrevCosted
      simp only [costedBind_val, CostedWith.op_val]; exact hAcc
    have hNotLe3 : ¬ st3.cfg.maturity ≤ st3.stepCount + 1 := by
      rw [hSt3Cfg, hSt3Step]; exact hNotLe
    have hAdmitZero : (⟨admitWord32 Binary32.zero.bits⟩ : Binary32) = .zero := by decide
    have hZeroLess : Binary32.zero.less Binary32.one = true := by decide
    change (applyGtReplacementCosted defaultR2A2CapOps
      { st3 with stepCount := st3.stepCount + 1 }).val.1.head = st2.head
    unfold applyGtReplacementCosted admitOp defaultR2A2CapOps
    simp only [CostedWith.ite_val, CostedWith.op_val, hNotLe3, hSt3Acc, hAdmitZero,
      hZeroLess, ↓reduceIte]
    exact hSt3Head

private theorem agentState_initial_beta (w : WireInterface) (seed : UInt64) :
    (AgentState.initial w (Config.forWire w) seed).head.betaLin =
      Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).obsDim)
        (updateBeta32 (Config.forWire w) .linear (Portable.ln defaultAlphaInitLin) .zero) ∧
    (AgentState.initial w (Config.forWire w) seed).head.betaNl =
      Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).bankSize)
        (updateBeta32 (Config.forWire w) .nonlinear (Portable.ln defaultAlphaInitNl) .zero) ∧
    (AgentState.initial w (Config.forWire w) seed).head.betaBias =
      Array.replicate w.iface.maxActions.word.toNat
        (updateBeta32 (Config.forWire w) .bias (Portable.ln defaultAlphaInitBias) .zero) := by
  have hGen : ∀ (cfg : Config),
      (AgentState.initialWith defaultR2A2CapOps w cfg seed).head.betaLin =
        Array.replicate (w.iface.maxActions.word.toNat * cfg.obsDim)
          (updateBeta32 cfg .linear (Portable.ln cfg.alphaInitLin) .zero) ∧
      (AgentState.initialWith defaultR2A2CapOps w cfg seed).head.betaNl =
        Array.replicate (w.iface.maxActions.word.toNat * cfg.bankSize)
          (updateBeta32 cfg .nonlinear (Portable.ln cfg.alphaInitNl) .zero) ∧
      (AgentState.initialWith defaultR2A2CapOps w cfg seed).head.betaBias =
        Array.replicate w.iface.maxActions.word.toNat
          (updateBeta32 cfg .bias (Portable.ln cfg.alphaInitBias) .zero) :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have hLinA : (Config.forWire w).alphaInitLin = defaultAlphaInitLin := by
    unfold Config.forWire; dsimp only
  have hNlA : (Config.forWire w).alphaInitNl = defaultAlphaInitNl := by
    unfold Config.forWire; dsimp only
  have hBiasA : (Config.forWire w).alphaInitBias = defaultAlphaInitBias := by
    unfold Config.forWire; dsimp only
  have h := hGen (Config.forWire w)
  rw [hLinA, hNlA, hBiasA] at h
  exact h

private theorem biasUpdate_eq_biasStepFormula (w : WireInterface) (bInit td : Binary32)
    (hTd : (td.add (((Config.forWire w).gamma.mul .zero).sub .zero)).project ⟨0x43800000⟩ = td) :
    let cfg := Config.forWire w
    (let dBBias := (computeDb defaultR2A2CapOps cfg td Binary32.one .zero .zero).2
     let bBias0 := updateBetaOp defaultR2A2CapOps cfg .bias bInit dBBias
     let aBias0 := stepSizeOp defaultR2A2CapOps bBias0
     let pair :=
       if cfg.etaBias.less aBias0 then
         let scaleBias := admitOp defaultR2A2CapOps (cfg.etaBias.div aBias0)
         (updateBetaOp defaultR2A2CapOps cfg .bias bBias0
           (admitOp defaultR2A2CapOps (Portable.ln scaleBias)),
           admitOp defaultR2A2CapOps (aBias0.mul scaleBias))
       else
         (bBias0, aBias0)
     (Binary32.zero.add (pair.2.mul td)).saturate cfg.weightBound.negate cfg.weightBound) =
    biasStepFormula bInit .zero .zero .zero td .zero .zero := by
  have hOneAbs : (abs32 Binary32.one == Binary32.zero) = false := by decide
  dsimp only
  unfold biasStepFormula computeDb
  simp only [hOneAbs, Bool.false_eq_true, ↓reduceIte,
    admitBy_default, stepSizeBy_default, updateBetaBy_default]
  unfold updateBeta32 Config.betaMaxOf
  unfold Config.forWire at hTd ⊢
  dsimp only at hTd ⊢
  generalize Portable.ln defaultEtaBias = bMax
  rw [hTd]
  split <;> rfl

private theorem agentState_initial_fields (w : WireInterface) (cfg : Config) (seed : UInt64) :
    let s0 := AgentState.initial w cfg seed
    s0.head.wBias = Array.replicate w.iface.maxActions.word.toNat Binary32.zero ∧
    s0.head.wLin = Array.replicate (w.iface.maxActions.word.toNat * cfg.obsDim) Binary32.zero ∧
    s0.head.wNl = Array.replicate (w.iface.maxActions.word.toNat * cfg.bankSize) Binary32.zero ∧
    s0.head.hLin = Array.replicate (w.iface.maxActions.word.toNat * cfg.obsDim) Binary32.zero ∧
    s0.head.hNl = Array.replicate (w.iface.maxActions.word.toNat * cfg.bankSize) Binary32.zero ∧
    s0.head.hBias = Array.replicate w.iface.maxActions.word.toNat Binary32.zero ∧
    s0.head.vBias = Array.replicate w.iface.maxActions.word.toNat Binary32.zero ∧
    s0.sparse.valB = Array.replicate cfg.bankSize Binary32.zero ∧
    s0.sparse.gateB = Array.replicate cfg.bankSize Binary32.zero ∧
    s0.stepCount = 0 ∧ s0.gtAccrual = .zero ∧ s0.sigmaR = .zero ∧ s0.prev = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem getB32_replicate_zero (n i : Nat) :
    getB32 (Array.replicate n Binary32.zero) i = .zero := by
  unfold getB32
  split <;> simp

private theorem learnFromPrev_zero_obs_head (w : WireInterface) (state : AgentState w)
    (pr1 : PrevRecord w.iface.maxActions.word.toNat) (rew bLin0 bNl0 bBias0 : Binary32)
    (hCfg : state.cfg = Config.forWire w)
    (hTdEq : (rew.add (((Config.forWire w).gamma.mul .zero).sub .zero)).project ⟨0x43800000⟩ = rew)
    (hPr1Q : pr1.qVal = .zero)
    (hPr1Obs : ∀ i, getB32 pr1.obs i = .zero)
    (hPr1Feats : ∀ u, IsSignedZero (getB32 pr1.feats u))
    (hBetaLinEq : state.head.betaLin =
      Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).obsDim) bLin0)
    (hBetaNlEq : state.head.betaNl =
      Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).bankSize) bNl0)
    (hBetaBiasPa : getB32 state.head.betaBias pr1.action.val = bBias0)
    (hZeroLin : ∀ i, getB32 state.head.wLin i = .zero)
    (hZeroNl : ∀ i, getB32 state.head.wNl i = .zero)
    (hZeroHBiasPa : getB32 state.head.hBias pr1.action.val = .zero)
    (hZeroVBiasPa : getB32 state.head.vBias pr1.action.val = .zero)
    (hZeroWBiasPa : getB32 state.head.wBias pr1.action.val = .zero)
    (hStepBLin0 : ∀ z, IsSignedZero z → updateBeta32 (Config.forWire w) .linear bLin0 z = bLin0)
    (hStepBNl0 : ∀ z, IsSignedZero z → updateBeta32 (Config.forWire w) .nonlinear bNl0 z = bNl0)
    (hStepBLin0Fin : (stepSize32 bLin0).Finite)
    (hStepBNl0Fin : (stepSize32 bNl0).Finite)
    (hAiTdLinFin : ((admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps bLin0).mul Binary32.one)).mul rew).Finite)
    (hAiTdNlFin : ((admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps bNl0).mul Binary32.one)).mul rew).Finite) :
    let hd2 := (learnFromPrevCosted defaultR2A2CapOps state pr1 rew .zero).val.head
    (∀ i, getB32 hd2.wLin i = .zero) ∧
    (∀ i, getB32 hd2.wNl i = .zero) ∧
    hd2.wBias = setB32 state.head.wBias pr1.action.val
      (biasStepFormula bBias0 .zero .zero .zero rew .zero .zero) := by
  have hEtaLinZ : ((Config.forWire w).etaOf .linear).less .zero = false := by
    unfold Config.etaOf Config.forWire; dsimp only; decide
  have hEtaNlZ : ((Config.forWire w).etaOf .nonlinear).less .zero = false := by
    unfold Config.etaOf Config.forWire; dsimp only; decide
  have hSatZero : Binary32.zero.saturate (Config.forWire w).weightBound.negate
      (Config.forWire w).weightBound = .zero := by
    unfold Config.forWire; dsimp only; decide
  unfold learnFromPrevCosted updateReadoutWeightsCosted updateHeadBetasCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hTd1 : (rew.add ((state.cfg.gamma.mul .zero).sub pr1.qVal)).project ⟨0x43800000⟩ = rew := by
    rw [hCfg, hPr1Q]
    exact hTdEq
  have hLinRange : pr1.action.val * (Config.forWire w).obsDim + (Config.forWire w).obsDim ≤
      state.head.betaLin.size := by
    rw [hBetaLinEq, Array.size_replicate]
    have hMul := Nat.mul_le_mul_right (Config.forWire w).obsDim pr1.action.isLt
    rwa [Nat.succ_mul] at hMul
  have hNlRange : pr1.action.val * (Config.forWire w).bankSize + (Config.forWire w).bankSize ≤
      state.head.betaNl.size := by
    rw [hBetaNlEq, Array.size_replicate]
    have hMul := Nat.mul_le_mul_right (Config.forWire w).bankSize pr1.action.isLt
    rwa [Nat.succ_mul] at hMul
  have hBetaLinAll : ArrayAll (· = bLin0) state.head.betaLin := by
    rw [hBetaLinEq]; intro i hi; simp [Array.getElem_replicate]
  have hBetaNlAll : ArrayAll (· = bNl0) state.head.betaNl := by
    rw [hBetaNlEq]; intro i hi; simp [Array.getElem_replicate]
  have hUpdLin := updateBlockBetas_zero_const (Config.forWire w) .linear
    (Config.forWire w).obsDim (pr1.action.val * (Config.forWire w).obsDim) rew bLin0
    pr1.obs state.head.betaLin state.head.hLin state.head.vLin hLinRange hStepBLin0 hEtaLinZ
    hStepBLin0Fin hBetaLinAll (fun i => Or.inl (hPr1Obs i))
  have hUpdNl := updateBlockBetas_zero_const (Config.forWire w) .nonlinear
    (Config.forWire w).bankSize (pr1.action.val * (Config.forWire w).bankSize) rew bNl0
    pr1.feats state.head.betaNl state.head.hNl state.head.vNl hNlRange hStepBNl0 hEtaNlZ
    hStepBNl0Fin hBetaNlAll hPr1Feats
  rw [hTd1, hCfg]
  refine ⟨?_, ?_, ?_⟩
  · refine updateWeightSlice_zero_of_signedZero _ _ rew _
      (Config.forWire w).obsDim (pr1.action.val * (Config.forWire w).obsDim)
      pr1.obs state.head.wLin _ state.head.hLin hSatZero ?_ hZeroLin (fun i => Or.inl (hPr1Obs i))
    intro k hk
    rw [hUpdLin.2.2]
    let bLinArr := (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear
      (Config.forWire w).obsDim (pr1.action.val * (Config.forWire w).obsDim) rew pr1.obs
      state.head.betaLin state.head.hLin state.head.vLin).val.1
    have hKLt : pr1.action.val * (Config.forWire w).obsDim + k < bLinArr.size := by
      dsimp only [bLinArr]; rw [hUpdLin.1]; omega
    have hEqB0 : getB32 bLinArr (pr1.action.val * (Config.forWire w).obsDim + k) = bLin0 := by
      unfold getB32; simp only [hKLt, ↓reduceDIte]; exact hUpdLin.2.1 _ hKLt
    change ((admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps
      (getB32 bLinArr (pr1.action.val * (Config.forWire w).obsDim + k))).mul
      Binary32.one)).mul rew).Finite
    rw [hEqB0]
    exact hAiTdLinFin
  · refine updateWeightSlice_zero_of_signedZero _ _ rew _
      (Config.forWire w).bankSize (pr1.action.val * (Config.forWire w).bankSize)
      pr1.feats state.head.wNl _ state.head.hNl hSatZero ?_ hZeroNl hPr1Feats
    intro k hk
    rw [hUpdNl.2.2]
    let bNlArr := (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear
      (Config.forWire w).bankSize (pr1.action.val * (Config.forWire w).bankSize) rew
      pr1.feats state.head.betaNl state.head.hNl state.head.vNl).val.1
    have hKLt : pr1.action.val * (Config.forWire w).bankSize + k < bNlArr.size := by
      dsimp only [bNlArr]; rw [hUpdNl.1]; omega
    have hEqB0 : getB32 bNlArr (pr1.action.val * (Config.forWire w).bankSize + k) = bNl0 := by
      unfold getB32; simp only [hKLt, ↓reduceDIte]; exact hUpdNl.2.1 _ hKLt
    change ((admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps
      (getB32 bNlArr (pr1.action.val * (Config.forWire w).bankSize + k))).mul
      Binary32.one)).mul rew).Finite
    rw [hEqB0]
    exact hAiTdNlFin
  · rw [hBetaBiasPa, hZeroHBiasPa, hZeroVBiasPa, hZeroWBiasPa]
    exact congrArg (setB32 state.head.wBias pr1.action.val)
      (biasUpdate_eq_biasStepFormula w bBias0 rew hTdEq)

private theorem step1_zero_obs_s1_of (w : WireInterface) (s0 : AgentState w)
    (hs0Wf : WellFormedState w s0) (hs0Cfg : s0.cfg = Config.forWire w)
    (hs0ZeroBias : ∀ a, getB32 s0.head.wBias a = .zero)
    (hs0ZeroLin : ∀ i, getB32 s0.head.wLin i = .zero)
    (hs0ZeroNl : ∀ i, getB32 s0.head.wNl i = .zero)
    (hs0ValB : ∀ u, getB32 s0.sparse.valB u = .zero)
    (hs0GateB : ∀ u, getB32 s0.sparse.gateB u = .zero)
    (hs0Step0 : s0.stepCount = 0) (hs0Acc0 : s0.gtAccrual = .zero)
    (hs0Sig0 : s0.sigmaR = .zero) (hs0PrevNone : s0.prev = none) :
    let s1 := (r2a2CapStep w s0 (r2a2CapEmptyPercept w .zero)).2
    s1.head = s0.head ∧ s1.cfg = Config.forWire w ∧ s1.stepCount = 1 ∧
    s1.gtAccrual = .zero ∧ s1.sigmaR = .zero ∧
    ∃ pr1, s1.prev = some pr1 ∧ pr1.qVal = .zero ∧
      (∀ i, getB32 pr1.obs i = .zero) ∧ (∀ u, IsSignedZero (getB32 pr1.feats u)) := by
  have hMat : (Config.forWire w).maturity = 400 := by unfold Config.forWire; dsimp only
  have hQ0 : ∀ obs feats (a : Fin w.iface.maxActions.word.toNat),
      getB32 (evalQValuesCosted defaultR2A2CapOps s0 obs feats).val a.val = .zero :=
    fun obs feats a => by
      rw [evalQValues_eq_wBias_of_zero_lin_nl w s0 obs feats hs0ZeroLin hs0ZeroNl a]
      exact hs0ZeroBias a.val
  dsimp only
  rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
  unfold stepCoreCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  let obs0 := (encodeObsCosted defaultR2A2CapOps s0.cfg (r2a2CapEmptyPercept w .zero).obs).val
  let fwd0 := (forwardBankCosted defaultR2A2CapOps s0 obs0).val
  let qVals0 := (evalQValuesCosted defaultR2A2CapOps s0 obs0 fwd0.1).val
  let sel0 := (selectActionRawCosted defaultR2A2CapOps s0.cfg qVals0
    (r2a2CapEmptyPercept w .zero).available s0.rng).val
  let act0 := if (r2a2CapEmptyPercept w .zero).available.allowed[sel0.1] = true then sel0.1
    else (r2a2CapEmptyPercept w .zero).available.firstLegal
  have hObs0Z : ∀ i, getB32 obs0 i = .zero := by
    dsimp only [obs0]; rw [hs0Cfg]; exact encodeObs_empty_zero w
  have hFwd0Z : ∀ u, IsSignedZero (getB32 fwd0.1 u) :=
    forwardBank_zeroObs_signedZero w s0 obs0 hs0Wf.valWFinite hs0Wf.gateWFinite
      hs0ValB hs0GateB hObs0Z
  have hNotLe0 : ¬ s0.cfg.maturity ≤ s0.stepCount + 1 := by
    rw [hs0Cfg, hs0Step0, hMat]; decide
  have hUpd := stepCoreUpdate_none_noGt w s0 obs0 fwd0.1 fwd0.2.1 fwd0.2.2 act0
    (getB32 qVals0 act0.val) sel0.2
    (admitOp defaultR2A2CapOps (r2a2CapEmptyPercept w .zero).reward)
    hs0PrevNone hs0Acc0 hNotLe0
  refine ⟨hUpd.1, hs0Cfg, by rw [hUpd.2.1, hs0Step0], hUpd.2.2.1, hUpd.2.2.2.1.trans hs0Sig0,
    _, hUpd.2.2.2.2, hQ0 obs0 fwd0.1 act0, hObs0Z, hFwd0Z⟩

private theorem step1_zero_obs_s2_head_of (w : WireInterface) (s1 : AgentState w)
    (pr1 : PrevRecord w.iface.maxActions.word.toNat) (rew : Binary32)
    (hs1Cfg : s1.cfg = Config.forWire w) (hs1Step : s1.stepCount = 1)
    (hs1Acc : s1.gtAccrual = .zero) (hs1Sig : s1.sigmaR = .zero) (hs1Prev : s1.prev = some pr1)
    (hs1ZeroBias : ∀ a, getB32 s1.head.wBias a = .zero)
    (hs1ZeroLin : ∀ i, getB32 s1.head.wLin i = .zero)
    (hs1ZeroNl : ∀ i, getB32 s1.head.wNl i = .zero)
    (hAdmitRew : admitOp defaultR2A2CapOps rew = rew)
    (hRewNorm : applyRewNorm defaultR2A2CapOps (Config.forWire w) .zero rew =
      (Binary32.one, rew)) :
    ∃ rng2, (r2a2CapStep w s1 (r2a2CapEmptyPercept w rew)).2.head =
      (learnFromPrevCosted defaultR2A2CapOps
        { s1 with rng := rng2, sigmaR := Binary32.one } pr1 rew .zero).val.head := by
  have hMat : (Config.forWire w).maturity = 400 := by unfold Config.forWire; dsimp only
  have hQ1 : ∀ obs feats (a : Fin w.iface.maxActions.word.toNat),
      getB32 (evalQValuesCosted defaultR2A2CapOps s1 obs feats).val a.val = .zero :=
    fun obs feats a => by
      rw [evalQValues_eq_wBias_of_zero_lin_nl w s1 obs feats hs1ZeroLin hs1ZeroNl a]
      exact hs1ZeroBias a.val
  rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
  unfold stepCoreCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  let obs1 := (encodeObsCosted defaultR2A2CapOps s1.cfg (r2a2CapEmptyPercept w rew).obs).val
  let fwd1 := (forwardBankCosted defaultR2A2CapOps s1 obs1).val
  let qVals1 := (evalQValuesCosted defaultR2A2CapOps s1 obs1 fwd1.1).val
  let sel1 := (selectActionRawCosted defaultR2A2CapOps s1.cfg qVals1
    (r2a2CapEmptyPercept w rew).available s1.rng).val
  let act1 := if (r2a2CapEmptyPercept w rew).available.allowed[sel1.1] = true then sel1.1
    else (r2a2CapEmptyPercept w rew).available.firstLegal
  have hQAct0 : getB32 qVals1 act1.val = .zero := hQ1 obs1 fwd1.1 act1
  have hNotLe1 : ¬ s1.cfg.maturity ≤ s1.stepCount + 1 := by
    rw [hs1Cfg, hs1Step, hMat]; decide
  have hUpd := stepCoreUpdate_some_noGt w s1 pr1 obs1 fwd1.1 fwd1.2.1 fwd1.2.2 act1
    (getB32 qVals1 act1.val) sel1.2 (admitOp defaultR2A2CapOps (r2a2CapEmptyPercept w rew).reward)
    hs1Prev hs1Acc hNotLe1
  dsimp only at hUpd
  refine ⟨sel1.2, ?_⟩
  change (stepCoreUpdateCosted defaultR2A2CapOps w s1 obs1 fwd1.1 fwd1.2.1 fwd1.2.2 act1
    (getB32 qVals1 act1.val) sel1.2
    (admitOp defaultR2A2CapOps (r2a2CapEmptyPercept w rew).reward)).val.2.head = _
  rw [hUpd, hQAct0]
  have hRnEq : applyRewNorm defaultR2A2CapOps s1.cfg s1.sigmaR
      (admitOp defaultR2A2CapOps (r2a2CapEmptyPercept w rew).reward) = (Binary32.one, rew) := by
    rw [hs1Cfg, hs1Sig]
    change applyRewNorm defaultR2A2CapOps (Config.forWire w) .zero
      (admitOp defaultR2A2CapOps rew) = (Binary32.one, rew)
    rw [hAdmitRew]
    exact hRewNorm
  rw [hRnEq]

private theorem mul_one_rew_finite (rew : Binary32)
    (hRewEq : rew = Binary32.one ∨ rew = Binary32.one.negate)
    (s : Binary32) (hsFin : s.Finite) (hsPos : (0 : ℚ) < numerical32 s)
    (hsLe : numerical32 s ≤ 1) :
    ((admitOp defaultR2A2CapOps (s.mul Binary32.one)).mul rew).Finite := by
  have hOneFin : Binary32.one.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hM1 := binary32_rounded_mul s .one hsFin hOneFin
    (by rw [hOneVal, mul_one, abs_le]; exact ⟨by linarith only [hsPos], by linarith only [hsLe]⟩)
  have hM1Eq : numerical32 (s.mul .one) = numerical32 s := by
    have hRne := binary32_mul_roundNearestEven s .one hsFin hOneFin hM1.1
    rw [hOneVal, Rat.cast_one, mul_one, roundNearestEven_exact32 s hsFin] at hRne
    exact Rat.cast_injective hRne
  have hAdm : admitOp defaultR2A2CapOps (s.mul Binary32.one) = s.mul Binary32.one :=
    admit32_of_finite _ hM1.1
  rw [hAdm]
  have hRewFin : rew.Finite := by rcases hRewEq with rfl | rfl <;> decide
  have hRewAbs : |numerical32 rew| = 1 := by
    rcases hRewEq with rfl | rfl
    · rw [hOneVal]; norm_num
    · change |(-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int)| = 1; norm_num
  exact (binary32_rounded_mul (s.mul .one) rew hM1.1 hRewFin
    (by rw [abs_mul, hM1Eq, hRewAbs, mul_one, abs_le]
        exact ⟨by linarith only [hsPos], by linarith only [hsLe]⟩)).1

private theorem step1_zero_obs_head_and_rng_aux (w : WireInterface) (rew : Binary32)
    (hRewEq : rew = Binary32.one ∨ rew = Binary32.one.negate)
    (s0 s1 s2 : AgentState w)
    (hs0Eq : s0 = AgentState.initial w (Config.forWire w) r2a2CapGreedySeed)
    (hs0Wf : WellFormedState w s0) (hs0Cfg : s0.cfg = Config.forWire w)
    (hs0Rng : s0.rng = Rng.advance 1024 (Rng.Xoshiro256.seed r2a2CapGreedySeed))
    (hS1Step : s1 = (r2a2CapStep w s0 (r2a2CapEmptyPercept w .zero)).2)
    (hS2Step : s2 = (r2a2CapStep w s1 (r2a2CapEmptyPercept w rew)).2) :
    s2.cfg = Config.forWire w ∧
    s2.rng = Rng.advance 1028 (Rng.Xoshiro256.seed r2a2CapGreedySeed) ∧
    (∀ i, getB32 s2.head.wLin i = .zero) ∧
    (∀ i, getB32 s2.head.wNl i = .zero) ∧
    ∃ a0 : Fin w.iface.maxActions.word.toNat,
      (∀ pr1, s1.prev = some pr1 → pr1.action = a0) ∧
      getB32 s2.head.wBias a0.val =
        (if rew = Binary32.one then twoStepBiasNewConst else twoStepBiasNegConst) ∧
      (∀ i, i < w.iface.maxActions.word.toNat → i ≠ a0.val →
        getB32 s2.head.wBias i = .zero) := by
  have hs0F := agentState_initial_fields w (Config.forWire w) r2a2CapGreedySeed
  dsimp only at hs0F
  rw [← hs0Eq] at hs0F
  have hMat : (Config.forWire w).maturity = 400 := by unfold Config.forWire; dsimp only
  have hs0ZeroBias : ∀ a, getB32 s0.head.wBias a = .zero := fun a => by
    rw [hs0F.1]; exact getB32_replicate_zero _ a
  have hs0ZeroLin : ∀ i, getB32 s0.head.wLin i = .zero := fun i => by
    rw [hs0F.2.1]; exact getB32_replicate_zero _ i
  have hs0ZeroNl : ∀ i, getB32 s0.head.wNl i = .zero := fun i => by
    rw [hs0F.2.2.1]; exact getB32_replicate_zero _ i
  have hs0ZeroHBias : ∀ i, getB32 s0.head.hBias i = .zero := fun i => by
    rw [hs0F.2.2.2.2.2.1]; exact getB32_replicate_zero _ i
  have hs0ZeroVBias : ∀ i, getB32 s0.head.vBias i = .zero := fun i => by
    rw [hs0F.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i
  have hs0ValB : ∀ u, getB32 s0.sparse.valB u = .zero := fun u => by
    rw [hs0F.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ u
  have hs0GateB : ∀ u, getB32 s0.sparse.gateB u = .zero := fun u => by
    rw [hs0F.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ u
  have hs0Step0 : s0.stepCount = 0 := hs0F.2.2.2.2.2.2.2.2.2.1
  have hs0Acc0 : s0.gtAccrual = .zero := hs0F.2.2.2.2.2.2.2.2.2.2.1
  have hs0Sig0 : s0.sigmaR = .zero := hs0F.2.2.2.2.2.2.2.2.2.2.2.1
  have hs0PrevNone : s0.prev = none := hs0F.2.2.2.2.2.2.2.2.2.2.2.2
  have hS1Rng : s1.rng = Rng.advance 1026 (Rng.Xoshiro256.seed r2a2CapGreedySeed) := by
    have hE := r2a2CapStep_early_rng w s0 (r2a2CapEmptyPercept w .zero)
      (by rw [hs0Step0, hs0Cfg, hMat]; decide) hs0Acc0
    rw [hS1Step, hE, hs0Rng]
    exact (Rng.advance_add 1024 2 (Rng.Xoshiro256.seed r2a2CapGreedySeed)).symm.trans
      (congrArg (fun n => Rng.advance n (Rng.Xoshiro256.seed r2a2CapGreedySeed))
        (by decide : 1024 + 2 = 1026))
  have hS1Struct := step1_zero_obs_s1_of w s0 hs0Wf hs0Cfg hs0ZeroBias hs0ZeroLin hs0ZeroNl
    hs0ValB hs0GateB hs0Step0 hs0Acc0 hs0Sig0 hs0PrevNone
  dsimp only at hS1Struct
  rw [← hS1Step] at hS1Struct
  rcases hS1Struct with
    ⟨hs1Head, hs1Cfg, hs1Step, hs1Acc, hs1Sig, pr1, hs1Prev, hpr1Q, hpr1Obs, hpr1Feats⟩
  have hS2Rng : s2.rng = Rng.advance 1028 (Rng.Xoshiro256.seed r2a2CapGreedySeed) := by
    have hE := r2a2CapStep_early_rng w s1 (r2a2CapEmptyPercept w rew)
      (by rw [hs1Step, hs1Cfg, hMat]; decide) hs1Acc
    rw [hS2Step, hE, hS1Rng]
    exact (Rng.advance_add 1026 2 (Rng.Xoshiro256.seed r2a2CapGreedySeed)).symm.trans
      (congrArg (fun n => Rng.advance n (Rng.Xoshiro256.seed r2a2CapGreedySeed))
        (by decide : 1026 + 2 = 1028))
  have hs1ZeroBias : ∀ a, getB32 s1.head.wBias a = .zero := by rw [hs1Head]; exact hs0ZeroBias
  have hs1ZeroLin : ∀ i, getB32 s1.head.wLin i = .zero := by rw [hs1Head]; exact hs0ZeroLin
  have hs1ZeroNl : ∀ i, getB32 s1.head.wNl i = .zero := by rw [hs1Head]; exact hs0ZeroNl
  have hAdmitRew : admitOp defaultR2A2CapOps rew = rew := by
    unfold admitOp defaultR2A2CapOps
    rcases hRewEq with rfl | rfl <;> decide
  have hRewNorm : applyRewNorm defaultR2A2CapOps (Config.forWire w) .zero rew =
      (Binary32.one, rew) := by
    have hPos :
        (let ar := abs32 Binary32.one
         if ar == .zero then (Binary32.zero, Binary32.zero)
         else
           let s' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero ar
           (s', maxEmaNorm defaultR2A2CapOps defaultNormMin Binary32.one s')) =
        (Binary32.one, Binary32.one) := by decide
    have hNeg :
        (let ar := abs32 Binary32.one.negate
         if ar == .zero then (Binary32.zero, Binary32.zero)
         else
           let s' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero ar
           (s', maxEmaNorm defaultR2A2CapOps defaultNormMin Binary32.one.negate s')) =
        (Binary32.one, Binary32.one.negate) := by decide
    rcases hRewEq with rfl | rfl
    · exact hPos
    · exact hNeg
  have hTdEq : (rew.add (((Config.forWire w).gamma.mul .zero).sub .zero)).project ⟨0x43800000⟩ =
      rew := by
    unfold Config.forWire
    dsimp only
    rcases hRewEq with rfl | rfl <;> decide
  have hS2HeadEq := step1_zero_obs_s2_head_of w s1 pr1 rew hs1Cfg hs1Step hs1Acc hs1Sig hs1Prev
    hs1ZeroBias hs1ZeroLin hs1ZeroNl hAdmitRew hRewNorm
  rw [← hS2Step] at hS2HeadEq
  rcases hS2HeadEq with ⟨rng2, hHeadEq⟩
  let bLin0 := updateBeta32 (Config.forWire w) .linear (Portable.ln defaultAlphaInitLin) .zero
  let bNl0 := updateBeta32 (Config.forWire w) .nonlinear (Portable.ln defaultAlphaInitNl) .zero
  let bBias0 := updateBeta32 (Config.forWire w) .bias (Portable.ln defaultAlphaInitBias) .zero
  have hbLinB := updateBeta32_and_stepSize32_bounds w .linear
    (Portable.ln defaultAlphaInitLin) .zero
  have hbNlB := updateBeta32_and_stepSize32_bounds w .nonlinear
    (Portable.ln defaultAlphaInitNl) .zero
  have hStepBLin0 : ∀ z, IsSignedZero z →
      updateBeta32 (Config.forWire w) .linear bLin0 z = bLin0 := fun z hz =>
    updateBeta32_add_signedZero_eq w .linear bLin0 z hbLinB.1 hbLinB.2.1 hbLinB.2.2.1 hz
  have hStepBNl0 : ∀ z, IsSignedZero z →
      updateBeta32 (Config.forWire w) .nonlinear bNl0 z = bNl0 := fun z hz =>
    updateBeta32_add_signedZero_eq w .nonlinear bNl0 z hbNlB.1 hbNlB.2.1 hbNlB.2.2.1 hz
  have hAiTdLinFin : ((admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps bLin0).mul Binary32.one)).mul rew).Finite :=
    mul_one_rew_finite rew hRewEq (stepSize32 bLin0) hbLinB.2.2.2.1 hbLinB.2.2.2.2.1
      (by have h := hbLinB.2.2.2.2.2
          rw [forWire_etaOf_linear, defaultEtaLin_val] at h
          linarith only [h])
  have hAiTdNlFin : ((admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps bNl0).mul Binary32.one)).mul rew).Finite :=
    mul_one_rew_finite rew hRewEq (stepSize32 bNl0) hbNlB.2.2.2.1 hbNlB.2.2.2.2.1
      (by have h := hbNlB.2.2.2.2.2
          rw [forWire_etaOf_nonlinear, defaultEtaNl_val] at h
          linarith only [h])
  let s1' : AgentState w := { s1 with rng := rng2, sigmaR := Binary32.one }
  have hBetaLinEq : s1'.head.betaLin =
      Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).obsDim) bLin0 := by
    change s1.head.betaLin = _; rw [hs1Head, hs0Eq]
    exact (agentState_initial_beta w r2a2CapGreedySeed).1
  have hBetaNlEq : s1'.head.betaNl =
      Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).bankSize) bNl0 := by
    change s1.head.betaNl = _; rw [hs1Head, hs0Eq]
    exact (agentState_initial_beta w r2a2CapGreedySeed).2.1
  have hBetaBiasPa : getB32 s1'.head.betaBias pr1.action.val = bBias0 := by
    change getB32 s1.head.betaBias pr1.action.val = _
    rw [hs1Head, hs0Eq, (agentState_initial_beta w r2a2CapGreedySeed).2.2]
    unfold getB32
    simp only [Array.size_replicate, pr1.action.isLt, ↓reduceDIte, Array.getElem_replicate]
    rfl
  have hLearn := learnFromPrev_zero_obs_head w s1' pr1 rew bLin0 bNl0 bBias0
    hs1Cfg hTdEq hpr1Q hpr1Obs hpr1Feats hBetaLinEq hBetaNlEq hBetaBiasPa
    hs1ZeroLin hs1ZeroNl
    (by change getB32 s1.head.hBias pr1.action.val = .zero; rw [hs1Head]; exact hs0ZeroHBias _)
    (by change getB32 s1.head.vBias pr1.action.val = .zero; rw [hs1Head]; exact hs0ZeroVBias _)
    (by change getB32 s1.head.wBias pr1.action.val = .zero; rw [hs1Head]; exact hs0ZeroBias _)
    hStepBLin0 hStepBNl0 hbLinB.2.2.2.1 hbNlB.2.2.2.1 hAiTdLinFin hAiTdNlFin
  rcases hLearn with ⟨hLin0, hNl0, hBiasRaw⟩
  have hInitBiasEq :
      bBias0 = ((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)).saturate
        defaultBetaMin (Portable.ln defaultEtaBias) := by
    dsimp only [bBias0]; unfold updateBeta32; rw [forWire_betaMin w, forWire_betaMaxOf_bias w]
  have hBiasEq :
      (learnFromPrevCosted defaultR2A2CapOps s1' pr1 rew .zero).val.head.wBias =
        setB32 s0.head.wBias pr1.action.val
          (if rew = Binary32.one then twoStepBiasNewConst else twoStepBiasNegConst) := by
    rw [hBiasRaw]
    change setB32 s1.head.wBias pr1.action.val _ = _
    rw [hs1Head]
    refine congrArg (setB32 s0.head.wBias pr1.action.val) ?_
    rw [hInitBiasEq]
    rcases hRewEq with rfl | rfl
    · simp only [↓reduceIte]; exact twoStepBiasNewConst_eq_biasStepFormula.symm
    · have hNe : Binary32.one.negate ≠ Binary32.one := by decide
      simp only [hNe, ↓reduceIte]; rfl
  refine ⟨by rw [hS2Step, r2a2CapStep_cfg_eq]; exact hs1Cfg, hS2Rng,
    by rw [hHeadEq]; exact hLin0, by rw [hHeadEq]; exact hNl0, pr1.action,
    fun pr h => by rw [hs1Prev] at h; exact congrArg PrevRecord.action (Option.some.inj h).symm,
    ?_, ?_⟩
  · rw [hHeadEq, hBiasEq]
    have hLt : pr1.action.val < s0.head.wBias.size := by
      rw [hs0F.1, Array.size_replicate]; exact pr1.action.isLt
    unfold setB32 getB32
    simp only [hLt, ↓reduceDIte, Array.size_set, Array.getElem_set_self]
  · intro i hi hNe
    rw [hHeadEq, hBiasEq]
    have hLt : pr1.action.val < s0.head.wBias.size := by
      rw [hs0F.1, Array.size_replicate]; exact pr1.action.isLt
    have hiLt : i < s0.head.wBias.size := by
      rw [hs0F.1, Array.size_replicate]; exact hi
    unfold setB32 getB32
    simp only [hLt, ↓reduceDIte, Array.size_set, hiLt]
    rw [Array.getElem_set_ne hLt hiLt (Ne.symm hNe)]
    have hOrig := hs0ZeroBias i
    unfold getB32 at hOrig
    simpa [hiLt] using hOrig

private theorem step1_zero_obs_head_and_rng (w : WireInterface) (rew : Binary32)
    (hRewEq : rew = Binary32.one ∨ rew = Binary32.one.negate) :
    let s0 := r2a2CapWireFactory.init w r2a2CapGreedySeed
    let s1 := (r2a2CapWireFactory.step w s0 (r2a2CapEmptyPercept w .zero)).2
    let s2 := (r2a2CapWireFactory.step w s1 (r2a2CapEmptyPercept w rew)).2
    s2.cfg = Config.forWire w ∧
    s2.rng = Rng.advance 1028 (Rng.Xoshiro256.seed r2a2CapGreedySeed) ∧
    (∀ i, getB32 s2.head.wLin i = .zero) ∧
    (∀ i, getB32 s2.head.wNl i = .zero) ∧
    ∃ a0 : Fin w.iface.maxActions.word.toNat,
      (∀ pr1, s1.prev = some pr1 → pr1.action = a0) ∧
      getB32 s2.head.wBias a0.val =
        (if rew = Binary32.one then twoStepBiasNewConst else twoStepBiasNegConst) ∧
      (∀ i, i < w.iface.maxActions.word.toNat → i ≠ a0.val →
        getB32 s2.head.wBias i = .zero) :=
  step1_zero_obs_head_and_rng_aux w rew hRewEq _ _ _
    (r2a2CapWireFactory_init_eq w r2a2CapGreedySeed)
    (r2a2CapWireInit_wellFormed w r2a2CapGreedySeed)
    (r2a2CapWireFactory_init_cfg w r2a2CapGreedySeed)
    (r2a2CapInit_rng w r2a2CapGreedySeed)
    (congrArg Prod.snd (r2a2CapWireFactory_step_eq w _ (r2a2CapEmptyPercept w .zero)))
    (congrArg Prod.snd (r2a2CapWireFactory_step_eq w _ (r2a2CapEmptyPercept w rew)))

theorem r2a2CapWireFactory_twoStep_reward_adapts (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    let s0 := r2a2CapWireFactory.init w r2a2CapGreedySeed
    let s1 := (r2a2CapWireFactory.step w s0 (r2a2CapEmptyPercept w .zero)).2
    let s2Pos := (r2a2CapWireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one)).2
    let s2Neg := (r2a2CapWireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one.negate)).2
    (r2a2CapWireFactory.step w s2Pos (r2a2CapEmptyPercept w .zero)).1 ≠
      (r2a2CapWireFactory.step w s2Neg (r2a2CapEmptyPercept w .zero)).1 := by
  intro s0 s1 s2Pos s2Neg
  have hPos := step1_zero_obs_head_and_rng w Binary32.one (Or.inl rfl)
  have hNeg := step1_zero_obs_head_and_rng w Binary32.one.negate (Or.inr rfl)
  rcases hPos with ⟨hPosCfg, hPosRng, hPosLin, hPosNl, a0, hPosA0, hPosBiasA0, hPosBiasOther⟩
  rcases hNeg with ⟨hNegCfg, hNegRng, hNegLin, hNegNl, a0', hNegA0, hNegBiasA0, hNegBiasOther⟩
  have hPrSome : s1.prev.isSome = true := by
    dsimp only [s1]
    rw [r2a2CapWireFactory_step_eq]
    exact r2a2CapStep_prev_isSome w s0 (r2a2CapEmptyPercept w .zero)
  cases hPrev : s1.prev with
  | none => rw [hPrev] at hPrSome; contradiction
  | some pr1 =>
    have hA0Eq : a0' = a0 := (hNegA0 pr1 hPrev).symm.trans (hPosA0 pr1 hPrev)
    rw [hA0Eq] at hNegBiasA0 hNegBiasOther
    have hActPos : (r2a2CapWireFactory.step w s2Pos (r2a2CapEmptyPercept w .zero)).1 = a0 := by
      rw [r2a2CapWireFactory_step_eq, r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
      unfold stepCoreCosted stepCoreUpdateCosted
      simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
        firstLegalCosted_val]
      have hMask : (r2a2CapEmptyPercept w .zero).available = ActionMask.all w.iface.maxActions :=
        rfl
      have hAllL : ∀ a : Fin w.iface.maxActions.word.toNat,
          (r2a2CapEmptyPercept w .zero).available.allowed[a] = true :=
        fun a => ActionMask.all_legal a
      simp only [hAllL, ↓reduceIte]
      rw [hPosCfg, hPosRng, hMask]
      refine selectAction_pos_eq w _ a0 _ r2a2CapGreedySeed_not_explore ?_ ?_
      · rw [evalQValues_eq_wBias_of_zero_lin_nl w s2Pos _ _ hPosLin hPosNl a0]
        simpa using hPosBiasA0
      · intro i hi hNe
        rw [evalQValues_eq_wBias_of_zero_lin_nl w s2Pos _ _ hPosLin hPosNl ⟨i, hi⟩]
        exact hPosBiasOther i hi hNe
    have hActNeg : (r2a2CapWireFactory.step w s2Neg (r2a2CapEmptyPercept w .zero)).1 ≠ a0 := by
      rw [r2a2CapWireFactory_step_eq, r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
      unfold stepCoreCosted stepCoreUpdateCosted
      simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
        firstLegalCosted_val]
      have hMask : (r2a2CapEmptyPercept w .zero).available = ActionMask.all w.iface.maxActions :=
        rfl
      have hAllL : ∀ a : Fin w.iface.maxActions.word.toNat,
          (r2a2CapEmptyPercept w .zero).available.allowed[a] = true :=
        fun a => ActionMask.all_legal a
      simp only [hAllL, ↓reduceIte]
      rw [hNegCfg, hNegRng, hMask]
      refine selectAction_neg_ne w hTwo _ a0 _ r2a2CapGreedySeed_not_explore ?_ ?_
      · rw [evalQValues_eq_wBias_of_zero_lin_nl w s2Neg _ _ hNegLin hNegNl a0]
        have hNe : Binary32.one.negate ≠ Binary32.one := by decide
        simpa [hNe] using hNegBiasA0
      · intro i hi hNe
        rw [evalQValues_eq_wBias_of_zero_lin_nl w s2Neg _ _ hNegLin hNegNl ⟨i, hi⟩]
        exact hNegBiasOther i hi hNe
    rw [hActPos]
    exact fun hEq => hActNeg hEq.symm

theorem r2a2CapSnapshotCostedPolyAgent_twoStepRewardAdaptScore (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    twoStepRewardAdaptScore w (r2a2CapSnapshotCostedPolyAgent w r2a2CapGreedySeed).agent = 1 := by
  have hEq0 := r2a2CapSnapshotInit_equiv w r2a2CapGreedySeed
  have hEq1 := r2a2CapSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq0
  have hEq2Pos := r2a2CapSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w Binary32.one) hEq1.2
  have hEq2Neg := r2a2CapSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w Binary32.one.negate) hEq1.2
  have hEq3Pos := r2a2CapSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq2Pos.2
  have hEq3Neg := r2a2CapSnapshotStep_equiv w _ _ (r2a2CapEmptyPercept w .zero) hEq2Neg.2
  have hNeRaw := r2a2CapWireFactory_twoStep_reward_adapts w hTwo
  unfold twoStepRewardAdaptScore
  dsimp only [r2a2CapSnapshotCostedPolyAgent, r2a2CapSnapshotPolyAgent]
  rw [hEq3Pos.1, hEq3Neg.1]
  simp only [hNeRaw, ↓reduceIte]

def r2a2CapWorkClass (w : WireInterface) (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    CostedPolyClass w.iface where
  Code := Option Bool
  decode
    | none => r2a2CapSnapshotCostedPolyAgent w r2a2CapGreedySeed
    | some choice => constChoiceWorkAgent hTwo choice

theorem r2a2CapWorkClass_tight_inhabited (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) (choice : Bool)
    {tightWork : Nat} (hTightLo : 1 ≤ tightWork) :
    WithinCostedPolyClass (r2a2CapWorkClass w hTwo)
      ⟨(r2a2CapStateBounds w).maxBytes, (r2a2CapStateBounds w).maxEncodeSteps,
        (r2a2CapStateBounds w).maxDecodeSteps, (r2a2CapStateBounds w).maxHeapBytes, tightWork⟩
      (constChoiceWorkAgent hTwo choice) := by
  have hBytes : 1 ≤ (r2a2CapStateBounds w).maxBytes := by
    rw [r2a2CapStateBounds_maxBytes_eq w]
    omega
  have hEnc : 1 ≤ (r2a2CapStateBounds w).maxEncodeSteps :=
    Nat.le_trans hBytes (r2a2CapStateBounds w).encodeNonTrivial
  have hDec : 1 ≤ (r2a2CapStateBounds w).maxDecodeSteps :=
    Nat.le_trans hBytes (r2a2CapStateBounds w).decodeNonTrivial
  have hBase : ResourceBoundedPolyAgent (constChoiceWorkAgent hTwo choice) ⟨0, 1, 1, 0, 1⟩ := by
    refine ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
    intro _ percept
    exact CostedWith.op_within () _ (fun _ => 1)
  refine ⟨hBase.mono ⟨Nat.zero_le _, hEnc, hDec, Nat.zero_le _, hTightLo⟩, some choice, rfl⟩

theorem r2a2Cap_workOnly_classResourceGap (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {tightWork : Nat} (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < r2a2CapMinStepUnitWork) :
    ClassResourceGap (r2a2CapWorkClass w hTwo) (twoStepRewardAdaptScore w)
      ⟨(r2a2CapStateBounds w).maxBytes, (r2a2CapStateBounds w).maxEncodeSteps,
        (r2a2CapStateBounds w).maxDecodeSteps, (r2a2CapStateBounds w).maxHeapBytes, tightWork⟩
      (r2a2CapPolyResourceBudget w) := by
  have _ := r2a2CapWorkClass_tight_inhabited w hTwo false hTightPos
  have hLooseGe : tightWork ≤ (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat := by
    rw [r2a2CapWireFactory_envelope_maxStepWorkUnits_eq w]
    unfold r2a2CapWireStepUnitWorkBound r2a2CapMinStepUnitWork at *
    omega
  refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, hLooseGe⟩,
    r2a2CapSnapshotCostedPolyAgent w r2a2CapGreedySeed,
    ⟨r2a2CapSnapshotCostedPolyAgent_resourceBounded w r2a2CapGreedySeed, none, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [r2a2CapSnapshotCostedPolyAgent_twoStepRewardAdaptScore w hTwo]
  cases code with
  | none =>
    rw [← hEq] at hRes
    exact False.elim (r2a2CapSnapshotCostedPolyAgent_not_workWithin_of_lt w r2a2CapGreedySeed
      hTightHi hRes.2)
  | some choice =>
    rw [← hEq]
    change twoStepRewardAdaptScore w (constChoiceWorkAgent hTwo choice).agent < 1
    unfold twoStepRewardAdaptScore constChoiceWorkAgent
    simp

theorem r2a2Cap_workOnly_workDependent (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {tightWork : Nat} (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < r2a2CapMinStepUnitWork) :
    ∃ target : ℕ, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent w.iface,
        WithinCostedPolyClass (r2a2CapWorkClass w hTwo)
          ⟨(r2a2CapStateBounds w).maxBytes, (r2a2CapStateBounds w).maxEncodeSteps,
            (r2a2CapStateBounds w).maxDecodeSteps, (r2a2CapStateBounds w).maxHeapBytes, work⟩
          costed →
        twoStepRewardAdaptScore w costed.agent < target)
      tightWork (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat :=
  (r2a2Cap_workOnly_classResourceGap w hTwo hTightPos hTightHi).workDependent Nat.lt_irrefl

end AcornVerif.R2A2CapPolyWork


