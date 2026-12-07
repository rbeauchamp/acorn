module

public import AcornVerif.Intent.Decisions
public import AcornVerif.V2.AgentV2Core

@[expose] public section

namespace AcornVerif.Intent.WorldInterfaceImplementation

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.Intent.Decisions AcornVerif.Intent.WorldInterface
open AcornVerif.V2.AgentV2Core

structure WireObs (iface : PolyInterface) where
  obs : StructuredObs iface.maxTokens iface.maxScalars
  available : ActionMask iface.maxActions
  signals : Vector Binary32 iface.signalCount
  deriving DecidableEq

structure PolyWireWorld (w : WireInterface) where
  State : Type
  start : State
  obs : State → StructuredObs w.iface.maxTokens w.iface.maxScalars
  mask : State → ActionMask w.iface.maxActions
  signals : State → Vector Binary32 w.iface.signalCount
  reward : State → Rat
  encodeReward : Rat → Binary32
  step : State → PolyAction w.iface → State

def PolyWireWorld.observe {w : WireInterface} (W : PolyWireWorld w) (s : W.State) :
    WireObs w.iface :=
  ⟨W.obs s, W.mask s, W.signals s⟩

def PolyWireWorld.perceptOf {w : WireInterface} (W : PolyWireWorld w) (s : W.State) :
    PolyPercept w.iface :=
  ⟨W.obs s, W.mask s, W.encodeReward (W.reward s), W.signals s⟩

def PolyWireWorld.toWorld {w : WireInterface} (W : PolyWireWorld w) :
    WorldInterface.World where
  State := W.State
  Obs := WireObs w.iface
  Act := PolyAction w.iface
  start := W.start
  observe := W.observe
  reward := W.reward
  available s a := PolyAction.Legal (W.mask s) a
  step := W.step

def worldInterfaceWireAgent {AgentState : WireInterface → Type} (w : WireInterface) (seed : UInt64)
    (encodeReward : Rat → Binary32) (factory : PolyWireFactory AgentState) :
    WorldInterface.Agent (WireObs w.iface) (PolyAction w.iface) where
  Memory := AgentState w
  initial := factory.init w seed
  act mem pair :=
    factory.step w mem ⟨pair.1.obs, pair.1.available, encodeReward pair.2, pair.1.signals⟩

def wireWorldSystem {AgentState : WireInterface → Type} (w : WireInterface) (seed : UInt64)
    (W : PolyWireWorld w) (factory : PolyWireFactory AgentState) :
    WorldInterface.System :=
  couple W.toWorld (worldInterfaceWireAgent w seed W.encodeReward factory)

theorem wireWorldSystem_meets {AgentState : WireInterface → Type}
    (w : WireInterface) (seed : UInt64) (W : PolyWireWorld w)
    (factory : PolyWireFactory AgentState)
    (hLegal : ∀ (state : AgentState w) (s : W.State),
      PolyAction.Legal (W.mask s) (factory.step w state (W.perceptOf s)).1) :
    worldInterface.Meets (wireWorldSystem w seed W factory) := by
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ s m _ => hLegal m s, fun _ _ s _ _ => (W.mask s).nonempty,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => ?_⟩, ⟨false, rfl⟩⟩
  have hgo : (wireWorldSystem w seed W factory).goesOn s m (ins t₀) = true := h.2
  rw [hstop t₀ (Nat.le_refl _)] at hgo
  exact Bool.noConfusion hgo

theorem v2WireFactory_meets_worldInterface_for_all (w : WireInterface) (seed : UInt64)
    (W : PolyWireWorld w) :
    worldInterface.Meets (wireWorldSystem w seed W v2WireFactory) :=
  wireWorldSystem_meets w seed W v2WireFactory fun state s =>
    v2WireFactory_legal w state (W.perceptOf s)

private theorem openingHandshake_decodePayloadExact (w : WireInterface) (seed : UInt64) :
    let msg : OpeningMessage := .handshake ⟨currentProtocolVersion, w, seed⟩
    let payload := openingMessageFormat.encode msg
    ¬ maxWirePayloadBytes < payload.length ∧
      decodePayloadExact openingMessageFormat payload = .ok msg := by
  intro msg payload
  have hBound : payload.length ≤ maxWirePayloadBytes :=
    Nat.le_trans (openingMessageFormat_boundedExact.encodedBounded msg)
      (by rw [openingMessageFormat_bounds_maxBytes]; exact openingMessageMaxPayloadBytes_le)
  have hNotGt : ¬ maxWirePayloadBytes < payload.length := Nat.not_lt.mpr hBound
  have hLaw := openingMessageFormat_boundedExact.exact.lawful msg []
  rw [List.append_nil] at hLaw
  refine ⟨hNotGt, ?_⟩
  unfold decodePayloadExact
  rw [ite_eq_right hNotGt, hLaw]

theorem factory_session_openPayload_ok {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hAdmit : factory.admitInterface w = true) :
    Session.openPayload factory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .ok (.opened w
        ((agentMessageFormat w).encode
          (.handshakeAck ⟨currentProtocolVersion, factory.agentId, factory.buildId,
            factory.envelope w⟩))
        (.active (factory.init w seed) 0)) := by
  have ⟨hNotGt, hDec⟩ := openingHandshake_decodePayloadExact w seed
  have hTag : (tagHandshake == tagStepPercept) = false := by decide
  unfold Session.openPayload
  rw [ite_eq_right hNotGt]
  have hEnc : openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      tagHandshake :: handshakeFormat.encode ⟨currentProtocolVersion, w, seed⟩ := rfl
  rw [hEnc]
  simp only [hTag, Bool.false_eq_true, ↓reduceIte]
  rw [← hEnc, hDec]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hAdmit, Bool.not_true,
    Session.step, PolyWireFactory.opsFor]

theorem factory_session_openPayload_rejected {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hReject : factory.admitInterface w = false) :
    Session.openPayload factory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .error .interfaceMismatch := by
  have ⟨hNotGt, hDec⟩ := openingHandshake_decodePayloadExact w seed
  have hTag : (tagHandshake == tagStepPercept) = false := by decide
  unfold Session.openPayload
  rw [ite_eq_right hNotGt]
  have hEnc : openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      tagHandshake :: handshakeFormat.encode ⟨currentProtocolVersion, w, seed⟩ := rfl
  rw [hEnc]
  simp only [hTag, Bool.false_eq_true, ↓reduceIte]
  rw [← hEnc, hDec]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hReject, Bool.not_false]

theorem v2WireFactory_session_openPayload_ok (w : WireInterface) (seed : UInt64)
    (hAdmit : v2WireFactory.admitInterface w = true) :
    Session.openPayload v2WireFactory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .ok (.opened w
        ((agentMessageFormat w).encode
          (.handshakeAck ⟨currentProtocolVersion, v2WireFactory.agentId, v2WireFactory.buildId,
            v2WireFactory.envelope w⟩))
        (.active (v2WireFactory.init w seed) 0)) :=
  factory_session_openPayload_ok v2WireFactory w seed hAdmit

theorem v2WireFactory_session_handshake_ok (w : WireInterface) (seed : UInt64) :
    Session.step (v2WireFactory.opsFor w) .awaitingHandshake
        (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      .ok (.handshakeAck ⟨currentProtocolVersion, v2WireFactory.agentId,
          v2WireFactory.buildId, v2WireFactory.envelope w⟩,
        .active (v2WireFactory.init w seed) 0) := by
  simp only [Session.step, PolyWireFactory.opsFor, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]

theorem v2WireFactory_session_step_matches (w : WireInterface) (seed : UInt64)
    (W : PolyWireWorld w) (state : WireState w) (stepIndex : UInt64) (s : W.State) :
    let ans := (wireWorldSystem w seed W v2WireFactory).act state (W.observe s, W.reward s)
    Session.step (v2WireFactory.opsFor w) (.active state stepIndex.toNat)
        (.stepPercept ⟨stepIndex, W.perceptOf s⟩) =
      .ok (.stepAction ⟨stepIndex, ans.1⟩, .active ans.2 (stepIndex.toNat + 1)) := by
  have hLegal : (W.mask s).allowed[(v2WireFactory.step w state
      ⟨W.obs s, W.mask s, W.encodeReward (W.reward s), W.signals s⟩).1] = true :=
    v2WireFactory_legal w state (W.perceptOf s)
  simp only [Session.step, PolyWireFactory.opsFor, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, wireWorldSystem, couple, worldInterfaceWireAgent, PolyWireWorld.observe,
    PolyWireWorld.perceptOf]
  exact ite_eq_left hLegal

theorem v2WireFactory_session_close_ok (w : WireInterface) (state : WireState w)
    (stepCount : Nat) (reason : CloseReason) :
    Session.step (v2WireFactory.opsFor w) (.active state stepCount)
        (.close ⟨stepCount.toUInt64, reason⟩) =
      .ok (.close ⟨stepCount.toUInt64, reason⟩, .closed stepCount reason) :=
  rfl

def maskCycleInterface : PolyInterface :=
  ⟨⟨3, by decide⟩, 1, 0, 0⟩

def maskCycleWireInterface : WireInterface :=
  ⟨maskCycleInterface, by decide, by decide, by decide, by decide⟩

def maskCycleAct0 : PolyAction maskCycleInterface := ⟨0, by decide⟩

def maskCycleAct1 : PolyAction maskCycleInterface := ⟨1, by decide⟩

def maskCycleAct2 : PolyAction maskCycleInterface := ⟨2, by decide⟩

inductive MaskWorldState where
  | playing (flag : Bool)
  | locked
  | gameOver
  deriving DecidableEq

def maskPlaying : ActionMask maskCycleInterface.maxActions where
  allowed := #v[true, true, false]
  nonempty := ⟨maskCycleAct0, by decide⟩

def maskLocked : ActionMask maskCycleInterface.maxActions where
  allowed := #v[false, true, true]
  nonempty := ⟨maskCycleAct1, by decide⟩

def maskGameOver : ActionMask maskCycleInterface.maxActions where
  allowed := #v[false, false, true]
  nonempty := ⟨maskCycleAct2, by decide⟩

def maskObsOfTag (tag : UInt64) : StructuredObs 1 0 where
  tokens := [⟨0, tag⟩]
  tokensBounded := Nat.le_refl 1
  scalars := #v[]
  scalarMask := #v[]

def maskCycleObs : MaskWorldState → StructuredObs 1 0
  | .playing _ => maskObsOfTag 0
  | .locked => maskObsOfTag 1
  | .gameOver => maskObsOfTag 2

def maskCycleMask : MaskWorldState → ActionMask maskCycleInterface.maxActions
  | .playing _ => maskPlaying
  | .locked => maskLocked
  | .gameOver => maskGameOver

def maskCycleReward : MaskWorldState → Rat
  | .playing _ => 0
  | .locked => 1
  | .gameOver => -1

def encodeTernaryReward (r : Rat) : Binary32 :=
  if r = 1 then Binary32.one
  else if r = -1 then Binary32.one.negate
  else Binary32.zero

def maskCycleStep (s : MaskWorldState) (a : PolyAction maskCycleInterface) : MaskWorldState :=
  match s with
  | .playing flag =>
    if a.val = 0 then .locked
    else if a.val = 1 then .gameOver
    else .playing (!flag)
  | .locked =>
    if a.val = 1 then .gameOver
    else if a.val = 2 then .playing true
    else .locked
  | .gameOver =>
    if a.val = 2 then .playing false
    else .gameOver

def maskCycleWireWorld : PolyWireWorld maskCycleWireInterface where
  State := MaskWorldState
  start := .playing false
  obs := maskCycleObs
  mask := maskCycleMask
  signals _ := #v[]
  reward := maskCycleReward
  encodeReward := encodeTernaryReward
  step := maskCycleStep

private theorem fin3_cases (a : PolyAction maskCycleInterface) :
    a = maskCycleAct0 ∨ a = maskCycleAct1 ∨ a = maskCycleAct2 := by
  rcases a with ⟨v, hv⟩
  change v < 3 at hv
  have hCases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem maskCycleWireWorld_distinct_proper_masks :
    maskPlaying.allowed ≠ maskLocked.allowed ∧
      maskPlaying.allowed ≠ maskGameOver.allowed ∧
      maskLocked.allowed ≠ maskGameOver.allowed ∧
      (∃ a : PolyAction maskCycleInterface, ¬ PolyAction.Legal maskPlaying a) ∧
      (∃ a : PolyAction maskCycleInterface, ¬ PolyAction.Legal maskLocked a) ∧
      (∃ a : PolyAction maskCycleInterface, ¬ PolyAction.Legal maskGameOver a) :=
  ⟨by decide, by decide, by decide,
    ⟨maskCycleAct2, by decide⟩,
    ⟨maskCycleAct0, by decide⟩,
    ⟨maskCycleAct0, by decide⟩⟩

theorem maskCycleWireWorld_partialObs :
    MaskWorldState.playing false ≠ MaskWorldState.playing true ∧
      maskCycleWireWorld.observe (.playing false) =
        maskCycleWireWorld.observe (.playing true) :=
  ⟨by decide, rfl⟩

private theorem binary32_negOne_numerical :
    AcornVerif.CurrentArithmetic.numerical32 Binary32.one.negate = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1
  norm_num

theorem maskCycleWireWorld_reward_exact (s : MaskWorldState) :
    AcornVerif.CurrentArithmetic.numerical32
        (maskCycleWireWorld.encodeReward (maskCycleWireWorld.reward s)) =
      maskCycleWireWorld.reward s := by
  cases s with
  | playing _ =>
    change AcornVerif.CurrentArithmetic.numerical32 Binary32.zero = 0
    exact AcornVerif.V2.RealSwiftTd.binary32_zero_numerical
  | locked =>
    change AcornVerif.CurrentArithmetic.numerical32 Binary32.one = 1
    exact AcornVerif.V2.RealSwiftTd.binary32_one_numerical
  | gameOver =>
    change AcornVerif.CurrentArithmetic.numerical32 Binary32.one.negate = -1
    exact binary32_negOne_numerical

theorem maskCycleWireWorld_reset_on_gameOver :
    maskCycleWireWorld.step .gameOver maskCycleAct2 = .playing false ∧
      ∀ a : PolyAction maskCycleInterface,
        PolyAction.Legal (maskCycleWireWorld.mask .gameOver) a ↔ a = maskCycleAct2 := by
  refine ⟨rfl, fun a => ?_⟩
  rcases fin3_cases a with rfl | rfl | rfl
  · change PolyAction.Legal maskGameOver maskCycleAct0 ↔ maskCycleAct0 = maskCycleAct2
    decide
  · change PolyAction.Legal maskGameOver maskCycleAct1 ↔ maskCycleAct1 = maskCycleAct2
    decide
  · change PolyAction.Legal maskGameOver maskCycleAct2 ↔ maskCycleAct2 = maskCycleAct2
    decide

def worldInterfaceView (factory : PolyWireFactory WireState) : WorldInterface.System :=
  wireWorldSystem maskCycleWireInterface 0 maskCycleWireWorld factory

theorem v2WireFactory_meets_worldInterface :
    worldInterface.Meets (worldInterfaceView v2WireFactory) :=
  v2WireFactory_meets_worldInterface_for_all maskCycleWireInterface 0 maskCycleWireWorld

private theorem worldInterfaceView_changesActions_of_meets
    (factory : PolyWireFactory WireState)
    (hMeets : worldInterface.Meets (worldInterfaceView factory)) :
    allowsChangingActions.holds (worldInterfaceView factory) := by
  let sys := worldInterfaceView factory
  have hTake0 : sys.Takes neverStop 0 (.playing false) sys.initial := takes_first rfl
  have hLegal0 : sys.available (.playing false)
      (sys.answer (.playing false) sys.initial (neverStop 0)).1 :=
    (worldInterface_meets.mp hMeets).2.2.1
      neverStop 0 (.playing false) sys.initial hTake0
  have hReach1 : sys.Reaches neverStop 1
      (maskCycleStep (.playing false) (sys.answer (.playing false) sys.initial (neverStop 0)).1)
      (sys.answer (.playing false) sys.initial (neverStop 0)).2 :=
    .next hTake0.1 hTake0.2
  rcases fin3_cases (sys.answer (.playing false) sys.initial (neverStop 0)).1 with hA | hA | hA
  · rw [hA] at hReach1
    refine ⟨neverStop, 1, .locked, (sys.answer (.playing false) sys.initial (neverStop 0)).2,
      maskCycleAct0, hReach1, ?_, ?_⟩
    · change PolyAction.Legal maskPlaying maskCycleAct0; decide
    · change ¬ PolyAction.Legal maskLocked maskCycleAct0; decide
  · rw [hA] at hReach1
    refine ⟨neverStop, 1, .gameOver, (sys.answer (.playing false) sys.initial (neverStop 0)).2,
      maskCycleAct0, hReach1, ?_, ?_⟩
    · change PolyAction.Legal maskPlaying maskCycleAct0; decide
    · change ¬ PolyAction.Legal maskGameOver maskCycleAct0; decide
  · rw [hA] at hLegal0
    change PolyAction.Legal maskPlaying maskCycleAct2 at hLegal0
    exact absurd hLegal0 (by decide)

theorem v2WireFactory_worldInterface_changesActions :
    allowsChangingActions.holds (worldInterfaceView v2WireFactory) :=
  worldInterfaceView_changesActions_of_meets v2WireFactory v2WireFactory_meets_worldInterface

def constAction0WireFactory : PolyWireFactory WireState where
  agentId := ⟨[99, 111, 110, 115, 116, 45, 97, 48], by decide⟩
  buildId := ⟨[99, 111, 110, 115, 116, 45, 97, 48], by decide⟩
  envelope := v2WireFactory.envelope
  admitInterface _ := true
  init w seed := State.initial (AgentConfig.forWire w) seed
  step w state _ := (⟨0, w.iface.maxActions.positive⟩, state)

def rejectAllWireFactory : PolyWireFactory WireState :=
  { v2WireFactory with admitInterface := fun _ => false }

theorem rejectAllWireFactory_session_openPayload_rejected (w : WireInterface) (seed : UInt64) :
    Session.openPayload rejectAllWireFactory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .error .interfaceMismatch :=
  factory_session_openPayload_rejected rejectAllWireFactory w seed rfl

theorem worldInterfaceView_refutes_anyConstAction (factory : PolyWireFactory WireState)
    (a : PolyAction maskCycleInterface)
    (hConst : ∀ state percept, (factory.step maskCycleWireInterface state percept).1 = a) :
    ¬ worldInterfaceDeliverable.record.Meets (worldInterfaceView factory) := by
  intro hMeets
  have hAvail := (worldInterface_meets.mp hMeets).2.2.1
  let sys := worldInterfaceView factory
  have hTake0 : sys.Takes neverStop 0 (.playing false) sys.initial := takes_first rfl
  have hAns0 : (sys.answer (.playing false) sys.initial (neverStop 0)).1 = a :=
    hConst sys.initial (maskCycleWireWorld.perceptOf (.playing false))
  have hLegal0 := hAvail neverStop 0 (.playing false) sys.initial hTake0
  rw [hAns0] at hLegal0
  have hReach1 : sys.Reaches neverStop 1
      (maskCycleStep (.playing false) a)
      (sys.answer (.playing false) sys.initial (neverStop 0)).2 := by
    have hNext := System.Reaches.next hTake0.1 hTake0.2
    change sys.Reaches neverStop 1
      (maskCycleStep (.playing false) (sys.answer (.playing false) sys.initial (neverStop 0)).1)
      (sys.answer (.playing false) sys.initial (neverStop 0)).2 at hNext
    rw [hAns0] at hNext
    exact hNext
  rcases fin3_cases a with rfl | rfl | rfl
  · have hTake1 : sys.Takes neverStop 1 .locked
        (sys.answer (.playing false) sys.initial (neverStop 0)).2 :=
      ⟨hReach1, rfl⟩
    have hLegal1 := hAvail neverStop 1 .locked _ hTake1
    have hAns1 : (sys.answer .locked
        (sys.answer (.playing false) sys.initial (neverStop 0)).2 (neverStop 1)).1 =
        maskCycleAct0 :=
      hConst _ (maskCycleWireWorld.perceptOf .locked)
    rw [hAns1] at hLegal1
    change PolyAction.Legal maskLocked maskCycleAct0 at hLegal1
    exact absurd hLegal1 (by decide)
  · have hTake1 : sys.Takes neverStop 1 .gameOver
        (sys.answer (.playing false) sys.initial (neverStop 0)).2 :=
      ⟨hReach1, rfl⟩
    have hLegal1 := hAvail neverStop 1 .gameOver _ hTake1
    have hAns1 : (sys.answer .gameOver
        (sys.answer (.playing false) sys.initial (neverStop 0)).2 (neverStop 1)).1 =
        maskCycleAct1 :=
      hConst _ (maskCycleWireWorld.perceptOf .gameOver)
    rw [hAns1] at hLegal1
    change PolyAction.Legal maskGameOver maskCycleAct1 at hLegal1
    exact absurd hLegal1 (by decide)
  · change PolyAction.Legal maskPlaying maskCycleAct2 at hLegal0
    exact absurd hLegal0 (by decide)

theorem worldInterfaceView_refutes_const :
    ¬ worldInterfaceDeliverable.record.Meets (worldInterfaceView constAction0WireFactory) :=
  worldInterfaceView_refutes_anyConstAction constAction0WireFactory maskCycleAct0 fun _ _ => rfl

theorem worldInterfaceView_no_const_impl :
    ¬ ∃ v : ImplementationVia worldInterfaceDeliverable worldInterfaceView,
      v.subject = constAction0WireFactory :=
  ImplementationVia.refutes worldInterfaceView_refutes_const

theorem worldInterfaceView_nonConstant :
    worldInterfaceView constAction0WireFactory ≠ worldInterfaceView v2WireFactory :=
  fun heq => worldInterfaceView_refutes_const (heq ▸ v2WireFactory_meets_worldInterface)

theorem worldInterfaceView_nonConstant_of
    (v : ImplementationVia worldInterfaceDeliverable worldInterfaceView) :
    worldInterfaceView constAction0WireFactory ≠ worldInterfaceView v.subject :=
  v.nonConstant_of_refuted worldInterfaceView_refutes_const

end AcornVerif.Intent.WorldInterfaceImplementation
