module

public import Regula.Contract
import all Regula.Contract
public import AcornVerif.CurrentAgent
public import AcornVerif.CurrentCheckpoint
public import AcornVerif.CurrentControl
public import AcornVerif.CurrentExponential
public import AcornVerif.CurrentTemporal
public import AcornVerif.TemporalSupport

@[expose] public section

namespace AcornVerif.Decisions
open Acorn Acorn.Checkpoint Acorn.Features Acorn.Handcrafted Acorn.Lifetime
open Acorn.Handcrafted.FeatureProfile (Resumable)

private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

def bank : Features.Config :=
  ⟨0, 1, by decide, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide, 0, .zero, .zero⟩⟩

def narrow : Dimension := ⟨1, by decide, ⟨0, rfl⟩, by decide⟩

def resumable : FeatureProfile := ⟨.final, .perStep, .declared, .learned⟩

def construction (profile : FeatureProfile) : AgentConstruction :=
  ⟨profile, .discounted, .none, .learnThenAct, bank, narrow⟩

def control : Acorn.Config := ⟨.control, .differential⟩

def first : FeatIdx narrow := ⟨0, by decide⟩

def traced : NumericState control narrow :=
  let fresh := NumericState.initial control narrow
  { fresh with transient := { fresh.transient with z := #v[⟨⟨0x3f800000⟩⟩] } }

private theorem sum_written {quantity : Quantity} {words : SumWords}
    {record : SumCount quantity} (admitted : admitSum quantity words = some record) :
    words = sumWords record := by
  unfold admitSum at admitted
  rw [SumCount.admit_def] at admitted
  split at admitted
  · cases admitted
    rfl
  · exact nomatch admitted

theorem sum_admit : Regula.ExecutableContract admitSum (fun admit =>
    Regula.Decides (· = true)
      (fun input : Quantity × SumWords => ∃ record : SumCount input.1, input.2 = sumWords record)
      (Regula.Dependent.isSome fun input : Quantity × SumWords => admit input.1 input.2)) :=
  ⟨.of_iff
    (fun input => ⟨fun accepted => by
        obtain ⟨record, admitted⟩ := Option.isSome_iff_exists.mp accepted
        exact ⟨record, sum_written admitted⟩,
      fun ⟨record, written⟩ => by
        change (admitSum input.1 input.2).isSome = true
        rw [written, CurrentImage.sum_roundtrip]
        rfl⟩)
    ⟨(.reward, (0, ⟨0⟩)), by
      simp only [Regula.Dependent.isSome, admitSum, SumCount.admit_def]
      decide⟩
    ⟨(.reward, (1, ⟨0x4000000000000000⟩)), by
      simp only [Regula.Dependent.isSome, admitSum, SumCount.admit_def]
      decide⟩⟩

theorem sum_admit_value : Regula.ExecutableContract admitSum (fun admit =>
    ∀ (quantity : Quantity) (record : SumCount quantity),
      admit quantity (sumWords record) = some record) :=
  ⟨fun _ => CurrentImage.sum_roundtrip⟩

private theorem payload_written {construction : AgentConstruction}
    {payload : Payload} {image : construction.Image}
    (admitted : admitPayload construction payload = .ok image) :
    Resumable construction.profile ∧ payload = imagePayload construction image := by
  obtain ⟨⟨version, capacity, learners, seed, clock, criterion, gain, tilings, units, supported,
    order⟩, body⟩ := payload
  unfold admitPayload at admitted
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    at admitted
  split at admitted <;> try contradiction
  rename_i rate headerAdmitted
  split at admitted <;> try contradiction
  rename_i read rest decoded
  split at admitted <;> try contradiction
  rename_i checks
  cases admitted
  obtain ⟨empty, clockWord, gainWord⟩ := checks
  subst empty
  have body := (CurrentImage.imageFormat_exact construction).canonical _ _ _ decoded
  rw [List.append_nil] at body
  subst body
  obtain ⟨rfl, rfl, rateAdmitted, rfl, rfl, rfl, enabled, rfl, rfl, unitsCount, rfl⟩ :=
    (admitHeader_checks construction _ rate).mp headerAdmitted
  have resumable : Resumable construction.profile :=
    (FeatureProfile.checkpoint_iff _).mp enabled
  have countWord : construction.config.units.count.toUInt32.toNat =
      construction.config.units.count :=
    Nat.mod_eq_of_lt (by have := construction.config.units.bounded; omega)
  have unitsWord : units = construction.config.units.count.toUInt32 :=
    UInt32.toNat_inj.mp (unitsCount.trans countWord.symm)
  subst unitsWord clockWord gainWord
  refine ⟨resumable, ?_⟩
  simp only [imagePayload, resumable, ↓reduceIte]

private theorem candidate_written {construction : AgentConstruction} {bytes : List UInt8}
    {image : construction.Image} (loaded : loadCandidate construction bytes = .ok image) :
    Resumable construction.profile ∧
      bytes = encode (imagePayload construction image) := by
  unfold loadCandidate at loaded
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at loaded
  split at loaded <;> try contradiction
  split at loaded <;> try contradiction
  split at loaded <;> try contradiction
  split at loaded <;> try contradiction
  rename_i payload decoded
  obtain ⟨resumable, written⟩ := payload_written loaded
  exact ⟨resumable, by rw [decode_written _ _ decoded, written]⟩

private theorem payload_iff (construction : AgentConstruction)
    (payload : Payload) :
    (admitPayload construction payload).isOk = true ↔
      ∃ image : construction.Image, Resumable construction.profile ∧
        payload = imagePayload construction image := by
  constructor
  · intro accepted
    cases admitted : admitPayload construction payload with
    | error refusal =>
      rw [admitted] at accepted
      exact absurd accepted Bool.false_ne_true
    | ok image => exact ⟨image, payload_written admitted⟩
  · rintro ⟨image, supported, written⟩
    rw [written, CurrentCheckpoint.image_roundtrip construction image
      ((FeatureProfile.checkpoint_iff _).mpr supported)]
    rfl

theorem payload_admit : Regula.ExecutableContract admitPayload (fun admit =>
    ∀ (construction : AgentConstruction) (payload : Payload),
      (admit construction payload).isOk = true ↔
        ∃ image : construction.Image, Resumable construction.profile ∧
          payload = imagePayload construction image) :=
  ⟨payload_iff⟩

theorem payload_admit_value : Regula.ExecutableContract admitPayload (fun admit =>
    ∀ (construction : AgentConstruction) (image : construction.Image),
      construction.profile.checkpointSupported = true →
        admit construction (imagePayload construction image) = .ok image) :=
  ⟨CurrentCheckpoint.image_roundtrip⟩

private theorem candidate_iff (construction : AgentConstruction) (bytes : List UInt8) :
    (loadCandidate construction bytes).isOk = true ↔
      ∃ image : construction.Image, Resumable construction.profile ∧
        bytes = encode (imagePayload construction image) := by
  constructor
  · intro accepted
    cases loaded : loadCandidate construction bytes with
    | error refusal =>
      rw [loaded] at accepted
      exact absurd accepted Bool.false_ne_true
    | ok image => exact ⟨image, candidate_written loaded⟩
  · rintro ⟨image, supported, written⟩
    rw [written, CurrentCheckpoint.candidate_roundtrip construction image
      ((FeatureProfile.checkpoint_iff _).mpr supported)]
    rfl

theorem candidate_load : Regula.ExecutableContract loadCandidate (fun load =>
    ∀ (construction : AgentConstruction) (bytes : List UInt8),
      (load construction bytes).isOk = true ↔
        ∃ image : construction.Image, Resumable construction.profile ∧
          bytes = encode (imagePayload construction image)) :=
  ⟨candidate_iff⟩

theorem candidate_load_value : Regula.ExecutableContract loadCandidate (fun load =>
    ∀ (construction : AgentConstruction) (image : construction.Image),
      construction.profile.checkpointSupported = true →
        load construction (encode (imagePayload construction image)) = .ok image) :=
  ⟨CurrentCheckpoint.candidate_roundtrip⟩

theorem exp_saturation : Regula.ExecutableContract Portable.expSaturation
    (Regula.Decides (· = none)
      (fun value : Binary32 => value.Finite ∧
        (Binary32.mk Acorn.Constants.expUnderflowBits).Less value ∧
          value.Less ⟨Acorn.Constants.expOverflowBits⟩)) :=
  ⟨{ sound := fun value admitted => by
       have ends := CurrentExponential.expSaturation_ends value
       rw [admitted] at ends
       exact ⟨ends.1, (Binary32.less_iff _ _).mp ends.2.1, (Binary32.less_iff _ _).mp ends.2.2⟩
     accepted := ⟨.zero, by decide⟩
     complete := fun value ⟨finite, above, below⟩ => by
       have above := (Binary32.less_iff _ _).mpr above
       have below := (Binary32.less_iff _ _).mpr below
       have ends := CurrentExponential.expSaturation_ends value
       cases saturated : Portable.expSaturation value with
       | none => rfl
       | some result =>
         rw [saturated] at ends
         have number : value.isNaN = false := by
           cases nan : value.isNaN with
           | false => rfl
           | true =>
             rw [Binary32.isNaN_eq_magnitude] at nan
             have high := of_decide_eq_true nan
             unfold Binary32.Finite at finite
             omega
         simp [number, above, below] at ends
     refused := ⟨⟨0x7fc00000⟩, by decide⟩ }⟩

structure ClearAt where
  config : Acorn.Config
  dimension : Dimension
  state : NumericState config dimension
  index : FeatIdx dimension

theorem learner_clear : Regula.ExecutableContract @NumericState.clearAt (fun clearAt =>
    Regula.Decides (· = true)
      (fun input : ClearAt =>
        CurrentLearner.registers input.state input.index = Vector.replicate 9 .zero)
      (fun input : ClearAt => @clearAt input.config input.dimension input.state input.index)) :=
  ⟨decides (fun input => CurrentLearnerCheck.clearAt_iff input.state input.index)
    ⟨⟨control, narrow, NumericState.initial _ _, first⟩,
      by simp only [CurrentLearner.registers, NumericState.initial,
        TransientState.zero_def]; decide⟩
    ⟨⟨control, narrow, traced, first⟩,
      by simp only [CurrentLearner.registers, traced, NumericState.initial,
        TransientState.zero_def]; decide⟩⟩

theorem learner_resumable : Regula.ExecutableContract @NumericState.resumable (fun resumable =>
    ∀ {config : Acorn.Config} {dimension : Dimension} (state : NumericState config dimension)
      (phase : Bool),
      resumable state phase = true ↔ CurrentLearner.ScheduleInv state phase) :=
  ⟨CurrentLearnerCheck.resumable_iff⟩

structure InterestPotential where
  config : Features.Config
  dimension : Dimension
  interest : Interest config
  features : SwiftTd.ActiveSet dimension
  declared : DeclaredPotentials

theorem interest_potential : Regula.ExecutableContract @Interest.potential (fun potential =>
    Regula.Decides (·.isSome = true)
      (fun input : InterestPotential => (∃ assignment, input.interest = .learned assignment) ∨
        ∃ origin tag, input.interest = .declared origin tag ∧ origin = input.declared.origin)
      (fun input : InterestPotential =>
        @potential input.config input.dimension input.interest input.features
          input.declared)) :=
  ⟨decides
    (fun ⟨config, _, interest, features, declared⟩ => by
      change (interest.potential features declared).isSome = true ↔
        (∃ assignment, interest = .learned assignment) ∨
          ∃ origin tag, interest = .declared origin tag ∧ origin = declared.origin
      cases interest with
      | learned assignment =>
        exact ⟨fun _ => .inl ⟨assignment, rfl⟩, fun _ => by rw [Interest.potential_def]; rfl⟩
      | declared origin tag =>
        by_cases same : origin = declared.origin
        · rw [show (Interest.declared (config := config) origin tag).potential features
            declared = some (declared.values.get tag) from by
              rw [Interest.potential_def]; exact ite_eq_left same]
          exact ⟨fun _ => .inr ⟨origin, tag, rfl, same⟩, fun _ => rfl⟩
        · rw [CurrentTemporal.declared_refusal origin tag features declared same]
          refine ⟨fun accepted => absurd accepted (by decide), ?_⟩
          rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩, matched⟩)
          exact absurd matched same)
    ⟨⟨bank, narrow, .declared .cumulants ⟨0, by decide⟩, .empty narrow,
      ⟨.cumulants, .replicate _ false⟩⟩, .inr ⟨.cumulants, ⟨0, by decide⟩, rfl, rfl⟩⟩
    ⟨⟨bank, narrow, .declared .spatialPotentials ⟨0, by decide⟩, .empty narrow,
      ⟨.cumulants, .replicate _ false⟩⟩, by rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩, ⟨⟩⟩)⟩⟩

theorem interest_potential_declared : Regula.ExecutableContract @Interest.potential
    (fun potential =>
    ∀ {config : Features.Config} {dimension : Dimension} (origin : Departure)
      (tag : Fin Acorn.FeatureConstants.skillCount) (features : SwiftTd.ActiveSet dimension)
      (declared : DeclaredPotentials), origin ≠ declared.origin →
        potential (Interest.declared (config := config) origin tag) features declared = none) :=
  ⟨CurrentTemporal.declared_refusal⟩

private theorem load_resumable (construction : AgentConstruction) (receiver : construction.State)
    (bytes : List UInt8) (accepted : (Checkpoint.load construction receiver bytes).isOk = true) :
    Resumable construction.profile := by
  cases supported : construction.profile.checkpointSupported with
  | true => exact (FeatureProfile.checkpoint_iff _).mp supported
  | false =>
    have refused : (Checkpoint.load construction receiver bytes).isOk = false := by
      unfold Checkpoint.load
      split
      · rfl
      · rename_i image admitted
        rw [AgentConstruction.State.restore_refuses receiver image ⟨_, admitted⟩ supported]
        rfl
    rw [refused] at accepted
    exact absurd accepted Bool.false_ne_true

structure Load where
  construction : AgentConstruction
  receiver : construction.State
  bytes : List UInt8

theorem checkpoint_load : Regula.ExecutableContract Checkpoint.load (fun load =>
    Regula.DecidesSoundly (· = true)
      (fun input : Load => Resumable input.construction.profile)
      (Regula.Dependent.isOk fun input : Load =>
        load input.construction input.receiver input.bytes)) :=
  ⟨⟨fun input accepted => load_resumable input.construction input.receiver input.bytes accepted,
    ⟨⟨construction resumable, AgentConstruction.initial _,
        encode (snapshot (construction resumable) (AgentConstruction.initial _))⟩,
      (Regula.Dependent.isOk_eq_true_iff _ _).mpr ⟨_, CurrentCheckpoint.save_load _ _ _ rfl⟩⟩⟩⟩

theorem checkpoint_load_accepts : Regula.ExecutableContract Checkpoint.load (fun load =>
    ∀ (construction : AgentConstruction) (source receiver : construction.State),
      construction.profile.mode = .final ∧ construction.profile.credit = .perStep ∧
        construction.profile.rate = .declared ∧ construction.profile.subtasks = .learned →
      load construction receiver (encode (snapshot construction source)) = .ok source) :=
  ⟨fun construction source receiver resumable =>
    CurrentCheckpoint.save_load construction receiver source
      ((FeatureProfile.checkpoint_iff construction.profile).mpr resumable)⟩

private theorem loadKeeping_ok_snd {c : AgentConstruction} {r s : c.State} {b : List UInt8}
    (loaded : Checkpoint.load c r b = .ok s) :
    (Checkpoint.loadKeeping c r b).2 = none := by
  unfold Checkpoint.loadKeeping
  rw [loaded]

private theorem loadKeeping_not_resumable_snd {c : AgentConstruction} (r : c.State)
    (b : List UInt8) (unsupported : ¬Resumable c.profile) :
    (Checkpoint.loadKeeping c r b).2.isSome = true := by
  unfold Checkpoint.loadKeeping
  cases loading : Checkpoint.load c r b with
  | error _ => rfl
  | ok _ => exact absurd (load_resumable c r b (by rw [loading]; rfl)) unsupported

theorem load_keeping : Regula.ExecutableContract Checkpoint.loadKeeping (fun keeping =>
    (∀ (construction : AgentConstruction) (receiver : construction.State) (bytes : List UInt8),
      (∀ error, Checkpoint.load construction receiver bytes = .error error →
        keeping construction receiver bytes = (receiver, some error)) ∧
        ∀ restored, Checkpoint.load construction receiver bytes = .ok restored →
          keeping construction receiver bytes = (restored, none)) ∧
      (keeping (construction resumable) (AgentConstruction.initial _)
        (encode (snapshot (construction resumable) (AgentConstruction.initial _)))).2 = none ∧
      (keeping (construction ⟨.final, .perStep, .declared, .spatial⟩)
        (AgentConstruction.initial _)
        (encode (snapshot (construction ⟨.final, .perStep, .declared, .spatial⟩)
          (AgentConstruction.initial _)))).2.isSome = true) :=
  ⟨⟨fun construction receiver bytes =>
    ⟨fun error rejected => Checkpoint.load_nonmutation construction receiver bytes error rejected,
      fun restored loaded => by unfold Checkpoint.loadKeeping; rw [loaded]⟩,
    loadKeeping_ok_snd (CurrentCheckpoint.save_load (construction resumable)
      (AgentConstruction.initial _) (AgentConstruction.initial _) rfl),
    loadKeeping_not_resumable_snd (AgentConstruction.initial _)
      (encode (snapshot (construction ⟨.final, .perStep, .declared, .spatial⟩)
        (AgentConstruction.initial _)))
      (by decide)⟩⟩

private theorem resume_saved_state (construction : AgentConstruction)
    (receiver source : construction.State)
    (supported : construction.profile.checkpointSupported = true) :
    resume construction receiver (encode (snapshot construction source)) =
      .ok source.beginSession := by
  unfold resume
  rw [CurrentCheckpoint.save_load construction receiver source supported]
  rfl

theorem checkpoint_resume : Regula.ExecutableContract Checkpoint.resume (fun resume =>
    Regula.DecidesSoundly (· = true)
      (fun input : Load => Resumable input.construction.profile)
      (Regula.Dependent.isOk fun input : Load =>
        resume input.construction input.receiver input.bytes)) :=
  ⟨⟨fun input accepted => load_resumable input.construction input.receiver input.bytes (by
      obtain ⟨state, resumed⟩ := (Regula.Dependent.isOk_eq_true_iff _ _).mp accepted
      change (Checkpoint.load input.construction input.receiver input.bytes).map _ = _ at resumed
      cases loading : Checkpoint.load input.construction input.receiver input.bytes with
      | error error => rw [loading] at resumed; cases resumed
      | ok restored => rfl),
    ⟨⟨construction resumable, AgentConstruction.initial _,
        encode (snapshot (construction resumable) (AgentConstruction.initial _))⟩,
      (Regula.Dependent.isOk_eq_true_iff _ _).mpr ⟨_, resume_saved_state _ _ _ rfl⟩⟩⟩⟩

theorem checkpoint_resume_accepts : Regula.ExecutableContract Checkpoint.resume (fun resume =>
    ∀ (construction : AgentConstruction) (source receiver : construction.State),
      construction.profile.mode = .final ∧ construction.profile.credit = .perStep ∧
        construction.profile.rate = .declared ∧ construction.profile.subtasks = .learned →
      resume construction receiver (encode (snapshot construction source)) =
        .ok source.beginSession) :=
  ⟨fun construction source receiver resumable =>
    resume_saved_state construction receiver source
      ((FeatureProfile.checkpoint_iff construction.profile).mpr resumable)⟩

theorem agent_input_edges : Regula.ExecutableContract @Agent.input (fun input =>
    ∀ {profile config criterion dimension planning}
      (before after : Agent Grid.interface profile config criterion dimension planning)
      (event : AgentInput config criterion dimension) (stopped : Bool),
      input before event = (after, stopped) → CurrentAgent.EdgeContract before event after) :=
  ⟨fun before after event stopped executed =>
    CurrentAgent.edge_contract before after event stopped executed⟩

theorem execute_prefix : Regula.ExecutableContract AgentConstruction.execute (fun execute =>
    ∀ (admitted : DefaultConstruction)
      (events : List (AgentInput admitted.construction.config admitted.construction.criterion
        admitted.construction.dimension)),
      CurrentAgent.SafePath admitted.construction.initial.agent events
        (execute admitted events).1.agent (execute admitted events).2) :=
  ⟨CurrentAgent.native_prefix⟩

theorem managed_words : Regula.ExecutableContract @managedWords (fun words =>
    ∀ {config : Acorn.Config} {dimension : Dimension} (learner : Managed config dimension),
      managedState (words learner) = learner.state ∧ (words learner).2.2.2.2.2 = learner.phase) :=
  ⟨fun learner => ⟨CurrentImage.managedState_words learner, rfl⟩⟩

theorem exploration_begins : Regula.ExecutableContract beginExploration (fun begin =>
    (∀ (count : Word.Count) (rate : SwiftTd.ExploreRate) (rng : Rng.Xoshiro256),
      (begin count rate rng).1.isSome =
        decide (((((rng.s1.toBitVec * 5#64).rotateLeft 7 * 9#64) >>> 11).toNat : ℚ) *
          (2 : ℚ) ^ (-53 : Int) < CurrentArithmetic.numerical32 rate.value)) ∧
      (begin ⟨1, by decide⟩ Handcrafted.declaredRate ⟨0, 0, 0, 0⟩).1.isSome = true ∧
      (begin ⟨1, by decide⟩ Handcrafted.declaredRate ⟨0, 0x80000000000000, 0, 0⟩).1.isSome =
        false) :=
  ⟨⟨fun count rate rng => by
      have output : (rng.next.1 >>> 11).toNat =
          (((rng.s1.toBitVec * 5#64).rotateLeft 7 * 9#64) >>> 11).toNat := by
        change ((Rng.rotateLeft (rng.s1 * 5) 7 * 9) >>> 11).toBitVec.toNat = _
        rw [UInt64.toBitVec_shiftRight, UInt64.toBitVec_mul, Rng.rotateLeft_toBitVec,
          UInt64.toBitVec_mul, BitVec.ushiftRight_eq']
        rfl
      rw [← output, ← TemporalSupport.branch_exact]
      cases branch : rng.nextF64.1.less (Conversion.widen rate.value) <;>
        simp [beginExploration, branch],
    by decide, by decide⟩⟩

private theorem first_element_verdict {config : Acorn.Config} {dimension : Dimension}
    (state : NumericState config dimension) (idx : FeatIdx dimension)
    (delta vDelta decay : Binary32) :
    (state.firstLoopElement idx delta vDelta decay).2 =
      ((state.transient.z.get idx).value.mul decay).lessOrEqual
        ((state.transient.lastAlpha.get idx).value.mul config.epsilon) := rfl

theorem first_loop_prune :
    Regula.ExecutableContract @NumericState.firstLoopElement (fun element =>
      (∀ {config dimension} (state : NumericState config dimension) (idx : FeatIdx dimension)
          (delta vDelta decay : Binary32),
        (element state idx delta vDelta decay).2 =
            ((element state idx delta vDelta decay).1.transient.z.get idx).value.lessOrEqual
              (((element state idx delta vDelta decay).1.transient.lastAlpha.get idx).value.mul
                config.epsilon) ∧
          ((element state idx delta vDelta decay).1.transient.z.get idx).value =
            (state.transient.z.get idx).value.mul decay ∧
          (element state idx delta vDelta decay).1.transient.lastAlpha =
            state.transient.lastAlpha ∧
          (element state idx delta vDelta decay).1.transient.eligible =
            state.transient.eligible ∧
          ∀ other, idx ≠ other →
            (element state idx delta vDelta decay).1.weights.get other =
                state.weights.get other ∧
              ((element state idx delta vDelta decay).1.beta.get other).value =
                (state.beta.get other).value ∧
              CurrentLearner.registers (element state idx delta vDelta decay).1 other =
                CurrentLearner.registers state other) ∧
        (∀ {config dimension} (learner : Managed config dimension) (idx : FeatIdx dimension)
            (delta vDelta : Binary32), (learner.state.transient.z.get idx).value.Finite →
          (element learner.state idx delta vDelta .zero).2 = true) ∧
        (element (NumericState.initial control narrow) first .zero .zero .zero).2 = true ∧
        (element traced first .zero .zero .one).2 = false) :=
  ⟨⟨fun state idx delta vDelta decay =>
      ⟨CurrentLearner.first_element_prune state idx delta vDelta decay,
        by simp only [NumericState.firstLoopElement, CurrentLearner.vector_get,
          Vector.getElem_set_self],
        CurrentLearner.first_element_reference state idx delta vDelta decay,
        CurrentLearner.first_element_eligible state idx delta vDelta decay,
        fun other distinct =>
          CurrentLearner.first_element_frame state idx other distinct delta vDelta decay⟩,
    fun learner idx delta vDelta finite =>
      CurrentControl.stop_prunes learner idx delta vDelta finite,
    by rw [first_element_verdict]
       simp only [NumericState.initial, TransientState.zero_def]
       decide,
    by rw [first_element_verdict]; simp only [traced, NumericState.initial,
      TransientState.zero_def]; decide⟩⟩

end AcornVerif.Decisions
