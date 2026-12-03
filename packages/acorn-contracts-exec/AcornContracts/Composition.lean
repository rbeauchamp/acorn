module

public import AcornContracts.Cost
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContracts.Provenance

@[expose] public section

namespace Acorn.Composition

structure CodecBudget where
  maxBytes : Nat
  encodeWorkBound : Nat
  decodeWorkBound : Nat
  memoryBoundBytes : Nat
  deriving DecidableEq

structure ExactCodec (α : Type) (σ : Type) where
  format : Checkpoint.Format α
  exact : format.Exact
  budget : CodecBudget
  encodedBounded : ∀ value, (format.encode value).length ≤ budget.maxBytes
  encodeCosted : α → CostedWith σ (List UInt8)
  decodeCosted : List UInt8 → CostedWith σ (Option (α × List UInt8))
  encodeMatches : ∀ value, (encodeCosted value).val = format.encode value
  decodeMatches : ∀ bytes, (decodeCosted bytes).val = format.decode bytes
  encodeWork : CostsOf σ → Nat
  decodeWork : CostsOf σ → Nat
  encodeWithin : ∀ κ value, (encodeCosted value).Within κ (encodeWork κ)
  decodeWithin : ∀ κ bytes, (decodeCosted bytes).Within κ (decodeWork κ)
  encodeUnitBound : encodeWork (fun _ => 1) ≤ budget.encodeWorkBound
  decodeUnitBound : decodeWork (fun _ => 1) ≤ budget.decodeWorkBound

structure DeclaredLearned (State : Type) where
  Carrier : Type
  project : State → Carrier

structure AuxiliaryState (State : Type) where
  Carrier : Type
  project : State → Carrier

structure StatePartition (State : Type) where
  learned : DeclaredLearned State
  auxiliary : AuxiliaryState State
  reconstruct : learned.Carrier → auxiliary.Carrier → State
  splitReconstruct : ∀ state, reconstruct (learned.project state) (auxiliary.project state) = state
  learnedReconstruct : ∀ l a, learned.project (reconstruct l a) = l
  auxiliaryReconstruct : ∀ l a, auxiliary.project (reconstruct l a) = a

structure StatefulContract (State Input Output σ : Type) where
  Invariant : State → Prop
  initial : State
  initialValid : Invariant initial
  step : State → Input → CostedWith σ (Output × State)
  stepPreserves : ∀ state input, Invariant state → Invariant (step state input).val.2
  maxBytes : Nat
  codec : ExactCodec State σ
  codecBytesFit : codec.budget.maxBytes ≤ maxBytes
  stepWork : CostsOf σ → Nat
  stepWithin : ∀ κ state input, Invariant state → (step state input).Within κ (stepWork κ)
  partition : StatePartition State
  departures : List Departure

structure PublishedScalarSeat (ProducerState Input ProducerOut ConsumerState ConsumerOut : Type) where
  producerStep : ProducerState → Input → ProducerOut × ProducerState
  publish : ProducerOut → Binary32
  consumerStep : ConsumerState → Input → Binary32 → ConsumerOut × ConsumerState

def PublishedScalarSeat.runStep
    {ProducerState Input ProducerOut ConsumerState ConsumerOut : Type}
    (seat : PublishedScalarSeat ProducerState Input ProducerOut ConsumerState ConsumerOut)
    (state : ProducerState × ConsumerState) (input : Input) :
    (ProducerOut × ConsumerOut) × (ProducerState × ConsumerState) :=
  let produced := seat.producerStep state.1 input
  let scalar := seat.publish produced.1
  let consumed := seat.consumerStep state.2 input scalar
  ((produced.1, consumed.1), (produced.2, consumed.2))

structure AGContract (State Input Output : Type) where
  Assume : State → Input → Prop
  Guarantee : State → Input → Output → State → Prop

def AGContract.Satisfied {State Input Output : Type}
    (contract : AGContract State Input Output)
    (step : State → Input → Output × State) : Prop :=
  ∀ state input, contract.Assume state input →
    contract.Guarantee state input (step state input).1 (step state input).2

def AGContract.seq {S₁ S₂ I M O : Type}
    (first : AGContract S₁ I M) (second : AGContract S₂ M O) :
    AGContract (S₁ × S₂) I O where
  Assume state input := first.Assume state.1 input ∧
    ∀ mid next₁, first.Guarantee state.1 input mid next₁ → second.Assume state.2 mid
  Guarantee state input out next :=
    ∃ mid, first.Guarantee state.1 input mid next.1 ∧ second.Guarantee state.2 mid out next.2

def AGContract.par {S₁ S₂ I₁ I₂ O₁ O₂ : Type}
    (left : AGContract S₁ I₁ O₁) (right : AGContract S₂ I₂ O₂) :
    AGContract (S₁ × S₂) (I₁ × I₂) (O₁ × O₂) where
  Assume state input := left.Assume state.1 input.1 ∧ right.Assume state.2 input.2
  Guarantee state input out next :=
    left.Guarantee state.1 input.1 out.1 next.1 ∧
      right.Guarantee state.2 input.2 out.2 next.2

structure RuscContext (State Context : Type) where
  Rel : State → Context → Prop
  Self : Context → Prop

def RuscContext.Preserved {State Context Input Output : Type}
    (ctx : RuscContext State Context)
    (step : State → Input → Output × State)
    (ctxStep : Context → Input → Output → Context) : Prop :=
  ∀ state context input, ctx.Self context → ctx.Rel state context →
    let stepped := step state input
    let nextContext := ctxStep context input stepped.1
    ctx.Self nextContext ∧ ctx.Rel stepped.2 nextContext

structure CoupledSeam (LeftState RightState Input Mid Output : Type) where
  leftStep : LeftState → Input → Mid × LeftState
  rightStep : RightState → Mid → Output × RightState
  jointSelf : LeftState → RightState → Prop

def CoupledSeam.step {LeftState RightState Input Mid Output : Type}
    (seam : CoupledSeam LeftState RightState Input Mid Output)
    (state : LeftState × RightState) (input : Input) :
    Output × (LeftState × RightState) :=
  let leftRes := seam.leftStep state.1 input
  let rightRes := seam.rightStep state.2 leftRes.1
  (rightRes.1, (leftRes.2, rightRes.2))

inductive UpgradeGrade where
  | grade1
  | grade2
  | grade3
  deriving DecidableEq

structure SymmetricUpgradeLens (OldState NewState Complement : Type) where
  migrate : OldState → NewState × Complement
  rollback : NewState → Complement → OldState
  putrl : ∀ old,
    let moved := migrate old
    rollback moved.1 moved.2 = old

def SymmetricUpgradeLens.comp {S₁ S₂ S₃ C₁ C₂ : Type}
    (first : SymmetricUpgradeLens S₁ S₂ C₁)
    (second : SymmetricUpgradeLens S₂ S₃ C₂) :
    SymmetricUpgradeLens S₁ S₃ (C₁ × C₂) where
  migrate s₁ :=
    let m₁ := first.migrate s₁
    let m₂ := second.migrate m₁.1
    (m₂.1, (m₁.2, m₂.2))
  rollback s₃ comp :=
    first.rollback (second.rollback s₃ comp.2) comp.1
  putrl s₁ := by
    have h₂ := second.putrl (first.migrate s₁).1
    have h₁ := first.putrl s₁
    dsimp only at h₂ h₁ ⊢
    rw [h₂, h₁]

structure VerifiedUpgrade (OldState NewState Complement OldLearned NewLearned : Type) where
  grade : UpgradeGrade
  oldInvariant : OldState → Prop
  newInvariant : NewState → Prop
  lens : SymmetricUpgradeLens OldState NewState Complement
  preservesInvariant : ∀ old, oldInvariant old → newInvariant (lens.migrate old).1
  oldLearned : OldState → OldLearned
  newLearned : NewState → NewLearned
  grade2Preserved : grade = .grade2 →
    ∃ embed : OldLearned → NewLearned, Function.Injective embed ∧
      ∀ old, oldInvariant old → newLearned (lens.migrate old).1 = embed (oldLearned old)
  ownerAuthorized : Prop
  grade3RequiresAuth : grade = .grade3 → ownerAuthorized
  migrationWorkBound : Nat
  rollbackWorkBound : Nat

end Acorn.Composition
