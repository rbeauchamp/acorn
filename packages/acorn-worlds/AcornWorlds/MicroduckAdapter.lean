module

public import AcornContracts.Arithmetic
public import AcornContracts.Poly
public import AcornContracts.Wire.Protocol
public import AcornWorlds.Microduck.Action
public import AcornWorlds.Microduck.Sensing

public section

namespace Acorn.Host

open Acorn.Host.Microduck

@[expose] def microduckStateTokenCount : Nat := 48

@[expose] def microduckMaxDepthTokens : Nat := 130

@[expose] def microduckMaxTokens : Nat := microduckStateTokenCount + microduckMaxDepthTokens

@[expose] def microduckMaxScalars : Nat := 108

@[expose] def microduckPolyInterface : Acorn.Poly.PolyInterface where
  maxActions := ⟨10, by decide⟩
  maxTokens := microduckMaxTokens
  maxScalars := microduckMaxScalars
  signalCount := 0

@[expose] def microduckWireInterface : Acorn.Wire.WireInterface where
  iface := microduckPolyInterface
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

@[expose] def microduckActionToPoly (action : Microduck.Action) :
    Acorn.Poly.PolyAction microduckPolyInterface :=
  action.index

@[expose] def microduckActionFromPoly (action : Acorn.Poly.PolyAction microduckPolyInterface) :
    Microduck.Action :=
  Microduck.Action.named action

theorem microduckAction_roundtrip (action : Microduck.Action) :
    microduckActionFromPoly (microduckActionToPoly action) = action :=
  Microduck.Action.named_index action

theorem microduckAction_poly_roundtrip (action : Acorn.Poly.PolyAction microduckPolyInterface) :
    microduckActionToPoly (microduckActionFromPoly action) = action :=
  Microduck.Action.index_named action

@[expose] def Microduck.Stamp.FitsU64 (stamp : Microduck.Stamp) : Prop :=
  stamp.nanoseconds < 2 ^ 64

@[expose] def Microduck.Reading.StampsFit (reading : Microduck.Reading) : Prop :=
  reading.state.taken.FitsU64 ∧
    match reading.depth with
    | none => True
    | some depth => depth.taken.FitsU64

structure BoundedMicroduckReading where
  reading : Microduck.Reading
  stampsFit : reading.StampsFit

def microduckChannelStateStamp : UInt64 := 0
def microduckChannelJointBase : UInt64 := 10
def microduckChannelSpeedsFlag : UInt64 := 30
def microduckChannelSpeedBase : UInt64 := 31
def microduckChannelGravityBase : UInt64 := 50
def microduckChannelGyroBase : UInt64 := 53
def microduckChannelHeight : UInt64 := 56
def microduckChannelPolicy : UInt64 := 57
def microduckChannelFallen : UInt64 := 58
def microduckChannelLimp : UInt64 := 59
def microduckChannelGainFlag : UInt64 := 60
def microduckChannelGainVal : UInt64 := 61
def microduckChannelLimitDeadman : UInt64 := 62
def microduckChannelLimitRange : UInt64 := 63
def microduckChannelLimitFinite : UInt64 := 64
def microduckChannelLimitOther : UInt64 := 65
def microduckChannelDepthFlag : UInt64 := 100
def microduckChannelDepthStamp : UInt64 := 101
def microduckChannelDepthCellBase : UInt64 := 200

def microduckBoolWord (flag : Bool) : UInt64 :=
  if flag then 1 else 0

def milliWordToU64 (word : Declared.milli.Word) : UInt64 :=
  (word.val + 32767).toNat.toUInt64

def rangeWordToU64 (word : Declared.range.Word) : UInt64 :=
  word.val.toNat.toUInt64

def microduckPolicyCode : Microduck.Policy → UInt64
  | .stand => 0
  | .walk => 1
  | .held => 2
  | .homing => 3
  | .sit => 4
  | .rise => 5
  | .kickLeft => 6
  | .kickRight => 7
  | .groundPick => 8
  | .roulade => 9
  | .other => 10

def milliVectorTokens (base : UInt64) {n : Nat} (values : Vector Declared.milli.Word n) :
    List Features.SensorWord :=
  (List.finRange n).map fun idx => ⟨base + idx.val.toUInt64, milliWordToU64 values[idx]⟩

def speedsTokens (speeds : Option (Vector Declared.milli.Word 15)) : List Features.SensorWord :=
  match speeds with
  | none =>
    ⟨microduckChannelSpeedsFlag, 0⟩ ::
      (List.finRange 15).map fun idx => ⟨microduckChannelSpeedBase + idx.val.toUInt64, 0⟩
  | some vs =>
    ⟨microduckChannelSpeedsFlag, 1⟩ :: milliVectorTokens microduckChannelSpeedBase vs

def microduckStateTokens (state : Microduck.State) : List Features.SensorWord :=
  [⟨microduckChannelStateStamp, state.taken.nanoseconds.toUInt64⟩] ++
    milliVectorTokens microduckChannelJointBase state.joints ++
    speedsTokens state.speeds ++
    milliVectorTokens microduckChannelGravityBase state.gravity ++
    milliVectorTokens microduckChannelGyroBase state.gyro ++
    [⟨microduckChannelHeight, milliWordToU64 state.height⟩,
     ⟨microduckChannelPolicy, microduckPolicyCode state.policy⟩,
     ⟨microduckChannelFallen, microduckBoolWord state.fallen⟩,
     ⟨microduckChannelLimp, microduckBoolWord state.limp⟩,
     ⟨microduckChannelGainFlag, microduckBoolWord state.gain.isSome⟩,
     ⟨microduckChannelGainVal, (state.gain.getD 0).toUInt64⟩,
     ⟨microduckChannelLimitDeadman, microduckBoolWord state.limits.deadman⟩,
     ⟨microduckChannelLimitRange, microduckBoolWord state.limits.range⟩,
     ⟨microduckChannelLimitFinite, microduckBoolWord state.limits.finite⟩,
     ⟨microduckChannelLimitOther, microduckBoolWord state.limits.other⟩]

def depthCellTokens (idx : Fin 64) (cell : Microduck.Cell) : List Features.SensorWord :=
  let base := microduckChannelDepthCellBase + (2 * idx.val).toUInt64
  [⟨base, rangeWordToU64 cell.distance⟩, ⟨base + 1, cell.status.toUInt64⟩]

def allDepthCellTokens (cells : Vector Microduck.Cell 64) : List Features.SensorWord :=
  (List.finRange 64).flatMap fun idx => depthCellTokens idx cells[idx]

def microduckDepthTokens : Option Microduck.Depth → List Features.SensorWord
  | none => [⟨microduckChannelDepthFlag, 0⟩]
  | some depth =>
    ⟨microduckChannelDepthFlag, 1⟩ ::
      ⟨microduckChannelDepthStamp, depth.taken.nanoseconds.toUInt64⟩ ::
      allDepthCellTokens depth.cells

def milliToUnitScalar (word : Declared.milli.Word) : Acorn.Poly.UnitScalar :=
  let ratio := (Binary32.ofUInt64 word.val.natAbs.toUInt64).div (Binary32.ofUInt64 32767)
  let signed := if word.val < 0 then ratio.negate else ratio
  Bounded32.project Acorn.Poly.unitSigned signed

def rangeToUnitScalar (word : Declared.range.Word) : Acorn.Poly.UnitScalar :=
  Bounded32.project Acorn.Poly.unitSigned
    ((Binary32.ofUInt64 word.val.toNat.toUInt64).div (Binary32.ofUInt64 32767))

def microduckBoolScalar (flag : Bool) : Acorn.Poly.UnitScalar :=
  Bounded32.project Acorn.Poly.unitSigned (if flag then .one else .zero)

def microduckScalarAt (reading : Microduck.Reading) (idx : Fin microduckMaxScalars) :
    Acorn.Poly.UnitScalar :=
  if h0 : idx.val < 15 then
    milliToUnitScalar reading.state.joints[idx.val]
  else if h1 : idx.val < 30 then
    match reading.state.speeds with
    | none => Bounded32.project Acorn.Poly.unitSigned .zero
    | some vs => milliToUnitScalar (vs[idx.val - 15]'(by omega))
  else if h2 : idx.val < 33 then
    milliToUnitScalar (reading.state.gravity[idx.val - 30]'(by omega))
  else if h3 : idx.val < 36 then
    milliToUnitScalar (reading.state.gyro[idx.val - 33]'(by omega))
  else if idx.val = 36 then
    milliToUnitScalar reading.state.height
  else if idx.val = 37 then
    microduckBoolScalar reading.state.fallen
  else if idx.val = 38 then
    microduckBoolScalar reading.state.limp
  else if idx.val = 39 then
    match reading.state.gain with
    | none => Bounded32.project Acorn.Poly.unitSigned .zero
    | some g => Bounded32.project Acorn.Poly.unitSigned
        ((Binary32.ofUInt64 g.toUInt64).div (Binary32.ofUInt64 65535))
  else if idx.val = 40 then
    microduckBoolScalar reading.state.limits.deadman
  else if idx.val = 41 then
    microduckBoolScalar reading.state.limits.range
  else if idx.val = 42 then
    microduckBoolScalar reading.state.limits.finite
  else if idx.val = 43 then
    microduckBoolScalar reading.state.limits.other
  else
    match reading.depth with
    | none => Bounded32.project Acorn.Poly.unitSigned .zero
    | some d =>
      let cell := d.cells[idx.val - 44]'(by have := idx.isLt; unfold microduckMaxScalars at this; omega)
      if cell.status == 5 then rangeToUnitScalar cell.distance
      else Bounded32.project Acorn.Poly.unitSigned .zero

def microduckScalarMaskAt (reading : Microduck.Reading) (idx : Fin microduckMaxScalars) : Bool :=
  if idx.val < 15 then true
  else if idx.val < 30 then reading.state.speeds.isSome
  else if idx.val < 39 then true
  else if idx.val = 39 then reading.state.gain.isSome
  else if idx.val < 44 then true
  else
    match reading.depth with
    | none => false
    | some d =>
      let cell := d.cells[idx.val - 44]'(by have := idx.isLt; unfold microduckMaxScalars at this; omega)
      cell.status == 5

private theorem flatMap_const_len {α β : Type} (f : α → List β) (k : Nat)
    (hLen : ∀ a, (f a).length = k) :
    ∀ xs : List α, (xs.flatMap f).length = xs.length * k
  | [] => by simp
  | head :: tail => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hLen head,
      flatMap_const_len f k hLen tail, Nat.succ_mul]
    omega

theorem milliVectorTokens_length (base : UInt64) {n : Nat}
    (values : Vector Declared.milli.Word n) :
    (milliVectorTokens base values).length = n := by
  simp [milliVectorTokens]

theorem speedsTokens_length (speeds : Option (Vector Declared.milli.Word 15)) :
    (speedsTokens speeds).length = 16 := by
  cases speeds <;> simp [speedsTokens, milliVectorTokens]

theorem microduckStateTokens_length (state : Microduck.State) :
    (microduckStateTokens state).length = microduckStateTokenCount := by
  simp only [microduckStateTokens, List.length_append, List.length_cons, List.length_nil,
    milliVectorTokens_length, speedsTokens_length, microduckStateTokenCount]

theorem allDepthCellTokens_length (cells : Vector Microduck.Cell 64) :
    (allDepthCellTokens cells).length = 128 := by
  unfold allDepthCellTokens
  rw [flatMap_const_len _ 2 (fun _ => rfl), List.length_finRange]

theorem microduckDepthTokens_length_le (depth : Option Microduck.Depth) :
    (microduckDepthTokens depth).length ≤ microduckMaxDepthTokens := by
  cases depth with
  | none => decide
  | some d =>
    simp only [microduckDepthTokens, List.length_cons, allDepthCellTokens_length,
      microduckMaxDepthTokens]
    decide

def microduckStructuredObs (reading : Microduck.Reading) :
    Acorn.Poly.StructuredObs microduckMaxTokens microduckMaxScalars where
  tokens := microduckStateTokens reading.state ++ microduckDepthTokens reading.depth
  tokensBounded := by
    simp only [List.length_append, microduckStateTokens_length, microduckMaxTokens]
    have hDepth := microduckDepthTokens_length_le reading.depth
    omega
  scalars := Vector.ofFn (microduckScalarAt reading)
  scalarMask := Vector.ofFn (microduckScalarMaskAt reading)

def microduckAdapterWithReward (reading : Microduck.Reading) (reward : Binary32) :
    Acorn.Poly.PolyPercept microduckPolyInterface where
  obs := microduckStructuredObs reading
  available := Acorn.Poly.ActionMask.all microduckPolyInterface.maxActions
  reward := reward
  signals := #v[]

def microduckAdapter (reading : Microduck.Reading) :
    Acorn.Poly.PolyPercept microduckPolyInterface :=
  microduckAdapterWithReward reading .zero

def microduckBoundedAdapter (bounded : BoundedMicroduckReading) :
    Acorn.Poly.PolyPercept microduckPolyInterface :=
  microduckAdapter bounded.reading

private theorem microduckBoolWord_injective {b1 b2 : Bool}
    (h : microduckBoolWord b1 = microduckBoolWord b2) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp [microduckBoolWord] at h ⊢

private theorem uint8_toUInt64_inj {a b : UInt8} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt8.toNat_inj.mp
  have hNat := congrArg UInt64.toNat h
  simpa [UInt8.toNat_toUInt64] using hNat

private theorem uint16_toUInt64_inj {a b : UInt16} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt16.toNat_inj.mp
  have hNat := congrArg UInt64.toNat h
  simpa [UInt16.toNat_toUInt64] using hNat

private theorem microduckPolicyCode_injective {p1 p2 : Microduck.Policy}
    (h : microduckPolicyCode p1 = microduckPolicyCode p2) : p1 = p2 := by
  cases p1 <;> cases p2 <;> simp [microduckPolicyCode] at h ⊢

theorem milliWordToU64_injective {w1 w2 : Declared.milli.Word}
    (h : milliWordToU64 w1 = milliWordToU64 w2) : w1 = w2 := by
  rcases w1 with ⟨v1, hLo1, hHi1⟩
  rcases w2 with ⟨v2, hLo2, hHi2⟩
  change -32767 ≤ v1 at hLo1
  change v1 ≤ 32767 at hHi1
  change -32767 ≤ v2 at hLo2
  change v2 ≤ 32767 at hHi2
  have hLt1 : (v1 + 32767).toNat < 2 ^ 64 := by omega
  have hLt2 : (v2 + 32767).toNat < 2 ^ 64 := by omega
  have hNat := congrArg UInt64.toNat h
  simp only [milliWordToU64, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt1,
    UInt64.toNat_ofNat_of_lt' hLt2] at hNat
  apply Subtype.ext
  dsimp only
  omega

theorem rangeWordToU64_injective {w1 w2 : Declared.range.Word}
    (h : rangeWordToU64 w1 = rangeWordToU64 w2) : w1 = w2 := by
  rcases w1 with ⟨v1, hLo1, hHi1⟩
  rcases w2 with ⟨v2, hLo2, hHi2⟩
  change (0 : Int) ≤ v1 at hLo1
  change v1 ≤ 32767 at hHi1
  change (0 : Int) ≤ v2 at hLo2
  change v2 ≤ 32767 at hHi2
  have hLt1 : v1.toNat < 2 ^ 64 := by omega
  have hLt2 : v2.toNat < 2 ^ 64 := by omega
  have hNat := congrArg UInt64.toNat h
  simp only [rangeWordToU64, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt1,
    UInt64.toNat_ofNat_of_lt' hLt2] at hNat
  apply Subtype.ext
  dsimp only
  omega

private theorem map_eq_forall {α β : Type} {f g : α → β} :
    ∀ xs : List α, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, hMem => nomatch hMem
  | head :: tail, hEq, x, hMem => by
    simp only [List.map_cons, List.cons.injEq] at hEq
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact hEq.1
    · exact map_eq_forall tail hEq.2 x hTail

theorem milliVectorTokens_injective (base : UInt64) {n : Nat}
    {v1 v2 : Vector Declared.milli.Word n}
    (h : milliVectorTokens base v1 = milliVectorTokens base v2) : v1 = v2 := by
  have hEach := map_eq_forall (List.finRange n) h
  apply Vector.ext
  intro idx hIdx
  have hWord := congrArg Features.SensorWord.value (hEach ⟨idx, hIdx⟩ (List.mem_finRange ⟨idx, hIdx⟩))
  exact milliWordToU64_injective hWord

theorem speedsTokens_injective {s1 s2 : Option (Vector Declared.milli.Word 15)}
    (h : speedsTokens s1 = speedsTokens s2) : s1 = s2 := by
  cases s1 with
  | none =>
    cases s2 with
    | none => rfl
    | some _ => simp [speedsTokens] at h
  | some v1 =>
    cases s2 with
    | none => simp [speedsTokens] at h
    | some v2 =>
      simp only [speedsTokens, List.cons.injEq, true_and] at h
      exact congrArg some (milliVectorTokens_injective microduckChannelSpeedBase h)

private theorem flatMap_fixed_len_eq {α β : Type} (f g : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) (hg : ∀ a, (g a).length = k) :
    ∀ xs : List α, xs.flatMap f = xs.flatMap g → ∀ x ∈ xs, f x = g x
  | [], _, _, hMem => nomatch hMem
  | head :: tail, hEq, x, hMem => by
    simp only [List.flatMap_cons] at hEq
    have hSplit := List.append_inj hEq ((hf head).trans (hg head).symm)
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact hSplit.1
    · exact flatMap_fixed_len_eq f g k hf hg tail hSplit.2 x hTail

theorem depthCellTokens_injective (idx : Fin 64) {c1 c2 : Microduck.Cell}
    (h : depthCellTokens idx c1 = depthCellTokens idx c2) : c1 = c2 := by
  cases c1 with
  | mk d1 s1 =>
    cases c2 with
    | mk d2 s2 =>
      simp only [depthCellTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hd := rangeWordToU64_injective h.1.2
      have hs := uint8_toUInt64_inj h.2.2
      subst hd hs
      rfl

theorem allDepthCellTokens_injective {c1 c2 : Vector Microduck.Cell 64}
    (h : allDepthCellTokens c1 = allDepthCellTokens c2) : c1 = c2 := by
  have hEach := flatMap_fixed_len_eq
    (fun idx : Fin 64 => depthCellTokens idx c1[idx])
    (fun idx : Fin 64 => depthCellTokens idx c2[idx])
    2 (fun _ => rfl) (fun _ => rfl) (List.finRange 64) h
  apply Vector.ext
  intro idx hIdx
  exact depthCellTokens_injective ⟨idx, hIdx⟩ (hEach ⟨idx, hIdx⟩ (List.mem_finRange ⟨idx, hIdx⟩))

private theorem stamp_toUInt64_injective {s1 s2 : Microduck.Stamp}
    (hFit1 : s1.FitsU64) (hFit2 : s2.FitsU64)
    (h : s1.nanoseconds.toUInt64 = s2.nanoseconds.toUInt64) : s1 = s2 := by
  cases s1 with
  | mk n1 =>
    cases s2 with
    | mk n2 =>
      have hNat := congrArg UInt64.toNat h
      simp only [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hFit1,
        UInt64.toNat_ofNat_of_lt' hFit2] at hNat
      subst hNat
      rfl

theorem microduckStateTokens_sensors_eq {s1 s2 : Microduck.State}
    (h : microduckStateTokens s1 = microduckStateTokens s2) :
    s1.taken.nanoseconds.toUInt64 = s2.taken.nanoseconds.toUInt64 ∧
      s1.joints = s2.joints ∧
      s1.speeds = s2.speeds ∧
      s1.gravity = s2.gravity ∧
      s1.gyro = s2.gyro ∧
      s1.height = s2.height ∧
      s1.policy = s2.policy ∧
      s1.fallen = s2.fallen ∧
      s1.limp = s2.limp ∧
      s1.gain = s2.gain ∧
      s1.limits = s2.limits := by
  unfold microduckStateTokens at h
  let stampTok (s : Microduck.State) : List Features.SensorWord :=
    [⟨microduckChannelStateStamp, s.taken.nanoseconds.toUInt64⟩]
  have hLenA : (stampTok s1 ++
      milliVectorTokens microduckChannelJointBase s1.joints ++
      speedsTokens s1.speeds ++
      milliVectorTokens microduckChannelGravityBase s1.gravity ++
      milliVectorTokens microduckChannelGyroBase s1.gyro).length =
      (stampTok s2 ++
      milliVectorTokens microduckChannelJointBase s2.joints ++
      speedsTokens s2.speeds ++
      milliVectorTokens microduckChannelGravityBase s2.gravity ++
      milliVectorTokens microduckChannelGyroBase s2.gyro).length := by
    simp only [stampTok, List.length_append, List.length_cons, List.length_nil,
      milliVectorTokens_length, speedsTokens_length]
  have hTail := List.append_inj h hLenA
  have hLenB : (stampTok s1 ++
      milliVectorTokens microduckChannelJointBase s1.joints ++
      speedsTokens s1.speeds ++
      milliVectorTokens microduckChannelGravityBase s1.gravity).length =
      (stampTok s2 ++
      milliVectorTokens microduckChannelJointBase s2.joints ++
      speedsTokens s2.speeds ++
      milliVectorTokens microduckChannelGravityBase s2.gravity).length := by
    simp only [stampTok, List.length_append, List.length_cons, List.length_nil,
      milliVectorTokens_length, speedsTokens_length]
  have hGyroSplit := List.append_inj hTail.1 hLenB
  have hLenC : (stampTok s1 ++
      milliVectorTokens microduckChannelJointBase s1.joints ++
      speedsTokens s1.speeds).length =
      (stampTok s2 ++
      milliVectorTokens microduckChannelJointBase s2.joints ++
      speedsTokens s2.speeds).length := by
    simp only [stampTok, List.length_append, List.length_cons, List.length_nil,
      milliVectorTokens_length, speedsTokens_length]
  have hGravSplit := List.append_inj hGyroSplit.1 hLenC
  have hLenD : (stampTok s1 ++
      milliVectorTokens microduckChannelJointBase s1.joints).length =
      (stampTok s2 ++
      milliVectorTokens microduckChannelJointBase s2.joints).length := by
    simp only [stampTok, List.length_append, List.length_cons, List.length_nil,
      milliVectorTokens_length]
  have hSpeedSplit := List.append_inj hGravSplit.1 hLenD
  have hJointSplit := List.append_inj hSpeedSplit.1 (by simp)
  have hStamp : s1.taken.nanoseconds.toUInt64 = s2.taken.nanoseconds.toUInt64 := by
    have h1 := hJointSplit.1
    simp only [List.cons.injEq, Features.SensorWord.mk.injEq, and_true, true_and] at h1
    exact h1
  have hJoints := milliVectorTokens_injective microduckChannelJointBase hJointSplit.2
  have hSpeeds := speedsTokens_injective hSpeedSplit.2
  have hGravity := milliVectorTokens_injective microduckChannelGravityBase hGravSplit.2
  have hGyro := milliVectorTokens_injective microduckChannelGyroBase hGyroSplit.2
  have hRest := hTail.2
  simp only [List.cons.injEq, Features.SensorWord.mk.injEq, and_true, true_and] at hRest
  have hHeight := milliWordToU64_injective hRest.1
  have hPolicy := microduckPolicyCode_injective hRest.2.1
  have hFallen := microduckBoolWord_injective hRest.2.2.1
  have hLimp := microduckBoolWord_injective hRest.2.2.2.1
  have hGainFlag := microduckBoolWord_injective hRest.2.2.2.2.1
  have hGainVal := uint16_toUInt64_inj hRest.2.2.2.2.2.1
  have hGain : s1.gain = s2.gain := by
    cases hg1 : s1.gain with
    | none =>
      cases hg2 : s2.gain with
      | none => rfl
      | some _ => simp [hg1, hg2] at hGainFlag
    | some g1 =>
      cases hg2 : s2.gain with
      | none => simp [hg1, hg2] at hGainFlag
      | some g2 =>
        simp only [hg1, hg2, Option.getD_some] at hGainVal
        subst hGainVal
        rfl
  have hDeadman := microduckBoolWord_injective hRest.2.2.2.2.2.2.1
  have hRange := microduckBoolWord_injective hRest.2.2.2.2.2.2.2.1
  have hFinite := microduckBoolWord_injective hRest.2.2.2.2.2.2.2.2.1
  have hOther := microduckBoolWord_injective hRest.2.2.2.2.2.2.2.2.2
  have hLimits : s1.limits = s2.limits := by
    cases hl1 : s1.limits
    cases hl2 : s2.limits
    simp only [hl1, hl2] at hDeadman hRange hFinite hOther
    subst hDeadman hRange hFinite hOther
    rfl
  exact ⟨hStamp, hJoints, hSpeeds, hGravity, hGyro, hHeight, hPolicy, hFallen, hLimp, hGain, hLimits⟩

theorem microduckDepthTokens_sensors_eq {d1 d2 : Option Microduck.Depth}
    (h : microduckDepthTokens d1 = microduckDepthTokens d2) :
    d1.isSome = d2.isSome ∧
      ∀ a b, d1 = some a → d2 = some b →
        a.taken.nanoseconds.toUInt64 = b.taken.nanoseconds.toUInt64 ∧ a.cells = b.cells := by
  cases d1 with
  | none =>
    cases d2 with
    | none => exact ⟨rfl, fun _ _ h1 => nomatch h1⟩
    | some _ => simp [microduckDepthTokens] at h
  | some a =>
    cases d2 with
    | none => simp [microduckDepthTokens] at h
    | some b =>
      simp only [microduckDepthTokens, List.cons.injEq, Features.SensorWord.mk.injEq,
        true_and] at h
      refine ⟨rfl, fun a' b' ha hb => ?_⟩
      cases ha
      cases hb
      exact ⟨h.1, allDepthCellTokens_injective h.2⟩

theorem microduckAdapter_preserves_all_sensors (r1 r2 : Microduck.Reading)
    (h : microduckAdapter r1 = microduckAdapter r2) :
    r1.state.taken.nanoseconds.toUInt64 = r2.state.taken.nanoseconds.toUInt64 ∧
      r1.state.joints = r2.state.joints ∧
      r1.state.speeds = r2.state.speeds ∧
      r1.state.gravity = r2.state.gravity ∧
      r1.state.gyro = r2.state.gyro ∧
      r1.state.height = r2.state.height ∧
      r1.state.policy = r2.state.policy ∧
      r1.state.fallen = r2.state.fallen ∧
      r1.state.limp = r2.state.limp ∧
      r1.state.gain = r2.state.gain ∧
      r1.state.limits = r2.state.limits ∧
      r1.depth.isSome = r2.depth.isSome ∧
      (∀ d1 d2, r1.depth = some d1 → r2.depth = some d2 →
        d1.taken.nanoseconds.toUInt64 = d2.taken.nanoseconds.toUInt64 ∧ d1.cells = d2.cells) := by
  have hTokens : (microduckStructuredObs r1).tokens = (microduckStructuredObs r2).tokens :=
    congrArg (fun p => p.obs.tokens) h
  unfold microduckStructuredObs at hTokens
  dsimp only at hTokens
  have hSplit := List.append_inj hTokens
    ((microduckStateTokens_length r1.state).trans (microduckStateTokens_length r2.state).symm)
  obtain ⟨hSt, hJ, hSp, hGr, hGy, hH, hP, hF, hL, hGa, hLim⟩ :=
    microduckStateTokens_sensors_eq hSplit.1
  obtain ⟨hDSome, hDFields⟩ := microduckDepthTokens_sensors_eq hSplit.2
  exact ⟨hSt, hJ, hSp, hGr, hGy, hH, hP, hF, hL, hGa, hLim, hDSome, hDFields⟩

theorem microduckStructuredObs_injective (r1 r2 : Microduck.Reading)
    (hFit1 : r1.StampsFit) (hFit2 : r2.StampsFit)
    (h : microduckStructuredObs r1 = microduckStructuredObs r2) : r1 = r2 := by
  have hTokens : (microduckStructuredObs r1).tokens = (microduckStructuredObs r2).tokens :=
    congrArg Acorn.Poly.StructuredObs.tokens h
  unfold microduckStructuredObs at hTokens
  dsimp only at hTokens
  have hSplit := List.append_inj hTokens
    ((microduckStateTokens_length r1.state).trans (microduckStateTokens_length r2.state).symm)
  obtain ⟨hSt, hJ, hSp, hGr, hGy, hH, hP, hF, hL, hGa, hLim⟩ :=
    microduckStateTokens_sensors_eq hSplit.1
  obtain ⟨hDSome, hDFields⟩ := microduckDepthTokens_sensors_eq hSplit.2
  have hTaken := stamp_toUInt64_injective hFit1.1 hFit2.1 hSt
  have hState : r1.state = r2.state := by
    cases hs1 : r1.state
    cases hs2 : r2.state
    simp only [hs1, hs2] at hTaken hJ hSp hGr hGy hH hP hF hL hGa hLim
    subst hTaken hJ hSp hGr hGy hH hP hF hL hGa hLim
    rfl
  have hDepth : r1.depth = r2.depth := by
    cases hd1 : r1.depth with
    | none =>
      cases hd2 : r2.depth with
      | none => rfl
      | some _ => simp [hd1, hd2] at hDSome
    | some d1 =>
      cases hd2 : r2.depth with
      | none => simp [hd1, hd2] at hDSome
      | some d2 =>
        obtain ⟨hDStamp, hDCells⟩ := hDFields d1 d2 hd1 hd2
        have hDFit1 : d1.taken.FitsU64 := by simpa [hd1] using hFit1.2
        have hDFit2 : d2.taken.FitsU64 := by simpa [hd2] using hFit2.2
        have hDTaken := stamp_toUInt64_injective hDFit1 hDFit2 hDStamp
        cases d1
        cases d2
        simp only at hDTaken hDCells
        subst hDTaken hDCells
        rfl
  cases r1
  cases r2
  simp only at hState hDepth
  subst hState hDepth
  rfl

theorem microduckAdapterWithReward_injective (r1 r2 : Microduck.Reading) (rew1 rew2 : Binary32)
    (hFit1 : r1.StampsFit) (hFit2 : r2.StampsFit)
    (h : microduckAdapterWithReward r1 rew1 = microduckAdapterWithReward r2 rew2) :
    r1 = r2 ∧ rew1 = rew2 := by
  have hObs := congrArg Acorn.Poly.PolyPercept.obs h
  have hRew := congrArg Acorn.Poly.PolyPercept.reward h
  exact ⟨microduckStructuredObs_injective r1 r2 hFit1 hFit2 hObs, hRew⟩

theorem microduckAdapter_injective (r1 r2 : Microduck.Reading)
    (hFit1 : r1.StampsFit) (hFit2 : r2.StampsFit)
    (h : microduckAdapter r1 = microduckAdapter r2) : r1 = r2 :=
  (microduckAdapterWithReward_injective r1 r2 .zero .zero hFit1 hFit2 h).1

theorem microduckBoundedAdapter_injective (r1 r2 : BoundedMicroduckReading)
    (h : microduckBoundedAdapter r1 = microduckBoundedAdapter r2) : r1 = r2 := by
  have hRead := microduckAdapter_injective r1.reading r2.reading r1.stampsFit r2.stampsFit h
  cases r1
  cases r2
  simp only at hRead
  subst hRead
  rfl

theorem microduckAdapter_distinguishes_joint (r1 r2 : Microduck.Reading) (idx : Fin 15)
    (hDiff : r1.state.joints[idx] ≠ r2.state.joints[idx]) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (by rw [(microduckAdapter_preserves_all_sensors r1 r2 hEq).2.1])

theorem microduckAdapter_distinguishes_speeds (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.speeds ≠ r2.state.speeds) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.1

theorem microduckAdapter_distinguishes_gravity (r1 r2 : Microduck.Reading) (idx : Fin 3)
    (hDiff : r1.state.gravity[idx] ≠ r2.state.gravity[idx]) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (by rw [(microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.1])

theorem microduckAdapter_distinguishes_gyro (r1 r2 : Microduck.Reading) (idx : Fin 3)
    (hDiff : r1.state.gyro[idx] ≠ r2.state.gyro[idx]) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (by rw [(microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.1])

theorem microduckAdapter_distinguishes_height (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.height ≠ r2.state.height) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.1

theorem microduckAdapter_distinguishes_policy (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.policy ≠ r2.state.policy) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.1

theorem microduckAdapter_distinguishes_fallen (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.fallen ≠ r2.state.fallen) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.1

theorem microduckAdapter_distinguishes_limp (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.limp ≠ r2.state.limp) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.1

theorem microduckAdapter_distinguishes_gain (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.gain ≠ r2.state.gain) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.2.1

theorem microduckAdapter_distinguishes_limits (r1 r2 : Microduck.Reading)
    (hDiff : r1.state.limits ≠ r2.state.limits) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.2.2.1

theorem microduckAdapter_distinguishes_depth_presence (r1 r2 : Microduck.Reading)
    (hDiff : r1.depth.isSome ≠ r2.depth.isSome) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.2.2.2.1

theorem microduckAdapter_distinguishes_depth_distance (r1 r2 : Microduck.Reading)
    (d1 d2 : Microduck.Depth) (hd1 : r1.depth = some d1) (hd2 : r2.depth = some d2)
    (idx : Fin 64) (hDiff : d1.cells[idx].distance ≠ d2.cells[idx].distance) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq => by
  have hCells := ((microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.2.2.2.2
    d1 d2 hd1 hd2).2
  exact hDiff (by rw [hCells])

theorem microduckAdapter_distinguishes_depth_status (r1 r2 : Microduck.Reading)
    (d1 d2 : Microduck.Depth) (hd1 : r1.depth = some d1) (hd2 : r2.depth = some d2)
    (idx : Fin 64) (hDiff : d1.cells[idx].status ≠ d2.cells[idx].status) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq => by
  have hCells := ((microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.2.2.2.2
    d1 d2 hd1 hd2).2
  exact hDiff (by rw [hCells])

theorem microduckAdapter_distinguishes_state_stamp (r1 r2 : Microduck.Reading)
    (hFit1 : r1.state.taken.FitsU64) (hFit2 : r2.state.taken.FitsU64)
    (hDiff : r1.state.taken ≠ r2.state.taken) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (stamp_toUInt64_injective hFit1 hFit2
    (microduckAdapter_preserves_all_sensors r1 r2 hEq).1)

theorem microduckAdapter_distinguishes_depth_stamp (r1 r2 : Microduck.Reading)
    (d1 d2 : Microduck.Depth) (hd1 : r1.depth = some d1) (hd2 : r2.depth = some d2)
    (hFit1 : d1.taken.FitsU64) (hFit2 : d2.taken.FitsU64)
    (hDiff : d1.taken ≠ d2.taken) :
    microduckAdapter r1 ≠ microduckAdapter r2 := fun hEq =>
  hDiff (stamp_toUInt64_injective hFit1 hFit2
    ((microduckAdapter_preserves_all_sensors r1 r2 hEq).2.2.2.2.2.2.2.2.2.2.2.2
      d1 d2 hd1 hd2).1)

end Acorn.Host
