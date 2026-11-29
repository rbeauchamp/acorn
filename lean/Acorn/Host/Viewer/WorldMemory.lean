module

public import Acorn.Host.Viewer.Lifecycle

@[expose] public section

namespace Acorn.Host.Viewer

def mapSideCapacity : Nat := 4096

abbrev MapSide := {side : Nat // 0 < side ∧ side ≤ mapSideCapacity}

structure MapKey where
  run : UInt64
  seed : UInt64
  side : MapSide
  deriving DecidableEq

abbrev MapCell := Option (Fin 8)

def MapCell.byte : MapCell → UInt8
  | none => 255
  | some kind => kind.val.toUInt8

def MapCell.admit (byte : UInt8) : Option MapCell :=
  if byte == 255 then some none
  else if h : byte.toNat < 8 then some (some ⟨byte.toNat, h⟩) else none

structure MapBytes (key : MapKey) where
  bytes : ByteArray
  size : bytes.size = key.side.val * key.side.val
  legal : ∀ (index : Nat) (bound : index < bytes.size),
    bytes[index].toNat < 8 ∨ bytes[index] = 255

private def admitMapPrefix (bytes : ByteArray) (start : Nat)
    (admitted : ∀ (index : Nat), index < start → ∀ (bound : index < bytes.size),
      bytes[index].toNat < 8 ∨ bytes[index] = 255) :
    Except String {_value : Unit // ∀ (index : Nat) (bound : index < bytes.size),
      bytes[index].toNat < 8 ∨ bytes[index] = 255} :=
  if bound : start < bytes.size then
    if legal : bytes[start].toNat < 8 ∨ bytes[start] = 255 then
      admitMapPrefix bytes (start + 1) (by
        intro index upper inside
        by_cases same : index = start
        · subst index; exact legal
        · exact admitted index (by omega) inside)
    else .error "invalid retained terrain byte"
  else .ok ⟨(), by intro index inside; exact admitted index (by omega) inside⟩
termination_by bytes.size - start

@[no_expose] def MapBytes.admit (key : MapKey) (bytes : ByteArray) : Except String (MapBytes key) := do
  if shape : bytes.size = key.side.val * key.side.val then
    let legal ← admitMapPrefix bytes 0 (by intro index lower; omega)
    return ⟨bytes, shape, legal.property⟩
  else throw "retained map has the wrong cell count"

def mapIndex (side : MapSide) (x y : Int) : Option (Fin (side.val * side.val)) :=
  if bounds : 0 ≤ x ∧ x < side.val ∧ 0 ≤ y ∧ y < side.val then
    have hx : x.toNat < side.val := by omega
    have hy : y.toNat < side.val := by omega
    have indexBound : y.toNat * side.val + x.toNat < side.val * side.val := by
      calc
        y.toNat * side.val + x.toNat < y.toNat * side.val + side.val := Nat.add_lt_add_left hx _
        _ = (y.toNat + 1) * side.val := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ side.val * side.val := Nat.mul_le_mul_right side.val (by omega)
    some ⟨y.toNat * side.val + x.toNat, indexBound⟩
  else none

end Acorn.Host.Viewer

end

public section

namespace Acorn.Host.Viewer

structure WorldMemory (key : MapKey) where
  private mk ::
  private cells : MapBytes key
  private incomplete : Bool := false
  private changes : Nat := 0

def WorldMemory.empty (key : MapKey) : WorldMemory key :=
  ⟨⟨⟨Array.replicate (key.side.val * key.side.val) 255⟩,
    by change (Array.replicate _ (255 : UInt8)).size = _; simp,
    by
      intro index bound
      right
      change (Array.replicate (key.side.val * key.side.val) (255 : UInt8))[index] = 255
      simp⟩, false, 0⟩

def WorldMemory.observations {key : MapKey} (memory : WorldMemory key) : MapBytes key := memory.cells

def WorldMemory.isIncomplete {key : MapKey} (memory : WorldMemory key) : Bool := memory.incomplete

def WorldMemory.changeCount {key : MapKey} (memory : WorldMemory key) : Nat := memory.changes

def WorldMemory.restore (key : MapKey) (cells : MapBytes key) : WorldMemory key := ⟨cells, true, 0⟩

private theorem byteArray_size_set (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) :
    (a.set i v h).size = a.size := by
  cases a with | mk bs => exact Array.size_set h

private theorem byteArray_getElem_set (a : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < a.size) (hj : j < (a.set i v hi).size) :
    (a.set i v hi)[j]'hj = if i = j then v else a[j]'(byteArray_size_set a i v hi ▸ hj) := by
  cases a with | mk bs => exact Array.getElem_set ..

def WorldMemory.paint {key : MapKey} (memory : WorldMemory key)
    (index : Fin (key.side.val * key.side.val)) (kind : Fin 8) : WorldMemory key :=
  let byte := UInt8.ofNatLT kind.val (by have := kind.isLt; change kind.val < 256; omega)
  let bytes := memory.cells.bytes
  have indexBound : index.val < bytes.size := by rw [memory.cells.size]; exact index.isLt
  if bytes[index.val] = byte then memory else
  have hbytesSize : (bytes.set index.val byte indexBound).size = bytes.size :=
    byteArray_size_set bytes index.val byte indexBound
  let cells : MapBytes key :=
    ⟨bytes.set index.val byte indexBound,
      hbytesSize.trans memory.cells.size,
      by
        intro other bound
        rw [byteArray_getElem_set bytes index.val other byte indexBound bound]
        split
        · left; simp [byte]
        · exact memory.cells.legal other (hbytesSize ▸ bound)⟩
  { memory with cells, changes := memory.changes + 1 }

def WorldMemory.seen {key : MapKey} (memory : WorldMemory key) : Nat :=
  memory.cells.bytes.data.toList.countP (· != 255)

def WorldMemory.markPartial {key : MapKey} (memory : WorldMemory key) : WorldMemory key :=
  { memory with incomplete := true, changes := memory.changes + if memory.incomplete then 0 else 1 }

def WorldMemory.absorb {key : MapKey} (memory : WorldMemory key)
    (x y : Fin key.side.val) (tiles : Vector (Fin 8) 121) : WorldMemory key := Id.run do
  let mut memory := memory
  for index in [:121] do
    if h : index < 121 then
      let wx : Int := x.val + (index % 11 : Nat) - 5
      let wy : Int := y.val + (index / 11 : Nat) - 5
      if let some indexInMap := mapIndex key.side wx wy then
        memory := memory.paint indexInMap (tiles.get ⟨index, h⟩)
  return memory

theorem WorldMemory.seen_bound {key : MapKey} (memory : WorldMemory key) :
    memory.seen ≤ key.side.val * key.side.val := by
  have h := List.countP_le_length (p := (· != 255)) (l := memory.cells.bytes.data.toList)
  have size := memory.cells.size
  simpa [seen, ← size] using h

theorem WorldMemory.partial_preserves {key : MapKey} (memory : WorldMemory key) :
    memory.markPartial.observations = memory.observations := by rfl

theorem WorldMemory.paint_same_revision {key : MapKey} (memory : WorldMemory key)
    (index : Fin (key.side.val * key.side.val)) (kind : Fin 8)
    (unchanged : (memory.paint index kind).changeCount = memory.changeCount) :
    (memory.paint index kind).observations = memory.observations := by
  unfold paint at unchanged ⊢
  dsimp only at unchanged ⊢
  split at unchanged <;> simp_all [changeCount, observations]

theorem WorldMemory.partial_idempotent {key : MapKey} (memory : WorldMemory key) :
    memory.markPartial.markPartial = memory.markPartial := by
  simp [markPartial]

theorem MapKey.cell_bound (key : MapKey) :
    key.side.val * key.side.val ≤ mapSideCapacity * mapSideCapacity :=
  Nat.mul_le_mul key.side.property.2 key.side.property.2

end Acorn.Host.Viewer
