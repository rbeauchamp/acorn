module

public import AcornContracts.Poly
public import AcornContracts.Wire.Protocol
public import AcornWorlds.Action
public import AcornWorlds.Observation
public import AcornWorlds.Task

@[expose] public section

namespace Acorn.Host

def gridTileTokenCount : Nat := 3 * (patchSide * patchSide)

def gridHeaderTokenCount : Nat := 8

def gridMaxTaskTokens : Nat := 6

def gridMaxTokens : Nat := gridTileTokenCount + gridHeaderTokenCount + gridMaxTaskTokens

def gridMaxScalars : Nat := 8

def gridPolyInterface : Acorn.Poly.PolyInterface where
  maxActions := ⟨9, by decide⟩
  maxTokens := gridMaxTokens
  maxScalars := gridMaxScalars
  signalCount := 0

def gridWireInterface : Acorn.Wire.WireInterface where
  iface := gridPolyInterface
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

def gridActionToPoly (action : Action) : Acorn.Poly.PolyAction gridPolyInterface :=
  action.index

def gridActionFromPoly (action : Acorn.Poly.PolyAction gridPolyInterface) : Action :=
  Action.fromIndex action.val

theorem gridAction_roundtrip (action : Action) :
    gridActionFromPoly (gridActionToPoly action) = action :=
  Action.index_roundtrip action

theorem gridAction_poly_roundtrip (action : Acorn.Poly.PolyAction gridPolyInterface) :
    gridActionToPoly (gridActionFromPoly action) = action := by
  rcases action with ⟨v, hv⟩
  change v < 9 at hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | n + 9 => omega

def gridChannelEnergy : UInt64 := 1000

def gridChannelDay : UInt64 := 1001

def gridChannelInvWood : UInt64 := 1002

def gridChannelInvStone : UInt64 := 1003

def gridChannelInvFood : UInt64 := 1004

def gridChannelInvGold : UInt64 := 1005

def gridChannelInvAxe : UInt64 := 1006

def gridChannelInvBoat : UInt64 := 1007

def gridChannelTaskTag : UInt64 := 2000

def gridChannelTaskCue : UInt64 := 2001

def gridChannelTaskArg0 : UInt64 := 2002

def gridChannelTaskArg1 : UInt64 := 2003

def gridChannelTaskArg2 : UInt64 := 2004

def gridChannelTaskArg3 : UInt64 := 2005

def boolWord (flag : Bool) : UInt64 :=
  if flag then 1 else 0

def dispSignWord (d : Displacement) : UInt64 :=
  if d.val < 0 then 1 else 0

def dispMagWord (d : Displacement) : UInt64 :=
  d.val.natAbs.toUInt64

def tileTokens (row col : Fin patchSide) (tile : TileObservation) :
    List Features.SensorWord :=
  let base : UInt64 := (3 * (row.val * patchSide + col.val)).toUInt64
  [⟨base, tile.kind.toUInt64⟩, ⟨base + 1, tile.food.toUInt64⟩, ⟨base + 2, tile.deer.toUInt64⟩]

def rowTokens (row : Fin patchSide) (tiles : Vector TileObservation patchSide) :
    List Features.SensorWord :=
  (List.finRange patchSide).flatMap fun col => tileTokens row col tiles[col]

def allTileTokens (tiles : Vector (Vector TileObservation patchSide) patchSide) :
    List Features.SensorWord :=
  (List.finRange patchSide).flatMap fun row => rowTokens row tiles[row]

def vitalTokens (energy day : UInt8) : List Features.SensorWord :=
  [⟨gridChannelEnergy, energy.toUInt64⟩, ⟨gridChannelDay, day.toUInt64⟩]

def inventoryTokens (inv : Inventory) : List Features.SensorWord :=
  [⟨gridChannelInvWood, inv.wood.toUInt64⟩,
   ⟨gridChannelInvStone, inv.stone.toUInt64⟩,
   ⟨gridChannelInvFood, inv.food.toUInt64⟩,
   ⟨gridChannelInvGold, inv.gold.toUInt64⟩,
   ⟨gridChannelInvAxe, boolWord inv.axe⟩,
   ⟨gridChannelInvBoat, boolWord inv.boat⟩]

def headerTokens (energy day : UInt8) (inv : Inventory) : List Features.SensorWord :=
  vitalTokens energy day ++ inventoryTokens inv

def taskTokens : TaskObservation → List Features.SensorWord
  | .none =>
    [⟨gridChannelTaskTag, 0⟩]
  | .reach cue rel =>
    [⟨gridChannelTaskTag, 1⟩, ⟨gridChannelTaskCue, cue⟩,
     ⟨gridChannelTaskArg0, dispSignWord rel.dx⟩, ⟨gridChannelTaskArg1, dispMagWord rel.dx⟩,
     ⟨gridChannelTaskArg2, dispSignWord rel.dy⟩, ⟨gridChannelTaskArg3, dispMagWord rel.dy⟩]
  | .collect cue item rem =>
    [⟨gridChannelTaskTag, 2⟩, ⟨gridChannelTaskCue, cue⟩,
     ⟨gridChannelTaskArg0, item.code⟩, ⟨gridChannelTaskArg1, rem.toUInt64⟩]
  | .craft cue item rem =>
    [⟨gridChannelTaskTag, 3⟩, ⟨gridChannelTaskCue, cue⟩,
     ⟨gridChannelTaskArg0, item.code⟩, ⟨gridChannelTaskArg1, boolWord rem⟩]
  | .survive cue rem =>
    [⟨gridChannelTaskTag, 4⟩, ⟨gridChannelTaskCue, cue⟩,
     ⟨gridChannelTaskArg0, rem⟩]
  | .find cue here =>
    [⟨gridChannelTaskTag, 5⟩, ⟨gridChannelTaskCue, cue⟩,
     ⟨gridChannelTaskArg0, boolWord here⟩]

def gridUnitRatio (word : UInt64) (denom : Binary32) : Acorn.Poly.UnitScalar :=
  Bounded32.project Acorn.Poly.unitSigned ((Binary32.ofUInt64 word).div denom)

def gridBoolScalar (flag : Bool) : Acorn.Poly.UnitScalar :=
  Bounded32.project Acorn.Poly.unitSigned (if flag then .one else .zero)

def gridScalarAt (obs : Observation) (idx : Fin gridMaxScalars) : Acorn.Poly.UnitScalar :=
  match idx.val with
  | 0 => gridUnitRatio obs.energy.toUInt64 ⟨0x41200000⟩
  | 1 => gridUnitRatio obs.day.toUInt64 ⟨0x437f0000⟩
  | 2 => gridUnitRatio obs.inventory.wood.toUInt64 ⟨0x42c80000⟩
  | 3 => gridUnitRatio obs.inventory.stone.toUInt64 ⟨0x42c80000⟩
  | 4 => gridUnitRatio obs.inventory.food.toUInt64 ⟨0x42c80000⟩
  | 5 => gridUnitRatio obs.inventory.gold.toUInt64 ⟨0x42c80000⟩
  | 6 => gridBoolScalar obs.inventory.axe
  | _ => gridBoolScalar obs.inventory.boat

def gridScalars (obs : Observation) : Vector Acorn.Poly.UnitScalar gridMaxScalars :=
  Vector.ofFn (gridScalarAt obs)

private theorem flatMap_const_length {α β : Type} (f : α → List β) (k : Nat)
    (hLen : ∀ a, (f a).length = k) :
    ∀ xs : List α, (xs.flatMap f).length = xs.length * k
  | [] => by simp
  | head :: tail => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hLen head,
      flatMap_const_length f k hLen tail, Nat.succ_mul]
    omega

theorem tileTokens_length (row col : Fin patchSide) (tile : TileObservation) :
    (tileTokens row col tile).length = 3 := rfl

theorem rowTokens_length (row : Fin patchSide) (tiles : Vector TileObservation patchSide) :
    (rowTokens row tiles).length = patchSide * 3 := by
  unfold rowTokens
  rw [flatMap_const_length _ 3 (fun col => tileTokens_length row col tiles[col]),
    List.length_finRange]

theorem allTileTokens_length (tiles : Vector (Vector TileObservation patchSide) patchSide) :
    (allTileTokens tiles).length = gridTileTokenCount := by
  unfold allTileTokens gridTileTokenCount
  rw [flatMap_const_length _ (patchSide * 3) (fun row => rowTokens_length row tiles[row]),
    List.length_finRange]
  decide

theorem headerTokens_length (energy day : UInt8) (inv : Inventory) :
    (headerTokens energy day inv).length = gridHeaderTokenCount := rfl

theorem taskTokens_length_le (task : TaskObservation) :
    (taskTokens task).length ≤ gridMaxTaskTokens := by
  cases task <;> simp [taskTokens, gridMaxTaskTokens]

def gridStructuredObs (obs : Observation) :
    Acorn.Poly.StructuredObs gridMaxTokens gridMaxScalars where
  tokens := allTileTokens obs.tiles ++ headerTokens obs.energy obs.day obs.inventory ++
    taskTokens obs.task
  tokensBounded := by
    simp only [List.length_append, allTileTokens_length, headerTokens_length, gridMaxTokens]
    have hTask := taskTokens_length_le obs.task
    omega
  scalars := gridScalars obs
  scalarMask := Vector.replicate gridMaxScalars true

def gridAdapterWithReward (obs : Observation) (reward : Binary32) :
    Acorn.Poly.PolyPercept gridPolyInterface where
  obs := gridStructuredObs obs
  available := Acorn.Poly.ActionMask.all gridPolyInterface.maxActions
  reward := reward
  signals := #v[]

def gridAdapter (obs : Observation) : Acorn.Poly.PolyPercept gridPolyInterface :=
  gridAdapterWithReward obs .zero

private theorem boolWord_injective {b1 b2 : Bool} (h : boolWord b1 = boolWord b2) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp [boolWord] at h ⊢

private theorem uint8_toUInt64_injective {a b : UInt8} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt8.toNat_inj.mp
  have hNat := congrArg UInt64.toNat h
  simpa [UInt8.toNat_toUInt64] using hNat

private theorem uint32_toUInt64_injective {a b : UInt32} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt32.toNat_inj.mp
  have hNat := congrArg UInt64.toNat h
  simpa [UInt32.toNat_toUInt64] using hNat

private theorem item_code_injective {i1 i2 : Item} (h : i1.code = i2.code) : i1 = i2 := by
  cases i1 <;> cases i2 <;> simp [Item.code] at h ⊢

private theorem craftable_code_injective {c1 c2 : Craftable} (h : c1.code = c2.code) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp [Craftable.code] at h ⊢

theorem dispWord_injective {d1 d2 : Displacement}
    (hSign : dispSignWord d1 = dispSignWord d2) (hMag : dispMagWord d1 = dispMagWord d2) :
    d1 = d2 := by
  rcases d1 with ⟨v1, hLo1, hHi1⟩
  rcases d2 with ⟨v2, hLo2, hHi2⟩
  have hLt1 : v1.natAbs < 2 ^ 64 := by omega
  have hLt2 : v2.natAbs < 2 ^ 64 := by omega
  have hMagNat : v1.natAbs = v2.natAbs := by
    have hNat := congrArg UInt64.toNat hMag
    simp only [dispMagWord, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt1,
      UInt64.toNat_ofNat_of_lt' hLt2] at hNat
    exact hNat
  have hNegIff : v1 < 0 ↔ v2 < 0 := by
    unfold dispSignWord at hSign
    by_cases h1 : v1 < 0 <;> by_cases h2 : v2 < 0 <;> simp [h1, h2] at hSign ⊢
  apply Subtype.ext
  dsimp only
  omega

private theorem flatMap_fixed_length_eq {α β : Type} (f g : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) (hg : ∀ a, (g a).length = k) :
    ∀ xs : List α, xs.flatMap f = xs.flatMap g → ∀ x ∈ xs, f x = g x
  | [], _, _, hMem => nomatch hMem
  | head :: tail, hEq, x, hMem => by
    simp only [List.flatMap_cons] at hEq
    have hSplit := List.append_inj hEq ((hf head).trans (hg head).symm)
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact hSplit.1
    · exact flatMap_fixed_length_eq f g k hf hg tail hSplit.2 x hTail

theorem tileTokens_injective (row col : Fin patchSide) {t1 t2 : TileObservation}
    (h : tileTokens row col t1 = tileTokens row col t2) : t1 = t2 := by
  cases t1 with
  | mk k1 f1 d1 =>
    cases t2 with
    | mk k2 f2 d2 =>
      simp only [tileTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hk := uint8_toUInt64_injective h.1.2
      have hf := uint8_toUInt64_injective h.2.1.2
      have hd := uint8_toUInt64_injective h.2.2.2
      subst hk hf hd
      rfl

theorem rowTokens_injective (row : Fin patchSide)
    {v1 v2 : Vector TileObservation patchSide}
    (h : rowTokens row v1 = rowTokens row v2) : v1 = v2 := by
  have hEach := flatMap_fixed_length_eq
    (fun col : Fin patchSide => tileTokens row col v1[col])
    (fun col : Fin patchSide => tileTokens row col v2[col])
    3 (fun col => tileTokens_length row col v1[col])
    (fun col => tileTokens_length row col v2[col])
    (List.finRange patchSide) h
  apply Vector.ext
  intro idx hIdx
  have hTile := hEach ⟨idx, hIdx⟩ (List.mem_finRange ⟨idx, hIdx⟩)
  exact tileTokens_injective row ⟨idx, hIdx⟩ hTile

theorem allTileTokens_injective
    {t1 t2 : Vector (Vector TileObservation patchSide) patchSide}
    (h : allTileTokens t1 = allTileTokens t2) : t1 = t2 := by
  have hEach := flatMap_fixed_length_eq
    (fun row : Fin patchSide => rowTokens row t1[row])
    (fun row : Fin patchSide => rowTokens row t2[row])
    (patchSide * 3) (fun row => rowTokens_length row t1[row])
    (fun row => rowTokens_length row t2[row])
    (List.finRange patchSide) h
  apply Vector.ext
  intro row hRow
  have hRowEq := hEach ⟨row, hRow⟩ (List.mem_finRange ⟨row, hRow⟩)
  exact rowTokens_injective ⟨row, hRow⟩ hRowEq

theorem headerTokens_injective {e1 e2 d1 d2 : UInt8} {inv1 inv2 : Inventory}
    (h : headerTokens e1 d1 inv1 = headerTokens e2 d2 inv2) :
    e1 = e2 ∧ d1 = d2 ∧ inv1 = inv2 := by
  cases inv1 with
  | mk w1 s1 f1 g1 a1 b1 =>
    cases inv2 with
    | mk w2 s2 f2 g2 a2 b2 =>
      simp only [headerTokens, vitalTokens, inventoryTokens, List.cons_append, List.nil_append,
        List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have he := uint8_toUInt64_injective h.1.2
      have hd := uint8_toUInt64_injective h.2.1.2
      have hw := uint32_toUInt64_injective h.2.2.1.2
      have hs := uint32_toUInt64_injective h.2.2.2.1.2
      have hf := uint32_toUInt64_injective h.2.2.2.2.1.2
      have hg := uint32_toUInt64_injective h.2.2.2.2.2.1.2
      have ha := boolWord_injective h.2.2.2.2.2.2.1.2
      have hb := boolWord_injective h.2.2.2.2.2.2.2.2
      subst he hd hw hs hf hg ha hb
      exact ⟨rfl, rfl, rfl⟩

theorem taskTokens_injective {t1 t2 : TaskObservation}
    (h : taskTokens t1 = taskTokens t2) : t1 = t2 := by
  cases t1 with
  | none =>
    cases t2 <;> simp [taskTokens] at h ⊢
  | reach cue1 rel1 =>
    cases t2 with
    | reach cue2 rel2 =>
      rcases rel1 with ⟨dx1, dy1⟩
      rcases rel2 with ⟨dx2, dy2⟩
      simp only [taskTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hCue := h.2.1.2
      have hDx := dispWord_injective h.2.2.1.2 h.2.2.2.1.2
      have hDy := dispWord_injective h.2.2.2.2.1.2 h.2.2.2.2.2.2
      subst hCue hDx hDy
      rfl
    | none | collect _ _ _ | craft _ _ _ | survive _ _ | find _ _ =>
      simp [taskTokens] at h
  | collect cue1 item1 rem1 =>
    cases t2 with
    | collect cue2 item2 rem2 =>
      simp only [taskTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hCue := h.2.1.2
      have hItem := item_code_injective h.2.2.1.2
      have hRem := uint32_toUInt64_injective h.2.2.2.2
      subst hCue hItem hRem
      rfl
    | none | reach _ _ | craft _ _ _ | survive _ _ | find _ _ =>
      simp [taskTokens] at h
  | craft cue1 item1 rem1 =>
    cases t2 with
    | craft cue2 item2 rem2 =>
      simp only [taskTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hCue := h.2.1.2
      have hItem := craftable_code_injective h.2.2.1.2
      have hRem := boolWord_injective h.2.2.2.2
      subst hCue hItem hRem
      rfl
    | none | reach _ _ | collect _ _ _ | survive _ _ | find _ _ =>
      simp [taskTokens] at h
  | survive cue1 rem1 =>
    cases t2 with
    | survive cue2 rem2 =>
      simp only [taskTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hCue := h.2.1.2
      have hRem := h.2.2.2
      subst hCue hRem
      rfl
    | none | reach _ _ | collect _ _ _ | craft _ _ _ | find _ _ =>
      simp [taskTokens] at h
  | find cue1 here1 =>
    cases t2 with
    | find cue2 here2 =>
      simp only [taskTokens, List.cons.injEq, Features.SensorWord.mk.injEq, and_true] at h
      have hCue := h.2.1.2
      have hHere := boolWord_injective h.2.2.2
      subst hCue hHere
      rfl
    | none | reach _ _ | collect _ _ _ | craft _ _ _ | survive _ _ =>
      simp [taskTokens] at h

theorem gridStructuredObs_injective (o1 o2 : Observation)
    (h : gridStructuredObs o1 = gridStructuredObs o2) : o1 = o2 := by
  have hTokens : (gridStructuredObs o1).tokens = (gridStructuredObs o2).tokens :=
    congrArg Acorn.Poly.StructuredObs.tokens h
  simp only [gridStructuredObs] at hTokens
  have hLen1 : (allTileTokens o1.tiles ++ headerTokens o1.energy o1.day o1.inventory).length =
      (allTileTokens o2.tiles ++ headerTokens o2.energy o2.day o2.inventory).length := by
    simp only [List.length_append, allTileTokens_length, headerTokens_length]
  have hSplit1 := List.append_inj hTokens hLen1
  have hLen2 : (allTileTokens o1.tiles).length = (allTileTokens o2.tiles).length := by
    simp only [allTileTokens_length]
  have hSplit2 := List.append_inj hSplit1.1 hLen2
  have hTiles := allTileTokens_injective hSplit2.1
  obtain ⟨hEnergy, hDay, hInv⟩ := headerTokens_injective hSplit2.2
  have hTask := taskTokens_injective hSplit1.2
  cases o1
  cases o2
  simp only at hTiles hEnergy hDay hInv hTask
  subst hTiles hEnergy hDay hInv hTask
  rfl

theorem gridAdapterWithReward_injective (o1 o2 : Observation) (r1 r2 : Binary32)
    (h : gridAdapterWithReward o1 r1 = gridAdapterWithReward o2 r2) :
    o1 = o2 ∧ r1 = r2 := by
  have hObs := congrArg Acorn.Poly.PolyPercept.obs h
  have hRew := congrArg Acorn.Poly.PolyPercept.reward h
  exact ⟨gridStructuredObs_injective o1 o2 hObs, hRew⟩

theorem gridAdapter_injective (o1 o2 : Observation)
    (h : gridAdapter o1 = gridAdapter o2) : o1 = o2 :=
  (gridAdapterWithReward_injective o1 o2 .zero .zero h).1

theorem gridAdapter_distinguishes_tile_food (o1 o2 : Observation) (row col : Fin patchSide)
    (hDiff : o1.tiles[row][col].food ≠ o2.tiles[row][col].food) :
    gridAdapter o1 ≠ gridAdapter o2 := fun hEq =>
  hDiff (by rw [gridAdapter_injective o1 o2 hEq])

theorem gridAdapter_distinguishes_tile_deer (o1 o2 : Observation) (row col : Fin patchSide)
    (hDiff : o1.tiles[row][col].deer ≠ o2.tiles[row][col].deer) :
    gridAdapter o1 ≠ gridAdapter o2 := fun hEq =>
  hDiff (by rw [gridAdapter_injective o1 o2 hEq])

theorem gridAdapter_distinguishes_energy (o1 o2 : Observation)
    (hDiff : o1.energy ≠ o2.energy) : gridAdapter o1 ≠ gridAdapter o2 := fun hEq =>
  hDiff (by rw [gridAdapter_injective o1 o2 hEq])

theorem gridAdapter_distinguishes_day (o1 o2 : Observation)
    (hDiff : o1.day ≠ o2.day) : gridAdapter o1 ≠ gridAdapter o2 := fun hEq =>
  hDiff (by rw [gridAdapter_injective o1 o2 hEq])

theorem gridAdapter_distinguishes_inventory (o1 o2 : Observation)
    (hDiff : o1.inventory ≠ o2.inventory) : gridAdapter o1 ≠ gridAdapter o2 := fun hEq =>
  hDiff (by rw [gridAdapter_injective o1 o2 hEq])

end Acorn.Host
