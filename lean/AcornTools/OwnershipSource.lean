module

import AcornTools.Artifacts
public import AcornTools.ModuleInventory
public import AcornTools.Ownership
import AcornTools.TrackedFiles

public section

namespace AcornOwnershipAudit
open Lean

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError s!"ownership: {message}")

@[expose] def umbrellaBarrels : List Name :=
  AcornModuleInventory.umbrellaBarrels

@[expose] def isUmbrellaBarrel (mod : Name) : Bool :=
  umbrellaBarrels.any (AcornModuleInventory.nameEq · mod)

@[expose] def isHotModule (mod : Name) : Bool :=
  !AcornModuleInventory.isArchiveModule mod &&
    !AcornModuleInventory.isDeferredHostAppModule mod

@[expose] def activeIntentRoots : List Name := [
  `AcornVerif.Intent.Executions,
  `AcornVerif.Intent.Required,
  `AcornVerif.Intent.HashImplementation,
  `AcornVerif.Intent.OneStreamBlindCompare,
  `AcornVerif.Intent.WorldInterfaceBlindCases
]

@[expose] def isActiveRoot (mod : Name) : Bool :=
  if !isHotModule mod || isUmbrellaBarrel mod then
    false
  else
    AcornModuleInventory.nameEq mod `Bootstrap ||
      AcornOwnership.executables.toList.any
        (fun entry => AcornModuleInventory.nameEq entry.2 mod) ||
      activeIntentRoots.any (AcornModuleInventory.nameEq · mod) ||
      AcornModuleInventory.isShardUnder `AcornVerif.Targets mod ||
      AcornModuleInventory.nameEq mod `AcornVerif.ChallengeBoard ||
      AcornModuleInventory.isDecisionRegistry mod ||
      AcornModuleInventory.isProofDecisionRegistry mod ||
      AcornModuleInventory.hotReflectionPinModules.any
        (AcornModuleInventory.nameEq · mod)

@[expose] def byteArrayCmpAux (a b : Array UInt8) : Nat → Nat → Ordering
  | 0, _ =>
    if a.size < b.size then .lt
    else if b.size < a.size then .gt
    else .eq
  | fuel + 1, i =>
    match a[i]?, b[i]? with
    | some x, some y =>
      let xn := x.toNat
      let yn := y.toNat
      if xn < yn then .lt
      else if yn < xn then .gt
      else byteArrayCmpAux a b fuel (i + 1)
    | some _, none => .gt
    | none, some _ => .lt
    | none, none => .eq

@[expose] def strCmp (a b : String) : Ordering :=
  let ba := a.toByteArray.data
  let bb := b.toByteArray.data
  byteArrayCmpAux ba bb (min ba.size bb.size) 0

@[expose] def nameCmp : Name → Name → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .str p1 s1, .str p2 s2 =>
    match strCmp s1 s2 with
    | .eq => nameCmp p1 p2
    | ord => ord
  | .str _ _, .num _ _ => .lt
  | .num _ _, .str _ _ => .gt
  | .num p1 n1, .num p2 n2 =>
    if n1 < n2 then .lt
    else if n2 < n1 then .gt
    else nameCmp p1 p2

@[expose] def mergeNamesAux : Nat → List Name → List Name → List Name
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    match nameCmp x y with
    | .lt => x :: mergeNamesAux fuel xs (y :: ys)
    | .gt => y :: mergeNamesAux fuel (x :: xs) ys
    | .eq => x :: mergeNamesAux fuel xs ys

@[expose] def mergeNames (xs ys : List Name) : List Name :=
  mergeNamesAux (xs.length + ys.length) xs ys

@[expose] def splitNames : List Name → List Name × List Name
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitNames rest
    (x :: l, y :: r)

@[expose] def sortDedupNamesAux : Nat → List Name → List Name
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let (l, r) := splitNames xs
    mergeNames (sortDedupNamesAux fuel l) (sortDedupNamesAux fuel r)

@[expose] def sortDedupNames (xs : List Name) : List Name :=
  sortDedupNamesAux (xs.length + 1) xs

private theorem byteArrayCmpAux_swap (a b : Array UInt8) :
    ∀ fuel i, byteArrayCmpAux a b fuel i = (byteArrayCmpAux b a fuel i).swap
  | 0, _ => by
    simp only [byteArrayCmpAux]
    split <;> split <;> first | rfl | omega
  | fuel + 1, i => by
    simp only [byteArrayCmpAux]
    cases ha : a[i]? <;> cases hb : b[i]?
    · rfl
    · rfl
    · rfl
    · simp only []
      split <;> split
      · omega
      · rfl
      · rfl
      · exact byteArrayCmpAux_swap a b fuel (i + 1)

theorem strCmp_swap (a b : String) : strCmp a b = (strCmp b a).swap := by
  simp only [strCmp]
  rw [Nat.min_comm a.toByteArray.data.size b.toByteArray.data.size]
  exact byteArrayCmpAux_swap a.toByteArray.data b.toByteArray.data _ 0

theorem nameCmp_swap : ∀ a b : Name, nameCmp a b = (nameCmp b a).swap
  | .anonymous, .anonymous => rfl
  | .anonymous, .str _ _ => rfl
  | .anonymous, .num _ _ => rfl
  | .str _ _, .anonymous => rfl
  | .num _ _, .anonymous => rfl
  | .str _ _, .num _ _ => rfl
  | .num _ _, .str _ _ => rfl
  | .str p1 s1, .str p2 s2 => by
    simp only [nameCmp]
    rw [strCmp_swap s1 s2]
    cases strCmp s2 s1 with
    | lt => rfl
    | gt => rfl
    | eq => exact nameCmp_swap p1 p2
  | .num p1 n1, .num p2 n2 => by
    simp only [nameCmp]
    split <;> split
    · omega
    · rfl
    · rfl
    · exact nameCmp_swap p1 p2

private theorem byteArrayCmpAux_eq_iff_aux (a b : Array UInt8) :
    ∀ fuel i, i + fuel = min a.size b.size →
      (byteArrayCmpAux a b fuel i = .eq ↔
        a.size = b.size ∧ ∀ k (ha : k < a.size) (hb : k < b.size), i ≤ k → a[k] = b[k])
  | 0, i, h => by
    simp only [byteArrayCmpAux]
    constructor
    · intro heq
      have hsz : a.size = b.size := by
        split at heq
        · cases heq
        · split at heq
          · cases heq
          · omega
      refine ⟨hsz, fun k ha _ hik => ?_⟩
      omega
    · rintro ⟨hsz, _⟩
      simp [hsz]
  | fuel + 1, i, h => by
    have hia : i < a.size := by omega
    have hib : i < b.size := by omega
    simp only [byteArrayCmpAux, getElem?_pos a i hia, getElem?_pos b i hib]
    have ih := byteArrayCmpAux_eq_iff_aux a b fuel (i + 1) (by omega)
    constructor
    · intro heq
      split at heq
      · cases heq
      · split at heq
        · cases heq
        · have hnat : a[i].toNat = b[i].toNat := by omega
          have hiEq : a[i] = b[i] := UInt8.toNat_inj.mp hnat
          have ⟨hsz, hrest⟩ := ih.mp heq
          refine ⟨hsz, fun k ha hb hik => ?_⟩
          by_cases hki : k = i
          · subst hki; exact hiEq
          · exact hrest k ha hb (by omega)
    · rintro ⟨hsz, hall⟩
      have hiEq : a[i] = b[i] := hall i hia hib (Nat.le_refl i)
      have hnat : a[i].toNat = b[i].toNat := congrArg UInt8.toNat hiEq
      simp only [hnat, Nat.lt_irrefl, ↓reduceIte]
      exact ih.mpr ⟨hsz, fun k ha hb hk => hall k ha hb (by omega)⟩

theorem strCmp_eq_iff (a b : String) : strCmp a b = .eq ↔ a = b := by
  unfold strCmp
  rw [byteArrayCmpAux_eq_iff_aux a.toByteArray.data b.toByteArray.data
    (min a.toByteArray.data.size b.toByteArray.data.size) 0 (by omega)]
  constructor
  · rintro ⟨hsz, hall⟩
    have hdata : a.toByteArray.data = b.toByteArray.data :=
      Array.ext hsz (fun k ha hb => hall k ha hb (Nat.zero_le k))
    have hba : a.toByteArray = b.toByteArray := by
      cases ha : a.toByteArray
      cases hb : b.toByteArray
      simp only [ha, hb] at hdata
      exact congrArg ByteArray.mk hdata
    exact String.toByteArray_inj.mp hba
  · intro hab
    subst hab
    exact ⟨rfl, fun _ _ _ _ => rfl⟩

theorem nameCmp_eq_iff : ∀ a b : Name, nameCmp a b = .eq ↔ a = b
  | .anonymous, .anonymous => by simp [nameCmp]
  | .anonymous, .str _ _ => by simp [nameCmp]
  | .anonymous, .num _ _ => by simp [nameCmp]
  | .str _ _, .anonymous => by simp [nameCmp]
  | .num _ _, .anonymous => by simp [nameCmp]
  | .str _ _, .num _ _ => by simp [nameCmp]
  | .num _ _, .str _ _ => by simp [nameCmp]
  | .str p1 s1, .str p2 s2 => by
    simp only [nameCmp, Name.str.injEq]
    cases hs : strCmp s1 s2 with
    | lt =>
      have hne : s1 ≠ s2 := fun h => by rw [← strCmp_eq_iff] at h; rw [hs] at h; cases h
      simp [hne]
    | gt =>
      have hne : s1 ≠ s2 := fun h => by rw [← strCmp_eq_iff] at h; rw [hs] at h; cases h
      simp [hne]
    | eq =>
      have heq : s1 = s2 := (strCmp_eq_iff s1 s2).mp hs
      rw [nameCmp_eq_iff p1 p2]
      simp [heq]
  | .num p1 n1, .num p2 n2 => by
    simp only [nameCmp, Name.num.injEq]
    split
    · constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; omega
    · split
      · constructor
        · intro h; cases h
        · rintro ⟨_, h⟩; omega
      · have hn : n1 = n2 := by omega
        rw [nameCmp_eq_iff p1 p2]
        simp [hn]

private theorem byteArrayCmpAux_lt_trans_aux (a b c : Array UInt8) :
    ∀ k i,
      k = min (min a.size b.size) c.size - i →
      i ≤ min a.size b.size →
      i ≤ min b.size c.size →
      i ≤ min a.size c.size →
      byteArrayCmpAux a b (min a.size b.size - i) i = .lt →
      byteArrayCmpAux b c (min b.size c.size - i) i = .lt →
      byteArrayCmpAux a c (min a.size c.size - i) i = .lt
  | 0, i, hk, hiab, hibc, hiac, hab, hbc => by
    have hmin : min (min a.size b.size) c.size ≤ i := by omega
    by_cases ha : a.size ≤ i
    · have hfab : min a.size b.size - i = 0 := by omega
      rw [hfab] at hab
      simp only [byteArrayCmpAux] at hab
      have hltab : a.size < b.size := by
        split at hab
        · assumption
        · split at hab <;> cases hab
      have hfac : min a.size c.size - i = 0 := by omega
      rw [hfac]
      simp only [byteArrayCmpAux]
      by_cases hc : c.size ≤ i
      · have hfbc : min b.size c.size - i = 0 := by omega
        rw [hfbc] at hbc
        simp only [byteArrayCmpAux] at hbc
        split at hbc
        · omega
        · split at hbc <;> cases hbc
      · have hltac : a.size < c.size := by omega
        simp [hltac]
    · by_cases hb : b.size ≤ i
      · have hfab : min a.size b.size - i = 0 := by omega
        rw [hfab] at hab
        simp only [byteArrayCmpAux] at hab
        split at hab
        · omega
        · split at hab <;> cases hab
      · have hc : c.size ≤ i := by omega
        have hfbc : min b.size c.size - i = 0 := by omega
        rw [hfbc] at hbc
        simp only [byteArrayCmpAux] at hbc
        split at hbc
        · omega
        · split at hbc <;> cases hbc
  | k + 1, i, hk, hiab, hibc, hiac, hab, hbc => by
    have hia : i < a.size := by omega
    have hib : i < b.size := by omega
    have hic : i < c.size := by omega
    have hfab : min a.size b.size - i = (min a.size b.size - (i + 1)) + 1 := by omega
    have hfbc : min b.size c.size - i = (min b.size c.size - (i + 1)) + 1 := by omega
    have hfac : min a.size c.size - i = (min a.size c.size - (i + 1)) + 1 := by omega
    rw [hfab] at hab
    rw [hfbc] at hbc
    rw [hfac]
    simp only [byteArrayCmpAux, getElem?_pos a i hia, getElem?_pos b i hib,
      getElem?_pos c i hic] at hab hbc ⊢
    by_cases h1 : a[i].toNat < b[i].toNat
    · by_cases h2 : b[i].toNat < c[i].toNat
      · have h3 : a[i].toNat < c[i].toNat := by omega
        simp [h3]
      · by_cases h2' : c[i].toNat < b[i].toNat
        · simp [h2, h2'] at hbc
        · have h3 : a[i].toNat < c[i].toNat := by omega
          simp [h3]
    · by_cases h1' : b[i].toNat < a[i].toNat
      · simp [h1, h1'] at hab
      · have heqab : a[i].toNat = b[i].toNat := by omega
        simp only [h1, h1', ↓reduceIte] at hab
        by_cases h2 : b[i].toNat < c[i].toNat
        · have h3 : a[i].toNat < c[i].toNat := by omega
          simp [h3]
        · by_cases h2' : c[i].toNat < b[i].toNat
          · simp [h2, h2'] at hbc
          · have heqbc : b[i].toNat = c[i].toNat := by omega
            simp only [h2, h2', ↓reduceIte] at hbc
            have h3 : ¬ a[i].toNat < c[i].toNat := by omega
            have h3' : ¬ c[i].toNat < a[i].toNat := by omega
            simp only [h3, h3', ↓reduceIte]
            exact byteArrayCmpAux_lt_trans_aux a b c k (i + 1)
              (by omega) (by omega) (by omega) (by omega) hab hbc

theorem strCmp_lt_trans {a b c : String} (hab : strCmp a b = .lt) (hbc : strCmp b c = .lt) :
    strCmp a c = .lt := by
  unfold strCmp at hab hbc ⊢
  have h := byteArrayCmpAux_lt_trans_aux a.toByteArray.data b.toByteArray.data c.toByteArray.data
    (min (min a.toByteArray.data.size b.toByteArray.data.size) c.toByteArray.data.size - 0) 0
    rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  simpa only [Nat.sub_zero] using h hab hbc

theorem nameCmp_lt_trans : ∀ {a b c : Name},
    nameCmp a b = .lt → nameCmp b c = .lt → nameCmp a c = .lt
  | .anonymous, .anonymous, _, hab, _ => by simp [nameCmp] at hab
  | .anonymous, .str _ _, .anonymous, _, hbc => by simp [nameCmp] at hbc
  | .anonymous, .str _ _, .str _ _, _, _ => rfl
  | .anonymous, .str _ _, .num _ _, _, _ => rfl
  | .anonymous, .num _ _, .anonymous, _, hbc => by simp [nameCmp] at hbc
  | .anonymous, .num _ _, .str _ _, _, hbc => by simp [nameCmp] at hbc
  | .anonymous, .num _ _, .num _ _, _, _ => rfl
  | .str _ _, .anonymous, _, hab, _ => by simp [nameCmp] at hab
  | .num _ _, .anonymous, _, hab, _ => by simp [nameCmp] at hab
  | .num _ _, .str _ _, _, hab, _ => by simp [nameCmp] at hab
  | .str _ _, .str _ _, .anonymous, _, hbc => by simp [nameCmp] at hbc
  | .str _ _, .str _ _, .num _ _, _, _ => rfl
  | .str _ _, .num _ _, .anonymous, _, hbc => by simp [nameCmp] at hbc
  | .str _ _, .num _ _, .str _ _, _, hbc => by simp [nameCmp] at hbc
  | .str _ _, .num _ _, .num _ _, _, _ => rfl
  | .num _ _, .num _ _, .anonymous, _, hbc => by simp [nameCmp] at hbc
  | .num _ _, .num _ _, .str _ _, _, hbc => by simp [nameCmp] at hbc
  | .str p1 s1, .str p2 s2, .str p3 s3, hab, hbc => by
    simp only [nameCmp] at hab hbc ⊢
    cases h12 : strCmp s1 s2 with
    | gt => rw [h12] at hab; cases hab
    | lt =>
      cases h23 : strCmp s2 s3 with
      | gt => rw [h23] at hbc; cases hbc
      | lt => rw [strCmp_lt_trans h12 h23]
      | eq =>
        have h := (strCmp_eq_iff s2 s3).mp h23
        subst h
        rw [h12]
    | eq =>
      have h := (strCmp_eq_iff s1 s2).mp h12
      subst h
      rw [h12] at hab
      cases h23 : strCmp s1 s3 with
      | gt => rw [h23] at hbc; cases hbc
      | lt => rfl
      | eq =>
        rw [h23] at hbc
        exact nameCmp_lt_trans hab hbc
  | .num p1 n1, .num p2 n2, .num p3 n3, hab, hbc => by
    simp only [nameCmp] at hab hbc ⊢
    by_cases h12 : n1 < n2
    · by_cases h23 : n2 < n3
      · have h13 : n1 < n3 := by omega
        simp [h13]
      · by_cases h32 : n3 < n2
        · simp [h23, h32] at hbc
        · have h13 : n1 < n3 := by omega
          simp [h13]
    · by_cases h21 : n2 < n1
      · simp [h12, h21] at hab
      · simp only [h12, h21, ↓reduceIte] at hab
        by_cases h23 : n2 < n3
        · have h13 : n1 < n3 := by omega
          simp [h13]
        · by_cases h32 : n3 < n2
          · simp [h23, h32] at hbc
          · simp only [h23, h32, ↓reduceIte] at hbc
            have h13 : ¬ n1 < n3 := by omega
            have h31 : ¬ n3 < n1 := by omega
            simp only [h13, h31, ↓reduceIte]
            exact nameCmp_lt_trans hab hbc

theorem nameCmp_ne_of_lt {a b : Name} (h : nameCmp a b = .lt) : a ≠ b := by
  intro hab
  subst hab
  have heq := (nameCmp_eq_iff a a).mpr rfl
  rw [h] at heq
  cases heq

private theorem mem_mergeNamesAux_iff :
    ∀ fuel (xs ys : List Name) (z : Name),
      z ∈ mergeNamesAux fuel xs ys ↔ z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, z => by simp [mergeNamesAux]
  | _ + 1, [], ys, z => by simp [mergeNamesAux]
  | _ + 1, x :: xs, [], z => by simp [mergeNamesAux]
  | fuel + 1, x :: xs, y :: ys, z => by
    simp only [mergeNamesAux]
    cases hcmp : nameCmp x y with
    | lt =>
      simp only [List.mem_cons, mem_mergeNamesAux_iff fuel xs (y :: ys) z]
      exact ⟨fun h => by rcases h with rfl | hxs | rfl | hys; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr hxs); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hys),
        fun h => by rcases h with (rfl | hxs) | (rfl | hys); exact Or.inl rfl; exact Or.inr (Or.inl hxs); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr hys))⟩
    | gt =>
      simp only [List.mem_cons, mem_mergeNamesAux_iff fuel (x :: xs) ys z]
      exact ⟨fun h => by rcases h with rfl | (rfl | hxs) | hys; exact Or.inr (Or.inl rfl); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr hxs); exact Or.inr (Or.inr hys),
        fun h => by rcases h with (rfl | hxs) | (rfl | hys); exact Or.inr (Or.inl (Or.inl rfl)); exact Or.inr (Or.inl (Or.inr hxs)); exact Or.inl rfl; exact Or.inr (Or.inr hys)⟩
    | eq =>
      have hxy : x = y := (nameCmp_eq_iff x y).mp hcmp
      subst hxy
      simp only [List.mem_cons, mem_mergeNamesAux_iff fuel xs ys z]
      exact ⟨fun h => by rcases h with rfl | hxs | hys; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr hxs); exact Or.inr (Or.inr hys),
        fun h => by rcases h with (rfl | hxs) | (rfl | hys); exact Or.inl rfl; exact Or.inr (Or.inl hxs); exact Or.inl rfl; exact Or.inr (Or.inr hys)⟩

private theorem mem_splitNames_iff :
    ∀ (xs : List Name) (z : Name),
      z ∈ (splitNames xs).1 ∨ z ∈ (splitNames xs).2 ↔ z ∈ xs
  | [], z => by simp [splitNames]
  | [x], z => by simp [splitNames]
  | x :: y :: rest, z => by
    simp only [splitNames, List.mem_cons]
    have ih := mem_splitNames_iff rest z
    exact ⟨fun h => by
        rcases h with (rfl | hl) | (rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (ih.mp (Or.inl hl)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mp (Or.inr hr))),
      fun h => by
        rcases h with rfl | rfl | hrest
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · rcases ih.mpr hrest with hl | hr
          · exact Or.inl (Or.inr hl)
          · exact Or.inr (Or.inr hr)⟩

private theorem splitNames_length_lt :
    ∀ (xs : List Name), 2 ≤ xs.length →
      (splitNames xs).1.length < xs.length ∧ (splitNames xs).2.length < xs.length
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], _ => by simp [splitNames]
  | [_, _, _], _ => by simp [splitNames]
  | _ :: _ :: a :: b :: rest, _ => by
    have ih := splitNames_length_lt (a :: b :: rest) (by simp)
    simp only [splitNames, List.length_cons] at ih ⊢
    omega

private theorem mem_sortDedupNamesAux_iff :
    ∀ fuel (xs : List Name) (z : Name),
      z ∈ sortDedupNamesAux fuel xs ↔ z ∈ xs
  | 0, xs, z => by simp [sortDedupNamesAux]
  | _ + 1, [], z => by simp [sortDedupNamesAux]
  | _ + 1, [x], z => by simp [sortDedupNamesAux]
  | fuel + 1, a :: b :: rest, z => by
    simp only [sortDedupNamesAux, mergeNames]
    rw [mem_mergeNamesAux_iff, mem_sortDedupNamesAux_iff fuel, mem_sortDedupNamesAux_iff fuel]
    exact mem_splitNames_iff (a :: b :: rest) z

theorem mem_sortDedupNames_iff (xs : List Name) (z : Name) :
    z ∈ sortDedupNames xs ↔ z ∈ xs :=
  mem_sortDedupNamesAux_iff (xs.length + 1) xs z

private theorem mergeNamesAux_pairwise_lt :
    ∀ fuel (xs ys : List Name),
      xs.length + ys.length ≤ fuel →
      xs.Pairwise (fun a b => nameCmp a b = .lt) →
      ys.Pairwise (fun a b => nameCmp a b = .lt) →
      (mergeNamesAux fuel xs ys).Pairwise (fun a b => nameCmp a b = .lt)
  | _, [], ys, _, _, hys => by
    cases ‹Nat› <;> simpa [mergeNamesAux] using hys
  | _, x :: xs, [], _, hxs, _ => by
    cases ‹Nat› <;> simpa [mergeNamesAux] using hxs
  | 0, _ :: _, _ :: _, hfuel, _, _ => by simp at hfuel
  | fuel + 1, x :: xs, y :: ys, hfuel, hxs, hys => by
    rw [List.pairwise_cons] at hxs hys
    rcases hxs with ⟨hx_lt, hxs_pw⟩
    rcases hys with ⟨hy_lt, hys_pw⟩
    simp only [mergeNamesAux]
    cases hcmp : nameCmp x y with
    | lt =>
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, mergeNamesAux_pairwise_lt fuel xs (y :: ys) (by simp only [List.length_cons] at hfuel ⊢; omega) hxs_pw (List.pairwise_cons.mpr ⟨hy_lt, hys_pw⟩)⟩
      rw [mem_mergeNamesAux_iff] at hz
      rcases hz with hzx | hzy
      · exact hx_lt z hzx
      · rw [List.mem_cons] at hzy
        rcases hzy with rfl | hzy'
        · exact hcmp
        · exact nameCmp_lt_trans hcmp (hy_lt z hzy')
    | gt =>
      have hyx : nameCmp y x = .lt := by
        have hsw := nameCmp_swap x y
        rw [hcmp] at hsw
        cases hyx' : nameCmp y x <;> simp [hyx'] at hsw
        rfl
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, mergeNamesAux_pairwise_lt fuel (x :: xs) ys (by simp only [List.length_cons] at hfuel ⊢; omega) (List.pairwise_cons.mpr ⟨hx_lt, hxs_pw⟩) hys_pw⟩
      rw [mem_mergeNamesAux_iff] at hz
      rcases hz with hzx | hzy
      · rw [List.mem_cons] at hzx
        rcases hzx with rfl | hzx'
        · exact hyx
        · exact nameCmp_lt_trans hyx (hx_lt z hzx')
      · exact hy_lt z hzy
    | eq =>
      have hxy : x = y := (nameCmp_eq_iff x y).mp hcmp
      subst hxy
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, mergeNamesAux_pairwise_lt fuel xs ys (by simp at hfuel; omega) hxs_pw hys_pw⟩
      rw [mem_mergeNamesAux_iff] at hz
      rcases hz with hzx | hzy
      · exact hx_lt z hzx
      · exact hy_lt z hzy

private theorem sortDedupNamesAux_pairwise_lt :
    ∀ fuel (xs : List Name),
      xs.length ≤ fuel →
      (sortDedupNamesAux fuel xs).Pairwise (fun a b => nameCmp a b = .lt)
  | 0, [], _ => by simp [sortDedupNamesAux]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [sortDedupNamesAux]
  | _ + 1, [x], _ => by simp [sortDedupNamesAux]
  | fuel + 1, a :: b :: rest, hlen => by
    simp only [sortDedupNamesAux, mergeNames]
    have ⟨hl, hr⟩ := splitNames_length_lt (a :: b :: rest) (by simp)
    exact mergeNamesAux_pairwise_lt _ _ _ (Nat.le_refl _)
      (sortDedupNamesAux_pairwise_lt fuel _ (by omega))
      (sortDedupNamesAux_pairwise_lt fuel _ (by omega))

theorem sortDedupNames_pairwise_lt (xs : List Name) :
    (sortDedupNames xs).Pairwise (fun a b => nameCmp a b = .lt) :=
  sortDedupNamesAux_pairwise_lt (xs.length + 1) xs (Nat.le_succ _)

theorem sortDedupNames_nodup (xs : List Name) : (sortDedupNames xs).Nodup :=
  (sortDedupNames_pairwise_lt xs).imp fun h => nameCmp_ne_of_lt h

@[expose] def indexOfSortedAux (nodes : Array Name) (target : Name) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      match nodes[mid]? with
      | none => none
      | some cur =>
        match nameCmp target cur with
        | .eq => some mid
        | .lt => indexOfSortedAux nodes target fuel lo mid
        | .gt => indexOfSortedAux nodes target fuel (mid + 1) hi

@[expose] def indexOfSorted (nodes : Array Name) (target : Name) : Option Nat :=
  indexOfSortedAux nodes target (nodes.size + 1) 0 nodes.size

@[expose] def buildAdj (nodes : Array Name) (edges : List (Name × List Name)) :
    Array (List Nat) :=
  edges.foldl (init := (List.replicate nodes.size []).toArray) fun adj (src, dsts) =>
    match indexOfSorted nodes src with
    | none => adj
    | some i =>
      let prev := match adj[i]? with | some xs => xs | none => []
      let next := dsts.foldl (init := prev) fun acc dst =>
        match indexOfSorted nodes dst with
        | some j => j :: acc
        | none => acc
      adj.setIfInBounds i next

@[expose] def seedRootsAux (nodes : Array Name) :
    Nat → List Nat → Array Bool → List Nat × Array Bool
  | 0, work, vis => (work, vis)
  | i + 1, work, vis =>
    match nodes[i]? with
    | some mod =>
      if isActiveRoot mod then
        seedRootsAux nodes i (i :: work) (vis.setIfInBounds i true)
      else
        seedRootsAux nodes i work vis
    | none => seedRootsAux nodes i work vis

@[expose] def visitReachableAux (adj : Array (List Nat)) :
    Nat → List Nat → Array Bool → Array Bool
  | 0, _, visited => visited
  | _, [], visited => visited
  | fuel + 1, u :: rest, visited =>
    let neighbors := match adj[u]? with | some xs => xs | none => []
    let (nextWork, nextVisited) :=
      neighbors.foldl (init := (rest, visited)) fun (work, vis) v =>
        let seen := match vis[v]? with | some b => b | none => true
        if seen then (work, vis)
        else (v :: work, vis.setIfInBounds v true)
    visitReachableAux adj fuel nextWork nextVisited

@[expose] def collectUnvisitedAux (nodes : Array Name) (visited : Array Bool) :
    Nat → List Name → List Name
  | 0, acc => acc
  | i + 1, acc =>
    let seen := match visited[i]? with | some b => b | none => true
    let acc' :=
      if seen then acc
      else match nodes[i]? with
        | some mod => mod :: acc
        | none => acc
    collectUnvisitedAux nodes visited i acc'

@[expose] def hotNonBarrelNodes (modules : List Name) : Array Name :=
  let hotNonBarrels := modules.filter fun mod => isHotModule mod && !isUmbrellaBarrel mod
  (sortDedupNames hotNonBarrels).toArray

@[expose] def unreachableHotModulesPure (modules : List Name)
    (edges : List (Name × List Name)) : List Name :=
  let nodes := hotNonBarrelNodes modules
  let adj := buildAdj nodes edges
  let (initWork, initVisited) :=
    seedRootsAux nodes nodes.size [] (List.replicate nodes.size false).toArray
  let finalVisited := visitReachableAux adj nodes.size initWork initVisited
  collectUnvisitedAux nodes finalVisited nodes.size []

@[expose] def checkActiveRootReachabilityPure (modules : List Name)
    (edges : List (Name × List Name)) : Except String Unit := do
  let nodes := hotNonBarrelNodes modules
  if nodes.isEmpty then
    throw "orphan-module audit: no hot non-barrel modules discovered"
  let orphans := unreachableHotModulesPure modules edges
  unless orphans.isEmpty do
    let names := String.intercalate ", " (orphans.map toString)
    throw s!"orphan modules unreachable from active roots ({orphans.length}): {names}"

private def parseSourceDirectImports (pkgDir : System.FilePath) (mod : Name) :
    IO (List Name) := do
  let some parts := AcornArtifacts.moduleComponents? mod
    | throw (IO.userError s!"ownership: invalid module path components for {mod}")
  let srcPath := AcornArtifacts.moduleRelPath pkgDir parts "lean"
  let text ← IO.FS.readFile srcPath
  let inputCtx := Parser.mkInputContext text srcPath.toString
  let (header, _, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    throw (IO.userError s!"ownership: header parse error in {srcPath}")
  let imps := Elab.headerToImports header (includeInit := false)
  return (imps.map (·.module)).toList

private def discoverLocalWorkspaceSourceTargets (rootModules : Array Name)
    (requireClean : Bool := true) : IO (Array (Name × System.FilePath)) := do
  if requireClean then
    AcornTrackedFiles.verifyGitRoot ".." "" true
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lake-manifest.json" false
  let lock ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let rawPkgName ← IO.ofExcept (lock.getObjValAs? String "name")
  require (rawPkgName == "acorn")
    s!"lake-manifest.json package {rawPkgName} differs from expected acorn"
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  let packages ← IO.ofExcept (lock.getObjValAs? (Array Json) "packages")
  let mut rawEntries : List AcornArtifacts.RawManifestEntry := []
  for entry in packages do
    let parsed ← IO.ofExcept (AcornArtifacts.parseRawManifestEntry entry)
    rawEntries := parsed :: rawEntries
  let specs ← IO.ofExcept (AcornArtifacts.validateManifestLayout version rawPkgName packagesDir
    lakeDir rawEntries.reverse)
  let declaredLocalDirs : List String := specs.filterMap fun spec =>
    match spec.source with
    | .localPath _ => some spec.dirName
    | .git _ => none
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    require (pkgsMeta.type == .dir) "non-directory local workspace root ../packages"
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    require (realPackages == realRoot / "packages") "../packages resolves outside repository"
    for entry in ← (System.FilePath.mk "../packages").readDir do
      let name := entry.fileName
      let some _ := AcornModuleInventory.localWorkspacePackageByDir? name
        | throw (IO.userError s!"ownership: unadmitted entry in ../packages: {name}")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        require (wpMeta.type == .dir) s!"non-directory local package {wpDir}"
        let realWp ← IO.FS.realPath wpDir
        require (realWp == realPackages / wp.dirName)
          s!"local package {wpDir} resolves outside {realPackages}"
        require (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isNone
          s!"local package {wpDir} must not contain nested .git"
        require (declaredLocalDirs.contains wp.dirName)
          s!"local package packages/{wp.dirName} is absent from lake-manifest.json"
  let mut localPkgs : Array AcornModuleInventory.WorkspacePackage := #[]
  for dirName in declaredLocalDirs do
    let some wp := AcornModuleInventory.localWorkspacePackageByDir? dirName
      | throw (IO.userError s!"ownership: unlisted local workspace package {dirName}")
    localPkgs := localPkgs.push wp
  let pkgTasks ← localPkgs.mapM fun wp =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp false
      return (wp, pkgMods)
  let pkgResults := pkgTasks.map Task.get
  let rootSet : NameSet := rootModules.foldl (fun s m => s.insert m) {}
  let mut seen : NameSet := {}
  let mut out : Array (Name × System.FilePath) := #[]
  for r in pkgResults do
    let (wp, pkgMods) ← match r with
      | .ok v => pure v
      | .error e => throw e
    let pkgDir : System.FilePath := wp.relFromLean
    for mod in pkgMods do
      require (!rootSet.contains mod && !seen.contains mod)
        s!"local workspace module {mod} collides across packages ({wp.dirName})"
      let badClass := AcornModuleInventory.isToolingModule mod ||
        AcornModuleInventory.isArchiveModule mod
      require (!badClass)
        s!"unsupported tooling or archive module {mod} in {wp.dirName}"
      seen := seen.insert mod
      out := out.push (mod, pkgDir)
  return out

structure SourceReachabilityGraph where
  hotModules : Array Name
  sortedEdges : Array (Name × List Name)

def checkSourceReachabilityGraph (rootModules : Array Name)
    (requireClean : Bool := true) : IO SourceReachabilityGraph := do
  let started ← IO.monoMsNow
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
    rootModules.toList AcornModuleInventory.registeredAxiomPinShards)
  let localTargets ← discoverLocalWorkspaceSourceTargets rootModules requireClean
  let mut hotTargets : Array (Name × System.FilePath) := #[]
  for mod in rootModules do
    if isHotModule mod then
      hotTargets := hotTargets.push (mod, ".")
  for (mod, pkgDir) in localTargets do
    if isHotModule mod then
      hotTargets := hotTargets.push (mod, pkgDir)
  let workers := min 8 (max 1 hotTargets.size)
  let mut tasks : Array (Task (Except IO.Error (Array (Nat × Name × List Name)))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask (prio := .dedicated) do
      let mut loc : Array (Nat × Name × List Name) := #[]
      let mut idx := w
      while idx < hotTargets.size do
        let (mod, pkgDir) := hotTargets[idx]!
        let imps ← parseSourceDirectImports pkgDir mod
        loc := loc.push (idx, mod, imps)
        idx := idx + workers
      return loc
  let results := tasks.map Task.get
  let mut allEdges : Array (Nat × Name × List Name) := Array.mkEmpty hotTargets.size
  for r in results do
    let loc ← match r with
      | .ok v => pure v
      | .error e => throw e
    allEdges := allEdges ++ loc
  let sortedEdges := (allEdges.qsort fun a b => a.1 < b.1).map fun (_, mod, imps) => (mod, imps)
  let hotModules := hotTargets.map Prod.fst
  let hotNames := hotModules.toList
  IO.ofExcept ((checkActiveRootReachabilityPure hotNames sortedEdges.toList).mapError
    fun msg => s!"ownership: {msg}")
  let checkedCount := (hotNonBarrelNodes hotNames).size
  let elapsed := (← IO.monoMsNow) - started
  IO.println (s!"ownership: active-root source reachability admitted " ++
    s!"({checkedCount} hot non-barrel modules, 0 orphans, {elapsed} ms)")
  return { hotModules, sortedEdges }

def checkSourceReachability (rootModules : Array Name) (requireClean : Bool := true) : IO Unit := do
  discard (checkSourceReachabilityGraph rootModules requireClean)

inductive TrackedSourceClass where
  | library
  | tooling
  | retiredArchive
  | unowned
  | ambiguous
  deriving BEq, DecidableEq

@[expose] def classifyTrackedSourceModule (name : Name) : TrackedSourceClass :=
  let isLib := AcornModuleInventory.libraryModule name
  let isTool := AcornModuleInventory.isToolingModule name
  if AcornModuleInventory.isArchiveModule name then
    .retiredArchive
  else if isLib && isTool then
    .ambiguous
  else if isLib then
    .library
  else if isTool then
    .tooling
  else
    .unowned

theorem classifyTrackedSourceModule_rejects_archive (name : Name)
    (h : AcornModuleInventory.isArchiveModule name = true) :
    classifyTrackedSourceModule name = .retiredArchive := by
  simp [classifyTrackedSourceModule, h]

private theorem selfCheck_classifyTrackedSourceModule :
    classifyTrackedSourceModule `AcornRung1Archive = .retiredArchive ∧
    classifyTrackedSourceModule `AcornRung1Archive.CurrentMultiStep = .retiredArchive ∧
    classifyTrackedSourceModule `Unowned.Module = .unowned ∧
    classifyTrackedSourceModule `AcornVerif.Endurance = .library ∧
    classifyTrackedSourceModule `AcornVerif.Decimal = .library ∧
    classifyTrackedSourceModule `AcornTools.OwnershipSource = .tooling := by
  decide

def sources : IO (Array Name) := do
  let tracked ← AcornModuleInventory.allTrackedModules
  require (tracked.toList.eraseDups.length == tracked.size) "duplicate discovered module"
  let mut toolCount := 0
  for name in tracked do
    match classifyTrackedSourceModule name with
    | .library => pure ()
    | .tooling => toolCount := toolCount + 1
    | .retiredArchive =>
      require false s!"retired archive module {name} is no longer owned"
    | .unowned =>
      require false s!"unowned maintained module {name}"
    | .ambiguous =>
      require false s!"module owned by multiple classes {name}"
  require (toolCount > 0) "no tooling modules discovered"
  return tracked

def inventory (modules : Array Name) : IO (Array (String × Name) × Array String) := do
  let output ← IO.Process.output (← AcornTrackedFiles.bootstrapProcess
    #["script", "run", "acornTargets"])
  require (output.exitCode == 0) s!"Lake target discovery failed: {output.stderr}"
  let values ← IO.ofExcept ((← IO.ofExcept (Json.parse output.stdout)).getArr?)
  let mut actual := #[]
  let mut waiting := #[]
  for value in values do
    let target ← IO.ofExcept (value.getObjValAs? String "target")
    let owner ← IO.ofExcept (value.getObjValAs? String "module")
    actual := actual.push (target, owner.toName)
    if ← IO.ofExcept (value.getObjValAs? Bool "needs") then waiting := waiting.push target
  require (actual.toList.eraseDups.length == actual.size) "duplicate Lake executable"
  for entry in actual do
    require (AcornOwnership.executables.contains entry) s!"unowned Lake executable {entry}"
  for entry in AcornOwnership.executables do
    require (actual.contains entry) s!"stale executable owner {entry}"
    require (modules.contains entry.2) s!"unmaintained executable root {entry}"
  return (actual, waiting)

def targets (modules : Array Name) : IO (Array (String × Name)) :=
  return (← inventory modules).1

end AcornOwnershipAudit
