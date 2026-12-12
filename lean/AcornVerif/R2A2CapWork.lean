module

public import AcornPrimitives.R2A2Cap
public import AcornPrimitives.R2A2CapCodec

public section

namespace Acorn.R2A2Cap

private theorem bind_within' {α β : Type} {first : CostedWith R2A2CapSite α}
    {next : α → CostedWith R2A2CapSite β} {κ : CostsOf R2A2CapSite} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

@[expose] def foldNatWork (κ : CostsOf R2A2CapSite) (n body : Nat) : Nat :=
  n * (κ .visit + body) + κ .visit

private theorem foldNatRecCosted_within {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith R2A2CapSite α) (κ : CostsOf R2A2CapSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (foldNatRecCosted rem i acc f).Within κ (foldNatWork κ rem bound) := by
  induction rem generalizing i acc with
  | zero =>
    unfold foldNatRecCosted foldNatWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold foldNatRecCosted foldNatWork
    have hNext := ih (i + 1) (f acc i).val
    unfold foldNatWork at hNext
    refine (CostedWith.charge_within (bind_within' (hf acc i) hNext)).mono ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem foldNatCosted_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith R2A2CapSite α) (κ : CostsOf R2A2CapSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (foldNatCosted n init f).Within κ (foldNatWork κ n bound) :=
  foldNatRecCosted_within n 0 init f κ bound hf

private theorem foldRowsRecCosted_indexed {α : Type} (P : Nat → α → Prop) :
    ∀ (rem u : Nat) (rows : List (List Nat)) (acc : α)
      (f : α → Nat → List Nat → CostedWith R2A2CapSite α),
      P u acc → (∀ k a row, P k a → P (k + 1) (f a k row).val) →
      P (u + rem) (foldRowsRecCosted rem u rows acc f).val
  | 0, u, _, acc, _, hInit, _ => by
    unfold foldRowsRecCosted
    simpa only [CostedWith.op_val, Nat.add_zero] using hInit
  | rem + 1, u, rows, acc, f, hInit, hStep => by
    unfold foldRowsRecCosted
    dsimp only
    rw [CostedWith.charge_val, costedBind_val]
    have hEq : u + 1 + rem = u + (rem + 1) := by omega
    rw [← hEq]
    cases rows with
    | nil =>
      exact foldRowsRecCosted_indexed P rem (u + 1) [] _ f (hStep u acc [] hInit) hStep
    | cons r rs =>
      exact foldRowsRecCosted_indexed P rem (u + 1) rs _ f (hStep u acc r hInit) hStep

private theorem foldRowsRecCosted_preserves {α : Type} (P : α → Prop) (rem u : Nat)
    (rows : List (List Nat)) (acc : α)
    (f : α → Nat → List Nat → CostedWith R2A2CapSite α)
    (hInit : P acc) (hStep : ∀ a k row, P a → P (f a k row).val) :
    P (foldRowsRecCosted rem u rows acc f).val :=
  foldRowsRecCosted_indexed (fun _ a => P a) rem u rows acc f hInit (fun k a row h => hStep a k row h)

private theorem foldFanInHalfRecCosted_preserves {α : Type} (P : α → Prop) (obsDim u kOff : Nat) :
    ∀ (rem k : Nat) (row : List Nat) (acc : α)
      (f : α → Nat → Nat → CostedWith R2A2CapSite α),
      P acc → (∀ a j idx, P a → P (f a j idx).val) →
      P (foldFanInHalfRecCosted obsDim u kOff rem k row acc f).val.1
  | 0, _, _, acc, _, hInit, _ => by
    unfold foldFanInHalfRecCosted
    simpa only [CostedWith.op_val] using hInit
  | rem + 1, k, row, acc, f, hInit, hStep => by
    unfold foldFanInHalfRecCosted
    dsimp only
    rw [CostedWith.charge_val, costedBind_val]
    exact foldFanInHalfRecCosted_preserves P obsDim u kOff rem (k + 1) _ _ f
      (hStep acc k _ hInit) hStep

private theorem foldRowsRecCosted_within {α : Type} (rem u : Nat) (rows : List (List Nat))
    (acc : α) (f : α → Nat → List Nat → CostedWith R2A2CapSite α) (κ : CostsOf R2A2CapSite)
    (bound : Nat) (hf : ∀ a k row, (f a k row).Within κ bound) :
    (foldRowsRecCosted rem u rows acc f).Within κ (foldNatWork κ rem bound) := by
  induction rem generalizing u rows acc with
  | zero =>
    unfold foldRowsRecCosted foldNatWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold foldRowsRecCosted foldNatWork
    cases rows with
    | nil =>
      dsimp only
      have hNext := ih (u + 1) [] (f acc u []).val
      unfold foldNatWork at hNext
      refine (CostedWith.charge_within (bind_within' (hf acc u []) hNext)).mono ?_
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | cons r rs =>
      dsimp only
      have hNext := ih (u + 1) rs (f acc u r).val
      unfold foldNatWork at hNext
      refine (CostedWith.charge_within (bind_within' (hf acc u r) hNext)).mono ?_
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem foldFanInHalfRecCosted_within {α : Type} (obsDim u kOff rem k : Nat)
    (row : List Nat) (acc : α) (f : α → Nat → Nat → CostedWith R2A2CapSite α)
    (κ : CostsOf R2A2CapSite) (bound : Nat) (hf : ∀ a j idx, (f a j idx).Within κ bound) :
    (foldFanInHalfRecCosted obsDim u kOff rem k row acc f).Within κ (foldNatWork κ rem bound) := by
  induction rem generalizing k row acc with
  | zero =>
    unfold foldFanInHalfRecCosted foldNatWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit (acc, row) κ
  | succ rem ih =>
    unfold foldFanInHalfRecCosted foldNatWork
    cases row with
    | nil =>
      dsimp only
      have hNext := ih (k + 1) [] (f acc k ((u * 17 + (kOff + k) * 5) % (max 1 obsDim))).val
      unfold foldNatWork at hNext
      refine (CostedWith.charge_within (bind_within' (hf acc k _) hNext)).mono ?_
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | cons idx rest =>
      dsimp only
      have hNext := ih (k + 1) rest (f acc k idx).val
      unfold foldNatWork at hNext
      refine (CostedWith.charge_within (bind_within' (hf acc k idx) hNext)).mono ?_
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem findLegalRecCosted_within {n : Nat} (allowed : Vector Bool n) (rem i : Nat)
    (κ : CostsOf R2A2CapSite) :
    (findLegalRecCosted allowed rem i).Within κ (rem * κ .visit + κ .read) := by
  induction rem generalizing i with
  | zero =>
    unfold findLegalRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .read (none : Option (Fin n)) κ
  | succ rem ih =>
    unfold findLegalRecCosted
    have hBody : (if h : i < n then
        if allowed[i] = true then CostedWith.op (σ := R2A2CapSite) .read (some ⟨i, h⟩)
        else findLegalRecCosted allowed rem (i + 1)
      else CostedWith.op .read none).Within κ (rem * κ .visit + κ .read) := by
      split
      · split
        · exact (CostedWith.op_within .read _ κ).mono (Nat.le_add_left _ _)
        · exact ih (i + 1)
      · exact (CostedWith.op_within .read _ κ).mono (Nat.le_add_left _ _)
    refine (CostedWith.charge_within hBody).mono ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega

@[expose] def firstLegalWork (κ : CostsOf R2A2CapSite) (actCount : Nat) : Nat :=
  actCount * κ .visit + κ .read + κ .actionSelect

private theorem firstLegalCosted_within {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) (κ : CostsOf R2A2CapSite) :
    (firstLegalCosted mask).Within κ (firstLegalWork κ maxActions.word.toNat) := by
  unfold firstLegalCosted firstLegalWork
  apply bind_within'
  · exact findLegalRecCosted_within mask.allowed maxActions.word.toNat 0 κ
  · cases (findLegalRecCosted mask.allowed maxActions.word.toNat 0).val with
    | some a => exact CostedWith.op_within .actionSelect a κ
    | none => exact CostedWith.op_within .actionSelect (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat) κ

private theorem replicateArrayCosted_within {α : Type} (n : Nat) (v : α)
    (κ : CostsOf R2A2CapSite) :
    (replicateArrayCosted n v).Within κ (Library.replicate.control (κ .visit) n) := by
  unfold replicateArrayCosted
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact CostedWith.replicate_within n v κ
    · exact CostedWith.pure_within _ κ
  · dsimp only [CostSite.visit]
    omega

private theorem listGetCosted_within {α : Type} (xs : List α) (n : Nat)
    (κ : CostsOf R2A2CapSite) :
    (listGetCosted xs n).Within κ (xs.length * κ .visit + κ .read) := by
  induction xs generalizing n with
  | nil =>
    unfold listGetCosted
    simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .read (none : Option α) κ
  | cons x rest ih =>
    cases n with
    | zero =>
      unfold listGetCosted
      exact (CostedWith.op_within .read (some x) κ).mono (Nat.le_add_left _ _)
    | succ k =>
      unfold listGetCosted
      refine (CostedWith.charge_within (ih k)).mono ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem insertSorted32Costed_length (x : Binary32) (xs : List Binary32) :
    (insertSorted32Costed x xs).val.length = xs.length + 1 := by
  induction xs with
  | nil =>
    unfold insertSorted32Costed
    simp only [CostedWith.op_val, List.length_singleton, List.length_nil]
  | cons y ys ih =>
    unfold insertSorted32Costed
    simp only [CostedWith.charge_val, CostedWith.ite_val, CostedWith.pure_val, costedBind_val]
    split
    · rfl
    · simp only [List.length_cons, ih]

private theorem insertSorted32Costed_within (x : Binary32) (xs : List Binary32)
    (κ : CostsOf R2A2CapSite) :
    (insertSorted32Costed x xs).Within κ ((xs.length + 1) * κ .compare) := by
  induction xs with
  | nil =>
    unfold insertSorted32Costed
    simpa only [List.length_nil, Nat.zero_add, Nat.one_mul] using
      CostedWith.op_within .compare [x] κ
  | cons y ys ih =>
    unfold insertSorted32Costed
    have hNo : ((insertSorted32Costed x ys).bind (fun rest => CostedWith.pure (y :: rest))).Within κ
        ((ys.length + 1) * κ .compare) :=
      (bind_within' ih (CostedWith.pure_within (y :: (insertSorted32Costed x ys).val) κ)).mono
        (Nat.le_of_eq (Nat.add_zero _))
    refine (CostedWith.charge_within
      (CostedWith.ite_within
        (fun _ => (CostedWith.pure_within (x :: y :: ys) κ).mono (Nat.zero_le _))
        (fun _ => hNo))).mono ?_
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sort32Costed_length (acc xs : List Binary32) :
    (sort32Costed acc xs).val.length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil =>
    unfold sort32Costed
    simp only [CostedWith.op_val, List.length_nil, Nat.add_zero]
  | cons x rest ih =>
    unfold sort32Costed
    simp only [CostedWith.charge_val, costedBind_val]
    rw [ih, insertSorted32Costed_length]
    simp only [List.length_cons]
    omega

private theorem sort32Costed_within (acc xs : List Binary32) (κ : CostsOf R2A2CapSite) :
    (sort32Costed acc xs).Within κ
      (xs.length * (κ .visit + (acc.length + xs.length) * κ .compare) + κ .visit) := by
  induction xs generalizing acc with
  | nil =>
    unfold sort32Costed
    simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .visit acc κ
  | cons x rest ih =>
    unfold sort32Costed
    have hIns := insertSorted32Costed_within x acc κ
    have hRest := ih (insertSorted32Costed x acc).val
    rw [insertSorted32Costed_length] at hRest
    have hEq : acc.length + 1 + rest.length = acc.length + (rest.length + 1) := by omega
    rw [hEq] at hRest
    refine (CostedWith.charge_within (bind_within' hIns hRest)).mono ?_
    have hStepLe : (acc.length + 1) * κ .compare ≤
        (acc.length + (rest.length + 1)) * κ .compare :=
      Nat.mul_le_mul_right (κ .compare) (by omega)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

@[expose] def median32Work (κ : CostsOf R2A2CapSite) (len : Nat) : Nat :=
  (len * (κ .visit + len * κ .compare) + κ .visit) +
    Library.length.control (κ .visit) len + (len * κ .visit + κ .read) + κ .scalarOp

private theorem median32Costed_within (ops : R2A2CapOps) (xs : List Binary32)
    (κ : CostsOf R2A2CapSite) :
    (median32Costed ops xs).Within κ (median32Work κ xs.length) := by
  unfold median32Costed median32Work
  have hSort := sort32Costed_within [] xs κ
  simp only [List.length_nil, Nat.zero_add] at hSort
  have hLenEq : (sort32Costed [] xs).val.length = xs.length := by
    simpa only [List.length_nil, Nat.zero_add] using sort32Costed_length [] xs
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact hSort
    · apply bind_within'
      · exact CostedWith.length_within (sort32Costed [] xs).val κ
      · apply bind_within'
        · exact listGetCosted_within (sort32Costed [] xs).val _ κ
        · cases (listGetCosted (sort32Costed [] xs).val _).val <;>
            exact CostedWith.op_within R2A2CapSite.scalarOp _ κ
  · rw [hLenEq]
    dsimp only [CostSite.visit]
    omega

@[expose] def encodeObsWork (κ : CostsOf R2A2CapSite) (cfg : Config)
    (maxTokens maxScalars : Nat) : Nat :=
  Library.replicate.control (κ .visit) (max 1 cfg.tokenBuckets) +
    Library.foldl.work (κ .visit) maxTokens (κ .encodeToken) +
    Library.replicate.control (κ .visit) (max 1 cfg.scalarBuckets) +
    Library.replicate.control (κ .visit) (max 1 cfg.scalarBuckets) +
    foldNatWork κ maxScalars (κ .encodeScalar) +
    foldNatWork κ cfg.obsDim (κ .encodeOut)

private theorem encodeObsCosted_within {maxTokens maxScalars : Nat} (ops : R2A2CapOps)
    (cfg : Config) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf R2A2CapSite) :
    (encodeObsCosted ops cfg obs).Within κ (encodeObsWork κ cfg maxTokens maxScalars) := by
  unfold encodeObsCosted encodeObsWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact replicateArrayCosted_within (max 1 cfg.tokenBuckets) _ κ
    · apply bind_within'
      · exact (CostedWith.foldl_within (fun _ _ _ => CostedWith.op_within .encodeToken _ κ)).mono
          (Library.work_mono .foldl obs.tokensBounded (Nat.le_refl _))
      · apply bind_within'
        · exact replicateArrayCosted_within (max 1 cfg.scalarBuckets) _ κ
        · apply bind_within'
          · exact replicateArrayCosted_within (max 1 cfg.scalarBuckets) _ κ
          · apply bind_within'
            · exact foldNatCosted_within maxScalars _ _ κ (κ .encodeScalar)
                (fun _ _ => CostedWith.op_within .encodeScalar _ κ)
            · exact foldNatCosted_within cfg.obsDim _ _ κ (κ .encodeOut)
                (fun _ _ => CostedWith.op_within .encodeOut _ κ)
  · dsimp only [CostSite.visit]
    omega

@[expose] def forwardBankWork (κ : CostsOf R2A2CapSite) (cfg : Config) : Nat :=
  foldNatWork κ cfg.bankSize
    (foldNatWork κ (cfg.fanIn / 2) (κ .sparseForward) +
      foldNatWork κ (cfg.fanIn / 2) (κ .sparseForward) + κ .sparseForward)

private theorem forwardBankCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs : Array Binary32) (κ : CostsOf R2A2CapSite) :
    (forwardBankCosted ops state obs).Within κ (forwardBankWork κ state.cfg) := by
  unfold forwardBankCosted forwardBankWork
  dsimp only
  refine foldRowsRecCosted_within state.cfg.bankSize 0 state.cfg.fanInIndices _ _ κ _ fun acc u row => ?_
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldFanInHalfRecCosted_within state.cfg.obsDim u 0 (state.cfg.fanIn / 2) 0 row _ _ κ
        (κ .sparseForward) (fun _ _ _ => CostedWith.op_within .sparseForward _ κ)
    · apply bind_within'
      · exact foldFanInHalfRecCosted_within state.cfg.obsDim u (state.cfg.fanIn / 2)
          (state.cfg.fanIn / 2) 0 _ _ _ κ (κ .sparseForward)
          (fun _ _ _ => CostedWith.op_within .sparseForward _ κ)
      · exact CostedWith.op_within .sparseForward _ κ
  · omega

@[expose] def evalQValuesWork (κ : CostsOf R2A2CapSite) (cfg : Config) (actCount : Nat) : Nat :=
  foldNatWork κ actCount
    (foldNatWork κ cfg.obsDim (κ .readoutDot) +
      foldNatWork κ cfg.bankSize (κ .readoutDot) + κ .readoutDot)

private theorem evalQValuesCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs feats : Array Binary32) (κ : CostsOf R2A2CapSite) :
    (evalQValuesCosted ops state obs feats).Within κ
      (evalQValuesWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold evalQValuesCosted evalQValuesWork
  dsimp only
  refine foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ _ fun out a => ?_
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNatCosted_within state.cfg.obsDim _ _ κ (κ .readoutDot)
        (fun _ _ => CostedWith.op_within .readoutDot _ κ)
    · apply bind_within'
      · exact foldNatCosted_within state.cfg.bankSize _ _ κ (κ .readoutDot)
          (fun _ _ => CostedWith.op_within .readoutDot _ κ)
      · exact CostedWith.op_within .readoutDot _ κ
  · omega

@[expose] def selectActionRawWork (κ : CostsOf R2A2CapSite) (actCount : Nat) : Nat :=
  firstLegalWork κ actCount +
    foldNatWork κ actCount (κ .actionSelect) +
    foldNatWork κ actCount (κ .actionSelect) + κ .actionSelect

private theorem selectActionRawCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (rng : Acorn.Rng.Xoshiro256) (κ : CostsOf R2A2CapSite) :
    (selectActionRawCosted ops cfg qVals mask rng).Within κ
      (selectActionRawWork κ w.iface.maxActions.word.toNat) := by
  unfold selectActionRawCosted selectActionRawWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact firstLegalCosted_within mask κ
    · apply bind_within'
      · exact foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
          (fun _ _ => CostedWith.op_within .actionSelect _ κ)
      · apply bind_within'
        · exact foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
            (fun _ _ => CostedWith.op_within .actionSelect _ κ)
        · exact CostedWith.op_within .actionSelect _ κ
  · omega

private theorem selectActionRawCosted_legal {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (rng : Acorn.Rng.Xoshiro256) :
    mask.allowed[(selectActionRawCosted ops cfg qVals mask rng).val.1] = true := by
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val, firstLegalCosted_val]
  have hPick : ∀ (items : Array (Fin w.iface.maxActions.word.toNat))
      (r : Acorn.Rng.Xoshiro256),
      (∀ i (hi : i < items.size), mask.allowed[items[i]'hi] = true) →
      mask.allowed[(pickFromArray items mask.firstLegal r).1] = true := by
    intro items r hItems
    unfold pickFromArray
    dsimp only
    split
    · rename_i hPos
      exact hItems _ (Nat.mod_lt _ hPos)
    · exact mask.firstLegal_allowed
  have hPush : ∀ (arr : Array (Fin w.iface.maxActions.word.toNat))
      (a : Fin w.iface.maxActions.word.toNat),
      (∀ j (hj : j < arr.size), mask.allowed[arr[j]'hj] = true) →
      mask.allowed[a] = true →
      ∀ j (hj : j < (arr.push a).size), mask.allowed[(arr.push a)[j]'hj] = true := by
    intro arr a hArr hA j hj
    by_cases hOld : j < arr.size
    · simp only [Array.getElem_push_lt hOld]
      exact hArr j hOld
    · have hEq : j = arr.size := by rw [Array.size_push] at hj; omega
      subst hEq
      simp only [Array.getElem_push_eq]
      exact hA
  suffices hGoal : ∀ p : Array (Fin w.iface.maxActions.word.toNat) ×
        Array (Fin w.iface.maxActions.word.toNat),
      ((∀ i (hi : i < p.1.size), mask.allowed[p.1[i]'hi] = true) ∧
        (∀ i (hi : i < p.2.size), mask.allowed[p.2[i]'hi] = true)) →
      mask.allowed[(if rng.nextF64.1.less (Conversion.widen (admitOp ops cfg.epsilon)) then
          pickFromArray p.2 mask.firstLegal rng.nextF64.2
        else pickFromArray p.1 mask.firstLegal rng.nextF64.2).1] = true by
    apply hGoal
    exact foldNatCosted_preserves
      (fun p : Array (Fin w.iface.maxActions.word.toNat) × Array (Fin w.iface.maxActions.word.toNat) =>
        (∀ i (hi : i < p.1.size), mask.allowed[p.1[i]'hi] = true) ∧
        (∀ i (hi : i < p.2.size), mask.allowed[p.2[i]'hi] = true))
      w.iface.maxActions.word.toNat (#[], #[]) _
      ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
      fun ⟨tAcc, lAcc⟩ i ⟨h1, h2⟩ => by
        simp only [CostedWith.op_val]
        split
        · rename_i hLt
          split
          · rename_i hAllow
            refine ⟨?_, hPush lAcc ⟨i, hLt⟩ h2 hAllow⟩
            split
            · exact hPush tAcc ⟨i, hLt⟩ h1 hAllow
            · exact h1
          · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
  intro p hPair
  split
  · exact hPick _ _ hPair.2
  · exact hPick _ _ hPair.1

@[expose] def findGtVictimWork (κ : CostsOf R2A2CapSite) (cfg : Config)
    (actCount rankUtilLen : Nat) : Nat :=
  foldNatWork κ cfg.bankSize (foldNatWork κ actCount (κ .gtVictim) + κ .gtVictim) +
    Library.toList.control (κ .visit) cfg.bankSize +
    median32Work κ cfg.bankSize +
    Library.toList.control (κ .visit) rankUtilLen +
    median32Work κ rankUtilLen +
    foldNatWork κ cfg.bankSize (κ .gtVictim) + κ .scalarOp

private theorem findGtVictimCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (accrualReady : Bool) (κ : CostsOf R2A2CapSite) :
    (findGtVictimCosted ops state accrualReady).Within κ
      (findGtVictimWork κ state.cfg w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
  unfold findGtVictimCosted findGtVictimWork
  dsimp only
  let meanAlphasCosted := foldNatCosted state.cfg.bankSize (Array.mkEmpty state.cfg.bankSize)
    fun acc u =>
      CostedWith.bind
        (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
          CostedWith.op .gtVictim
            (admitOp ops (s.add (stepSizeOp ops
              (getB32 state.head.betaNl (a * state.cfg.bankSize + u))))))
        fun sumA =>
          CostedWith.op .gtVictim
            (acc.push (admitOp ops (sumA.div
              (Binary32.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64))))
  have hMeanSz : meanAlphasCosted.val.size = state.cfg.bankSize := by
    dsimp only [meanAlphasCosted]
    rw [foldNatCosted_val]
    unfold foldNat
    rw [foldNatRec_size_push _ _ _ _ (fun _ _ => by simp only [costedBind_val, CostedWith.op_val, Array.size_push])]
    simp
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNatCosted_within state.cfg.bankSize _ _ κ _ fun _ _ =>
        bind_within' (foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ (κ .gtVictim)
          (fun _ _ => CostedWith.op_within .gtVictim _ κ))
          (CostedWith.op_within .gtVictim _ κ)
    · apply bind_within'
      · exact CostedWith.arrayToList_within _ κ
      · apply bind_within'
        · exact median32Costed_within ops _ κ
        · apply bind_within'
          · exact CostedWith.arrayToList_within state.stats.rankUtil κ
          · apply bind_within'
            · exact median32Costed_within ops _ κ
            · apply bind_within'
              · exact foldNatCosted_within state.cfg.bankSize _ _ κ (κ .gtVictim)
                  (fun _ _ => CostedWith.op_within .gtVictim _ κ)
              · exact CostedWith.op_within .scalarOp _ κ
  · have hLen1 : (CostedWith.arrayToList (σ := R2A2CapSite) meanAlphasCosted.val).val.length =
        state.cfg.bankSize := by
      rw [CostedWith.arrayToList_val, Array.length_toList]
      exact hMeanSz
    have hLen2 : (CostedWith.arrayToList (σ := R2A2CapSite) state.stats.rankUtil).val.length =
        state.stats.rankUtil.size := by
      rw [CostedWith.arrayToList_val, Array.length_toList]
    rw [hMeanSz, hLen1, hLen2]
    dsimp only [CostSite.visit]
    omega

@[expose] def replaceGtHeadWork (κ : CostsOf R2A2CapSite) (actCount : Nat) : Nat :=
  foldNatWork κ actCount (κ .gtReplace) + κ .gtReplace

private theorem replaceGtHeadCosted_within (ops : R2A2CapOps) (cfg : Config) (actCount u : Nat)
    (fm : Binary32) (hd : ReadoutParams) (κ : CostsOf R2A2CapSite) :
    (replaceGtHeadCosted ops cfg actCount u fm hd).Within κ (replaceGtHeadWork κ actCount) := by
  unfold replaceGtHeadCosted replaceGtHeadWork
  dsimp only
  exact bind_within'
    (foldNatCosted_within actCount _ _ κ (κ .gtReplace)
      (fun _ _ => CostedWith.op_within .gtReplace _ κ))
    (CostedWith.op_within .gtReplace _ κ)

@[expose] def replaceGtSparseWork (κ : CostsOf R2A2CapSite) (cfg : Config) : Nat :=
  foldNatWork κ (cfg.fanIn / 2) (κ .gtReplace) + κ .gtReplace

private theorem replaceGtSparseCosted_within (ops : R2A2CapOps) (cfg : Config) (u : Nat)
    (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) (κ : CostsOf R2A2CapSite) :
    (replaceGtSparseCosted ops cfg u sp rng).Within κ (replaceGtSparseWork κ cfg) := by
  unfold replaceGtSparseCosted replaceGtSparseWork
  dsimp only
  exact bind_within'
    (foldNatCosted_within (cfg.fanIn / 2) _ _ κ (κ .gtReplace)
      (fun _ _ => CostedWith.op_within .gtReplace _ κ))
    (CostedWith.op_within .gtReplace _ κ)

@[expose] def applyGtReplacementWork (κ : CostsOf R2A2CapSite) (cfg : Config)
    (actCount rankUtilLen : Nat) : Nat :=
  findGtVictimWork κ cfg actCount rankUtilLen +
    replaceGtHeadWork κ actCount +
    replaceGtSparseWork κ cfg +
    κ .scalarOp + κ .gtReplace

private theorem applyGtReplacementCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (κ : CostsOf R2A2CapSite) :
    (applyGtReplacementCosted ops state).Within κ
      (applyGtReplacementWork κ state.cfg w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
  unfold applyGtReplacementCosted applyGtReplacementWork
  dsimp only
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
    (fun _ => ?_)
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact findGtVictimCosted_within ops state true κ
    · cases (findGtVictimCosted ops state true).val with
      | none =>
        exact (CostedWith.op_within .scalarOp _ κ).mono
          (show κ .scalarOp ≤ replaceGtHeadWork κ w.iface.maxActions.word.toNat +
            replaceGtSparseWork κ state.cfg + κ .scalarOp + κ .gtReplace by omega)
      | some u =>
        apply CostedWith.Within.mono
        · apply bind_within'
          · exact replaceGtHeadCosted_within ops state.cfg w.iface.maxActions.word.toNat u _ state.head κ
          · apply bind_within'
            · exact replaceGtSparseCosted_within ops state.cfg u state.sparse state.rng κ
            · exact CostedWith.op_within .gtReplace _ κ
        · omega
  · omega

@[expose] def updateUtilitiesWork (κ : CostsOf R2A2CapSite) (cfg : Config) (actCount : Nat) : Nat :=
  foldNatWork κ cfg.bankSize (foldNatWork κ actCount (κ .utilUpdate) + κ .utilUpdate) + κ .utilUpdate

private theorem updateUtilitiesCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) (κ : CostsOf R2A2CapSite) :
    (updateUtilitiesCosted ops state feats).Within κ
      (updateUtilitiesWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold updateUtilitiesCosted updateUtilitiesWork
  dsimp only
  refine bind_within'
    (foldNatCosted_within state.cfg.bankSize _ _ κ _ fun _ _ =>
      bind_within'
        (foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ (κ .utilUpdate)
          (fun _ _ => CostedWith.op_within .utilUpdate _ κ))
        (CostedWith.op_within .utilUpdate _ κ))
    (CostedWith.op_within .utilUpdate _ κ)

@[expose] def updateBlockBetasWork (κ : CostsOf R2A2CapSite) (count : Nat) : Nat :=
  foldNatWork κ count (κ .metaBeta) + foldNatWork κ count (κ .metaBeta) + κ .scalarOp

private theorem updateBlockBetasCosted_within (ops : R2A2CapOps) (cfg : Config) (block : Block)
    (count base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32) (κ : CostsOf R2A2CapSite) :
    (updateBlockBetasCosted ops cfg block count base td xs betas hs vs).Within κ
      (updateBlockBetasWork κ count) := by
  unfold updateBlockBetasCosted updateBlockBetasWork
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNatCosted_within count _ _ κ (κ .metaBeta)
        (fun _ _ => CostedWith.op_within .metaBeta _ κ)
    · refine CostedWith.ite_within (bound := foldNatWork κ count (κ .metaBeta) + κ .scalarOp)
        (fun _ =>
          bind_within'
            (foldNatCosted_within count _ _ κ (κ .metaBeta)
              (fun _ _ => CostedWith.op_within .metaBeta _ κ))
            (CostedWith.op_within .scalarOp _ κ))
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
  · omega

@[expose] def updateHeadBetasWork (κ : CostsOf R2A2CapSite) (cfg : Config) : Nat :=
  updateBlockBetasWork κ cfg.obsDim + updateBlockBetasWork κ cfg.bankSize + κ .metaBeta

private theorem updateHeadBetasCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (κ : CostsOf R2A2CapSite) :
    (updateHeadBetasCosted ops state pr td).Within κ (updateHeadBetasWork κ state.cfg) := by
  unfold updateHeadBetasCosted updateHeadBetasWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact updateBlockBetasCosted_within ops state.cfg .linear state.cfg.obsDim _ td _ _ _ _ κ
    · apply bind_within'
      · exact updateBlockBetasCosted_within ops state.cfg .nonlinear
          state.cfg.bankSize _ td _ _ _ _ κ
      · exact CostedWith.op_within .metaBeta _ κ
  · omega

@[expose] def updateReadoutWeightsWork (κ : CostsOf R2A2CapSite) (cfg : Config) : Nat :=
  foldNatWork κ cfg.obsDim (κ .weightUpdate) +
    foldNatWork κ cfg.bankSize (κ .weightUpdate) + κ .weightUpdate

private theorem updateReadoutWeightsCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (upd : HeadBetaUpdates) (κ : CostsOf R2A2CapSite) :
    (updateReadoutWeightsCosted ops state pr td upd).Within κ
      (updateReadoutWeightsWork κ state.cfg) := by
  unfold updateReadoutWeightsCosted updateReadoutWeightsWork updateWeightSliceCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNatCosted_within state.cfg.obsDim _ _ κ (κ .weightUpdate)
        (fun _ _ => CostedWith.op_within .weightUpdate _ κ)
    · apply bind_within'
      · exact foldNatCosted_within state.cfg.bankSize _ _ κ (κ .weightUpdate)
          (fun _ _ => CostedWith.op_within .weightUpdate _ κ)
      · exact CostedWith.op_within .weightUpdate _ κ
  · omega

@[expose] def updateSparseBankWeightsWork (κ : CostsOf R2A2CapSite) (cfg : Config) : Nat :=
  foldNatWork κ cfg.bankSize
    (foldNatWork κ (cfg.fanIn / 2) (κ .sparseBackprop) +
      foldNatWork κ (cfg.fanIn / 2) (κ .sparseBackprop) + κ .sparseBackprop) + κ .sparseBackprop

private theorem updateSparseBankWeightsCosted_within {w : Acorn.Wire.WireInterface}
    (ops : R2A2CapOps) (cfg : Config) (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (κ : CostsOf R2A2CapSite) :
    (updateSparseBankWeightsCosted ops cfg sp oldWNl pr td).Within κ
      (updateSparseBankWeightsWork κ cfg) := by
  unfold updateSparseBankWeightsCosted updateSparseBankWeightsWork
  dsimp only
  refine bind_within'
    (foldRowsRecCosted_within cfg.bankSize 0 cfg.fanInIndices _ _ κ _ fun cur u row => ?_)
    (CostedWith.op_within .sparseBackprop _ κ)
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldFanInHalfRecCosted_within cfg.obsDim u 0 (cfg.fanIn / 2) 0 row cur.valW _ κ
        (κ .sparseBackprop) (fun _ _ _ => CostedWith.op_within .sparseBackprop _ κ)
    · apply bind_within'
      · exact foldFanInHalfRecCosted_within cfg.obsDim u (cfg.fanIn / 2) (cfg.fanIn / 2) 0
          _ cur.gateW _ κ (κ .sparseBackprop) (fun _ _ _ => CostedWith.op_within .sparseBackprop _ κ)
      · exact CostedWith.op_within .sparseBackprop _ κ
  · omega

@[expose] def learnFromPrevWork (κ : CostsOf R2A2CapSite) (cfg : Config) : Nat :=
  updateHeadBetasWork κ cfg + updateReadoutWeightsWork κ cfg +
    updateSparseBankWeightsWork κ cfg + κ .scalarOp

private theorem learnFromPrevCosted_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat)
    (rewardAdmitted qAction : Binary32) (κ : CostsOf R2A2CapSite) :
    (learnFromPrevCosted ops state pr rewardAdmitted qAction).Within κ
      (learnFromPrevWork κ state.cfg) := by
  unfold learnFromPrevCosted learnFromPrevWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact updateHeadBetasCosted_within ops state pr _ κ
    · apply bind_within'
      · exact updateReadoutWeightsCosted_within ops state pr _ _ κ
      · apply bind_within'
        · exact updateSparseBankWeightsCosted_within ops state.cfg _ _ pr _ κ
        · exact CostedWith.op_within .scalarOp _ κ
  · omega


private theorem updateUtilities_stats_sizes {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    let u := (updateUtilitiesCosted ops state feats).val
    u.cfg = state.cfg ∧
    u.sparse = state.sparse ∧
    u.head = state.head ∧
    u.stats.fMean.size = state.stats.fMean.size ∧
    u.stats.fVar.size = state.stats.fVar.size ∧
    u.stats.rankUtil.size = state.stats.rankUtil.size ∧
    u.stats.unitAge.size = state.stats.unitAge.size := by
  unfold updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine ⟨trivial, trivial, trivial, ?_⟩
  refine foldNatCosted_preserves
    (fun t : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      t.1.size = state.stats.fMean.size ∧ t.2.1.size = state.stats.fVar.size ∧
      t.2.2.1.size = state.stats.rankUtil.size ∧ t.2.2.2.size = state.stats.unitAge.size)
    state.cfg.bankSize _ _ ⟨rfl, rfl, rfl, rfl⟩ fun a k ⟨h1, h2, h3, h4⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h1, (setB32_size _ _ _).trans h2,
        (setB32_size _ _ _).trans h3, (setNat_size _ _ _).trans h4⟩

@[expose] def stepCoreUpdateWork (κ : CostsOf R2A2CapSite) (cfg : Config)
    (actCount rankUtilLen : Nat) : Nat :=
  κ .scalarOp + learnFromPrevWork κ cfg +
    updateUtilitiesWork κ cfg actCount +
    applyGtReplacementWork κ cfg actCount rankUtilLen +
    κ .stepClose

private theorem stepCoreUpdateCosted_within (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (obs feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (admittedReward : Binary32) (κ : CostsOf R2A2CapSite) :
    (stepCoreUpdateCosted ops w state obs feats pPre qPre action qAct rng1 admittedReward).Within κ
      (stepCoreUpdateWork κ state.cfg w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
  unfold stepCoreUpdateCosted stepCoreUpdateWork
  dsimp only
  let state1 : AgentState w := { state with rng := rng1 }
  have h1 : (match state1.prev with
      | none => CostedWith.pure state1
      | some pr =>
        CostedWith.bind
          (CostedWith.op R2A2CapSite.scalarOp
            (applyRewNorm ops state1.cfg state1.sigmaR admittedReward))
          fun rn =>
            learnFromPrevCosted ops { state1 with sigmaR := rn.1 } pr rn.2 qAct).Within κ
      (κ .scalarOp + learnFromPrevWork κ state.cfg) := by
    cases hP : state1.prev with
    | none => exact (CostedWith.pure_within _ κ).mono (Nat.zero_le _)
    | some pr =>
      exact bind_within' (CostedWith.op_within .scalarOp _ κ)
        (learnFromPrevCosted_within ops _ pr _ qAct κ)
  have hSt2Cfg :
      (match state1.prev with
       | none => CostedWith.pure (σ := R2A2CapSite) state1
       | some pr =>
         CostedWith.bind
           (CostedWith.op .scalarOp (applyRewNorm ops state1.cfg state1.sigmaR admittedReward))
           fun rn =>
             learnFromPrevCosted ops { state1 with sigmaR := rn.1 } pr rn.2 qAct).val.cfg =
      state.cfg := by
    cases state1.prev with
    | none => simp only [CostedWith.pure_val]; rfl
    | some pr =>
      simp only [costedBind_val, CostedWith.op_val]
      exact learnFromPrev_cfg ops _ pr _ qAct
  have hSt2Ru :
      (match state1.prev with
       | none => CostedWith.pure (σ := R2A2CapSite) state1
       | some pr =>
         CostedWith.bind
           (CostedWith.op .scalarOp (applyRewNorm ops state1.cfg state1.sigmaR admittedReward))
           fun rn =>
             learnFromPrevCosted ops { state1 with sigmaR := rn.1 } pr rn.2 qAct
        ).val.stats.rankUtil.size =
        state.stats.rankUtil.size := by
    cases state1.prev with
    | none => simp only [CostedWith.pure_val]; rfl
    | some pr =>
      unfold learnFromPrevCosted
      simp only [costedBind_val, CostedWith.op_val]
      rfl
  let st2 := (match state1.prev with
      | none => CostedWith.pure (σ := R2A2CapSite) state1
      | some pr =>
        CostedWith.bind
          (CostedWith.op .scalarOp (applyRewNorm ops state1.cfg state1.sigmaR admittedReward))
          fun rn =>
            learnFromPrevCosted ops { state1 with sigmaR := rn.1 } pr rn.2 qAct).val
  have h2 : (updateUtilitiesCosted ops st2 feats).Within κ
      (updateUtilitiesWork κ state.cfg w.iface.maxActions.word.toNat) := by
    rw [← hSt2Cfg]
    exact updateUtilitiesCosted_within ops st2 feats κ
  have hU := updateUtilities_stats_sizes ops st2 feats
  have h3Cfg : (updateUtilitiesCosted ops st2 feats).val.cfg = state.cfg :=
    hU.1.trans hSt2Cfg
  have h3Ru : (updateUtilitiesCosted ops st2 feats).val.stats.rankUtil.size =
      state.stats.rankUtil.size := hU.2.2.2.2.2.1.trans hSt2Ru
  have h3 : (applyGtReplacementCosted ops
      { (updateUtilitiesCosted ops st2 feats).val with
        stepCount := (updateUtilitiesCosted ops st2 feats).val.stepCount + 1 }).Within κ
      (applyGtReplacementWork κ state.cfg w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
    have hGt := applyGtReplacementCosted_within ops
      { (updateUtilitiesCosted ops st2 feats).val with
        stepCount := (updateUtilitiesCosted ops st2 feats).val.stepCount + 1 } κ
    simpa only [h3Cfg, h3Ru] using hGt
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact h1
    · apply bind_within'
      · exact h2
      · apply bind_within'
        · exact h3
        · exact CostedWith.op_within .stepClose _ κ
  · omega

@[expose] def r2a2CapStepWork (κ : CostsOf R2A2CapSite) (cfg : Config)
    (maxTokens maxScalars actCount rankUtilLen : Nat) : Nat :=
  κ .scalarOp +
    encodeObsWork κ cfg maxTokens maxScalars +
    forwardBankWork κ cfg +
    evalQValuesWork κ cfg actCount +
    selectActionRawWork κ actCount +
    stepCoreUpdateWork κ cfg actCount rankUtilLen +
    κ .stepClose

private theorem stepCoreCosted_fst_legal (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (rew : Binary32) :
    available.allowed[(stepCoreCosted ops w state rawObs available rew).val.1] = true := by
  unfold stepCoreCosted stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  split
  · assumption
  · exact available.firstLegal_allowed

theorem r2a2CapStepCostedWith_within (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) (κ : CostsOf R2A2CapSite) :
    (r2a2CapStepCostedWith ops w state percept).Within κ
      (r2a2CapStepWork κ state.cfg w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
  rw [r2a2CapStepCostedWith_eq]
  unfold r2a2CapStepWork
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact CostedWith.op_within .scalarOp _ κ
    · apply bind_within'
      · unfold stepCoreCosted
        apply bind_within'
        · exact encodeObsCosted_within ops state.cfg percept.obs κ
        · apply bind_within'
          · exact forwardBankCosted_within ops state _ κ
          · apply bind_within'
            · exact evalQValuesCosted_within ops state _ _ κ
            · apply bind_within'
              · exact selectActionRawCosted_within ops state.cfg _ percept.available state.rng κ
              · apply bind_within'
                · exact CostedWith.ite_within (bound := 0)
                    (fun _ => CostedWith.pure_within _ κ)
                    (fun hNot =>
                      absurd (selectActionRawCosted_legal ops state.cfg _ percept.available state.rng) hNot)
                · exact stepCoreUpdateCosted_within ops w state _ _ _ _ _ _ _ _ κ
      · apply bind_within'
        · exact CostedWith.ite_within (bound := 0)
            (fun _ => CostedWith.pure_within _ κ)
            (fun hNot =>
              absurd (stepCoreCosted_fst_legal ops w state percept.obs percept.available _) hNot)
        · exact CostedWith.op_within .stepClose _ κ
  · omega

theorem r2a2CapStepCosted_within (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) (κ : CostsOf R2A2CapSite) :
    (r2a2CapStepCosted w state percept).Within κ
      (r2a2CapStepWork κ state.cfg w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
  rw [r2a2CapStepCosted_eq_with]
  exact r2a2CapStepCostedWith_within defaultR2A2CapOps w state percept κ

@[expose] def r2a2CapStepPolyBound (maxTokens maxScalars tokBuckets scalBuckets
    obsDim bankSize fanIn actCount : Nat) : Nat :=
  2 * maxTokens + 2 * maxScalars + max 1 tokBuckets + 2 * max 1 scalBuckets +
    8 * obsDim + 30 * bankSize + fanIn + 11 * actCount +
    4 * (bankSize * fanIn) + 2 * (actCount * obsDim) + 6 * (actCount * bankSize) +
    2 * (bankSize * bankSize) + 65

theorem r2a2CapStepWork_unit_poly (cfg : Config) (maxTokens maxScalars actCount : Nat) :
    r2a2CapStepWork (fun _ => 1) cfg maxTokens maxScalars actCount cfg.bankSize ≤
      r2a2CapStepPolyBound maxTokens maxScalars cfg.tokenBuckets cfg.scalarBuckets
        cfg.obsDim cfg.bankSize cfg.fanIn actCount := by
  have hHalf : 2 * (cfg.fanIn / 2) ≤ cfg.fanIn := Nat.mul_div_le cfg.fanIn 2
  have hBankHalf : 2 * (cfg.bankSize * (cfg.fanIn / 2)) ≤ cfg.bankSize * cfg.fanIn := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left cfg.bankSize hHalf
  have hCommBA : cfg.bankSize * actCount = actCount * cfg.bankSize :=
    Nat.mul_comm cfg.bankSize actCount
  unfold r2a2CapStepWork r2a2CapStepPolyBound encodeObsWork forwardBankWork evalQValuesWork
    selectActionRawWork firstLegalWork stepCoreUpdateWork learnFromPrevWork updateHeadBetasWork
    updateBlockBetasWork updateReadoutWeightsWork updateSparseBankWeightsWork
    updateUtilitiesWork applyGtReplacementWork findGtVictimWork replaceGtHeadWork
    replaceGtSparseWork median32Work foldNatWork Library.work Library.control Library.passes
  simp only [Nat.mul_add, Nat.one_mul, Nat.mul_one, hCommBA]
  have hBankHalf2 : cfg.bankSize * (cfg.fanIn / 2 * 2) ≤ cfg.bankSize * cfg.fanIn := by
    rw [Nat.mul_comm (cfg.fanIn / 2) 2]
    exact Nat.mul_le_mul_left cfg.bankSize hHalf
  have hHalf2 : cfg.fanIn / 2 * 2 ≤ cfg.fanIn := by
    rw [Nat.mul_comm]
    exact hHalf
  omega

@[expose] def r2a2CapWireStepUnitWorkBound (w : Acorn.Wire.WireInterface) : Nat :=
  2 * w.iface.maxTokens + 2 * w.iface.maxScalars + 523 * w.iface.maxActions.word.toNat + 14865

theorem r2a2CapStepPolyBound_forWire (w : Acorn.Wire.WireInterface) :
    let cfg := Config.forWire w
    r2a2CapStepPolyBound w.iface.maxTokens w.iface.maxScalars cfg.tokenBuckets cfg.scalarBuckets
      cfg.obsDim cfg.bankSize cfg.fanIn w.iface.maxActions.word.toNat =
      r2a2CapWireStepUnitWorkBound w := by
  unfold r2a2CapStepPolyBound r2a2CapWireStepUnitWorkBound Config.forWire
  dsimp only
  omega

@[expose] def ArrayAll {α : Type} (P : α → Prop) (arr : Array α) : Prop :=
  ∀ i (hi : i < arr.size), P (arr[i]'hi)

private theorem binary32_zero_finite : Binary32.zero.Finite := by decide

private theorem binary32_zero_nonnegFinite : NonnegFinite Binary32.zero :=
  ⟨by decide, by decide⟩

private theorem defaultLambdaV_nonnegFinite : NonnegFinite defaultLambdaV :=
  ⟨by decide, by decide⟩

private theorem defaultOneMinusLambdaV_nonnegFinite : NonnegFinite defaultOneMinusLambdaV :=
  ⟨by decide, by decide⟩

private theorem nonnegFinite_iff_lt_posInf (x : Binary32) :
    NonnegFinite x ↔ x.bits.toNat < 0x7f800000 := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  unfold NonnegFinite Binary32.Finite Binary32.Negative
  rw [hmag]
  omega

private theorem isFiniteBits32_iff_finite (x : Binary32) :
    isFiniteBits32 x.bits = true ↔ x.Finite := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
    change (x.bits.toNat >>> 23) &&& 255 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hmodDiv : (x.bits.toNat % 2 ^ 31) / 2 ^ 23 = (x.bits.toNat / 2 ^ 23) % 256 := by
    omega
  unfold isFiniteBits32 Binary32.Finite
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, hmag]
  change (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 ↔ x.bits.toNat % 2 ^ 31 < 0x7f800000
  omega

private theorem admit32_finite (x : Binary32) : (admit32 x).Finite := by
  unfold admit32 admitWord32
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    exact (isFiniteBits32_iff_finite x).mp h
  · rw [ite_eq_right h]
    exact binary32_zero_finite

private theorem admitOp_default_finite (x : Binary32) :
    (admitOp defaultR2A2CapOps x).Finite :=
  admit32_finite x

private theorem abs32_finite (x : Binary32) (hx : x.Finite) : (abs32 x).Finite := by
  have hMag : (abs32 x).magnitude = x.magnitude := by
    unfold abs32 Binary32.magnitude
    have hAnd : (x.bits &&& 0x7fffffff) &&& 0x7fffffff = x.bits &&& 0x7fffffff := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.toBitVec_and, BitVec.and_assoc]
    rw [hAnd]
  unfold Binary32.Finite at hx ⊢
  rwa [hMag]

private theorem abs32_not_negative (x : Binary32) : ¬ (abs32 x).Negative := by
  unfold abs32 Binary32.Negative
  rw [UInt32.toNat_and]
  have hlt : x.bits.toNat &&& (0x7fffffff : UInt32).toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

private theorem abs32_nonnegFinite (x : Binary32) (hx : x.Finite) : NonnegFinite (abs32 x) :=
  ⟨abs32_finite x hx, abs32_not_negative x⟩

private def UnpackedNonneg : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ _ _ => True
  | .infinity .positive => True
  | _ => False

private def UnpackedNonnegFin : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ e _ => (e + 127 + 23).toNat < 255
  | _ => False

private theorem roundWithAccuracy_pos_nonneg (spec : Float.Model.Format) (m : Nat) (e : Int)
    (acc : Float.Model.UnpackedFloat.Accuracy) :
    UnpackedNonneg (Float.Model.UnpackedFloat.roundWithAccuracy spec .positive m e acc) := by
  unfold Float.Model.UnpackedFloat.roundWithAccuracy
  dsimp only
  split <;> trivial

private theorem packComponents_pos_lt (ee : BitVec 8) (mm : BitVec 23) (hee : ee.toNat < 255) :
    (Float.Model.UnpackedFloat.packComponents Float.Model.Format.binary32 .positive ee mm).toNat <
      0x7f800000 := by
  change (0#1 ++ ee ++ mm).toNat < 0x7f800000
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hmm : mm.toNat < 2 ^ 23 := mm.isLt
  rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_or, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hmm]
  omega

private theorem pack_nonneg_le_posInf (u : Float.Model.UnpackedFloat) (hu : UnpackedNonneg u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat ≤ 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity s =>
    cases s with
    | negative => cases hu
    | positive => decide
  | zero s =>
    cases s with
    | negative => cases hu
    | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold Float.Model.UnpackedFloat.pack
      dsimp only
      split
      · decide
      · rename_i hNotOv
        split
        · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
              (e + ↑Float.Model.Format.binary32.exponentBias +
                ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
            change (e + 127 + 23).toNat % 256 < 255
            change ¬ 256 ≤ (e + 127 + 23).toNat + 1 at hNotOv
            omega
          exact Nat.le_of_lt (packComponents_pos_lt _ _ hee)
        · exact Nat.le_of_lt (packComponents_pos_lt _ _ (by decide))

private theorem unpack_of_le_posInf (b : BitVec 32) (hb : b.toNat ≤ 0x7f800000) :
    UnpackedNonneg (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]
    rfl
  unfold Float.Model.UnpackedFloat.unpack
  dsimp only
  rw [hSignPos]
  split
  · rename_i hExp
    have hExpNat : b.toNat / 2 ^ 23 % 256 = 255 := by
      have h := congrArg BitVec.toNat hExp
      change (b.toNat >>> 23) % 256 = 255 at h
      rwa [Nat.shiftRight_eq_div_pow] at h
    have hMant : Float.Model.UnpackedFloat.unpackMantissa (spec := Float.Model.Format.binary32) b = 0#23 := by
      apply BitVec.eq_of_toNat_eq
      change b.toNat % 2 ^ 23 = 0
      omega
    rw [ite_eq_left hMant]
    trivial
  · split
    · split <;> trivial
    · trivial

private theorem pack_nonnegFin_lt_posInf (u : Float.Model.UnpackedFloat) (hu : UnpackedNonnegFin u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat < 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity _ => cases hu
  | zero s =>
    cases s with
    | negative => cases hu
    | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold UnpackedNonnegFin at hu
      have hNotOv : ¬ 2 ^ Float.Model.Format.binary32.exponentBits ≤
          (e + ↑Float.Model.Format.binary32.exponentBias +
            ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 := by
        change ¬ 256 ≤ (e + 127 + 23).toNat + 1
        omega
      unfold Float.Model.UnpackedFloat.pack
      dsimp only
      rw [ite_eq_right hNotOv]
      split
      · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
            (e + ↑Float.Model.Format.binary32.exponentBias +
              ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
          change (e + 127 + 23).toNat % 256 < 255
          omega
        exact packComponents_pos_lt _ _ hee
      · exact packComponents_pos_lt _ _ (by decide)

private theorem unpack_of_lt_posInf (b : BitVec 32) (hb : b.toNat < 0x7f800000) :
    UnpackedNonnegFin (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]
    rfl
  have hExpLt : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat < 255 := by
    change (b.toNat >>> 23) % 256 < 255
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hExpNe : Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b ≠
      -1#Float.Model.Format.binary32.exponentBits := by
    intro hExp
    have h := congrArg BitVec.toNat hExp
    change (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 255 at h
    omega
  unfold Float.Model.UnpackedFloat.unpack
  dsimp only
  rw [hSignPos, ite_eq_right hExpNe]
  split
  · rename_i hExpZero
    split
    · trivial
    · unfold UnpackedNonnegFin
      have h0 : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 0 := by
        rw [hExpZero]; rfl
      change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
        (127 + 23) + 1 + 127 + 23).toNat < 255
      rw [h0]
      decide
  · unfold UnpackedNonnegFin
    change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
      (127 + 23) + 127 + 23).toNat < 255
    omega

private theorem unpacked_mul_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : UnpackedNonnegFin u₁) (h₂ : UnpackedNonnegFin u₂) :
    UnpackedNonneg (Float.Model.UnpackedFloat.mul Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity _ => cases h₁
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | finite s₂ _ _ _ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
  | finite s₁ m₁ e₁ hm₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | finite s₂ m₂ e₂ hm₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          exact roundWithAccuracy_pos_nonneg Float.Model.Format.binary32 (m₁ * m₂) (e₁ + e₂) .exact

private theorem decreaseExponent_fst_pos (m : Nat) (e target : Int) (hm : 0 < m) :
    0 < (Float.Model.UnpackedFloat.decreaseExponent m e target).1 := by
  unfold Float.Model.UnpackedFloat.decreaseExponent
  dsimp only
  rw [Nat.shiftLeft_eq]
  exact Nat.mul_pos hm (Nat.two_pow_pos _)

private theorem unpacked_add_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : UnpackedNonneg u₁) (h₂ : UnpackedNonneg u₂) :
    UnpackedNonneg (Float.Model.UnpackedFloat.add Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | zero s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | finite s₂ _ _ _ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | zero s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | finite s₂ _ _ _ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
  | finite s₁ m₁ e₁ hm₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | zero s₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive => trivial
      | finite s₂ m₂ e₂ hm₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          unfold Float.Model.UnpackedFloat.add
          dsimp only
          have hp1 := decreaseExponent_fst_pos m₁ e₁ (min e₁ e₂) hm₁
          have hp2 := decreaseExponent_fst_pos m₂ e₂ (min e₁ e₂) hm₂
          have hSumPos : 0 <
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1 := by
            simp only [Float.Model.UnpackedFloat.Sign.apply]
            omega
          have hCmp : compare
              (Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1) 0 = .gt :=
            Int.compare_eq_gt.mpr hSumPos
          unfold Float.Model.UnpackedFloat.normalize
          rw [hCmp]
          exact roundWithAccuracy_pos_nonneg Float.Model.Format.binary32 _ _ .exact

private theorem binary32_mul_le_posInf (a b : Binary32) (ha : NonnegFinite a) (hb : NonnegFinite b) :
    (a.mul b).bits.toNat ≤ 0x7f800000 := by
  have haLt : a.bits.toBitVec.toNat < 0x7f800000 := (nonnegFinite_iff_lt_posInf a).mp ha
  have hbLt : b.bits.toBitVec.toNat < 0x7f800000 := (nonnegFinite_iff_lt_posInf b).mp hb
  have hpA := pack_nonnegFin_lt_posInf _ (unpack_of_lt_posInf a.bits.toBitVec haLt)
  have hpB := pack_nonnegFin_lt_posInf _ (unpack_of_lt_posInf b.bits.toBitVec hbLt)
  exact pack_nonneg_le_posInf _
    (unpacked_mul_nonneg _ _ (unpack_of_lt_posInf _ hpA) (unpack_of_lt_posInf _ hpB))

private theorem binary32_add_le_posInf (a b : Binary32)
    (ha : a.bits.toNat ≤ 0x7f800000) (hb : b.bits.toNat ≤ 0x7f800000) :
    (a.add b).bits.toNat ≤ 0x7f800000 := by
  have hpA := pack_nonneg_le_posInf _ (unpack_of_le_posInf a.bits.toBitVec ha)
  have hpB := pack_nonneg_le_posInf _ (unpack_of_le_posInf b.bits.toBitVec hb)
  exact pack_nonneg_le_posInf _
    (unpacked_add_nonneg _ _ (unpack_of_le_posInf _ hpA) (unpack_of_le_posInf _ hpB))

private theorem admitOp_default_nonnegFinite_of_le_posInf (x : Binary32)
    (hx : x.bits.toNat ≤ 0x7f800000) :
    NonnegFinite (admitOp defaultR2A2CapOps x) := by
  unfold admitOp defaultR2A2CapOps admitWord32
  dsimp only
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    have hFin : x.Finite := (isFiniteBits32_iff_finite x).mp h
    have hNotNeg : ¬ x.Negative := by
      unfold Binary32.Negative
      omega
    exact ⟨hFin, hNotNeg⟩
  · rw [ite_eq_right h]
    exact binary32_zero_nonnegFinite

private theorem admitOp_default_nonnegFinite (x : Binary32) (hx : NonnegFinite x) :
    NonnegFinite (admitOp defaultR2A2CapOps x) :=
  admitOp_default_nonnegFinite_of_le_posInf x (Nat.le_of_lt ((nonnegFinite_iff_lt_posInf x).mp hx))

private theorem maxEmaUpdate_default_nonnegFinite (lv oneMinusLv vOld mag : Binary32)
    (hlv : NonnegFinite lv) (hom : NonnegFinite oneMinusLv) (hv : NonnegFinite vOld) :
    NonnegFinite (maxEmaUpdate defaultR2A2CapOps lv oneMinusLv vOld mag) := by
  have hm : NonnegFinite (abs32 (admitOp defaultR2A2CapOps mag)) :=
    abs32_nonnegFinite _ (admitOp_default_finite mag)
  have hvOld : NonnegFinite (admitOp defaultR2A2CapOps vOld) :=
    admitOp_default_nonnegFinite vOld hv
  have h1 : (oneMinusLv.mul (admitOp defaultR2A2CapOps vOld)).bits.toNat ≤ 0x7f800000 :=
    binary32_mul_le_posInf oneMinusLv _ hom hvOld
  have h2 : (lv.mul (abs32 (admitOp defaultR2A2CapOps mag))).bits.toNat ≤ 0x7f800000 :=
    binary32_mul_le_posInf lv _ hlv hm
  have hDec : NonnegFinite
      (admitOp defaultR2A2CapOps
        ((oneMinusLv.mul (admitOp defaultR2A2CapOps vOld)).add
          (lv.mul (abs32 (admitOp defaultR2A2CapOps mag))))) :=
    admitOp_default_nonnegFinite_of_le_posInf _ (binary32_add_le_posInf _ _ h1 h2)
  unfold maxEmaUpdate
  dsimp only
  split
  · exact hm
  · exact hDec

private theorem applyRewNorm_default_nonnegFinite (cfg : Config) (sigmaR rew : Binary32)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (hSig : NonnegFinite sigmaR) :
    NonnegFinite (applyRewNorm defaultR2A2CapOps cfg sigmaR rew).1 := by
  unfold applyRewNorm
  dsimp only
  split
  · exact hSig
  · exact maxEmaUpdate_default_nonnegFinite _ _ _ _ hlv hom hSig

private theorem computeDb_default_fst_nonnegFinite (cfg : Config) (td xi hi vOld : Binary32)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (hv : NonnegFinite vOld) :
    NonnegFinite (computeDb defaultR2A2CapOps cfg td xi hi vOld).1 := by
  unfold computeDb
  split
  · exact hv
  · exact maxEmaUpdate_default_nonnegFinite _ _ _ _ hlv hom hv

private theorem sparseUnitSteps_default_vSp_nonnegFinite (cfg : Config)
    (td wOut pPre qPre spLr vSpOld : Binary32) (u : Nat)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (hv : NonnegFinite vSpOld) :
    NonnegFinite (sparseUnitSteps defaultR2A2CapOps cfg td wOut pPre qPre spLr vSpOld u).2.2 := by
  unfold sparseUnitSteps
  cases unitKindOf u <;> exact maxEmaUpdate_default_nonnegFinite _ _ _ _ hlv hom hv

private theorem clampNonnegOp_default_finite (x : Binary32) :
    (clampNonnegOp defaultR2A2CapOps x).Finite := by
  unfold clampNonnegOp
  dsimp only
  split
  · exact binary32_zero_finite
  · exact admitOp_default_finite x

private theorem sparseUnitOp_default_finite (k : UnitKind) (p q : Binary32) :
    (sparseUnitOp defaultR2A2CapOps k p q).Finite := by
  unfold sparseUnitOp defaultR2A2CapOps sparseUnit32
  cases k <;> exact admit32_finite _

private def r2a2CapWeightRange : Interval32 where
  lower := defaultWeightBound.negate
  upper := defaultWeightBound
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

private def r2a2CapWeightDomain : Symmetric32 where
  range := r2a2CapWeightRange
  symmetric := rfl
  zeroLegal := by decide

private def r2a2CapGtAccrualRange : Interval32 where
  lower := .zero
  upper := Binary32.one
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

private theorem saturate_weight_finite (x : Binary32) :
    (x.saturate defaultWeightBound.negate defaultWeightBound).Finite :=
  (r2a2CapWeightRange.saturate_contains x).1

private theorem biasTransferOp_default_finite (w : Acorn.Wire.WireInterface)
    (wb fm wu : Binary32) :
    (biasTransferOp defaultR2A2CapOps (Config.forWire w) wb fm wu).Finite :=
  (r2a2CapWeightDomain.symmetric_project_contains _).1

@[expose] def r2a2CapBetaRangeOf : Block → Interval32
  | .linear => r2a2CapBetaLinRange
  | .nonlinear => r2a2CapBetaNlRange
  | .bias => r2a2CapBetaBiasRange

private theorem config_forWire_betaMaxOf_eq (w : Acorn.Wire.WireInterface) (b : Block) :
    (Config.forWire w).betaMaxOf b = (r2a2CapBetaRangeOf b).upper := by
  cases b with
  | linear =>
    simp only [Config.betaMaxOf, Config.forWire, r2a2CapBetaRangeOf, r2a2CapBetaLinRange]
    exact r2a2CapBetaMaxLin_eq.symm
  | nonlinear =>
    simp only [Config.betaMaxOf, Config.forWire, r2a2CapBetaRangeOf, r2a2CapBetaNlRange,
      r2a2CapBetaLinRange]
    have hEq : defaultEtaNl = defaultEtaLin := rfl
    rw [hEq]
    exact r2a2CapBetaMaxLin_eq.symm
  | bias =>
    simp only [Config.betaMaxOf, Config.forWire, r2a2CapBetaRangeOf, r2a2CapBetaBiasRange]
    exact r2a2CapBetaMaxBias_eq.symm

private theorem updateBetaOp_default_contains (w : Acorn.Wire.WireInterface) (b : Block)
    (β dβ : Binary32) :
    (r2a2CapBetaRangeOf b).Contains
      (updateBetaOp defaultR2A2CapOps (Config.forWire w) b β dβ) := by
  unfold updateBetaOp defaultR2A2CapOps updateBeta32
  dsimp only
  have hLo : (Config.forWire w).betaMin = (r2a2CapBetaRangeOf b).lower := by cases b <;> rfl
  have hHi : (Config.forWire w).betaMaxOf b = (r2a2CapBetaRangeOf b).upper :=
    config_forWire_betaMaxOf_eq w b
  rw [hLo, hHi]
  exact (r2a2CapBetaRangeOf b).saturate_contains _

private theorem arrayAll_empty {α : Type} {P : α → Prop} (n : Nat) :
    ArrayAll P (Array.mkEmpty n) := by
  intro i hi
  simp at hi

private theorem arrayAll_replicate {α : Type} {P : α → Prop} (n : Nat) (v : α) (hv : P v) :
    ArrayAll P (Array.replicate n v) := by
  intro i hi
  rw [Array.getElem_replicate]
  exact hv

private theorem arrayAll_push {α : Type} {P : α → Prop} {arr : Array α} {v : α}
    (hArr : ArrayAll P arr) (hv : P v) : ArrayAll P (arr.push v) := by
  intro i hi
  by_cases hOld : i < arr.size
  · rw [Array.getElem_push_lt hOld]
    exact hArr i hOld
  · have hEq : i = arr.size := by rw [Array.size_push] at hi; omega
    subst hEq
    simp only [Array.getElem_push_eq]
    exact hv

private theorem arrayAll_setB32 {P : Binary32 → Prop} {arr : Array Binary32}
    (hArr : ArrayAll P arr) (idx : Nat) {v : Binary32} (hv : P v) :
    ArrayAll P (setB32 arr idx v) := by
  intro i hi
  unfold setB32 at hi ⊢
  split at hi
  · rename_i hIdx
    simp only [hIdx, ↓reduceDIte]
    by_cases hEq : i = idx
    · subst hEq
      rw [Array.getElem_set_self]
      exact hv
    · have hiOld : i < arr.size := by rwa [Array.size_set] at hi
      rw [Array.getElem_set_ne hIdx hiOld (Ne.symm hEq)]
      exact hArr i hiOld
  · rename_i hNot
    simp only [hNot, ↓reduceDIte]
    exact hArr i hi

private theorem getB32_finite {arr : Array Binary32} (hArr : ArrayAll Binary32.Finite arr)
    (idx : Nat) : (getB32 arr idx).Finite := by
  unfold getB32
  split
  · rename_i h
    exact hArr idx h
  · exact binary32_zero_finite

private theorem getB32_nonnegFinite {arr : Array Binary32} (hArr : ArrayAll NonnegFinite arr)
    (idx : Nat) : NonnegFinite (getB32 arr idx) := by
  unfold getB32
  split
  · rename_i h
    exact hArr idx h
  · exact binary32_zero_nonnegFinite

private theorem xoshiro_next_nonzero {r : Acorn.Rng.Xoshiro256} (hr : r ≠ .zero) :
    r.next.2 ≠ .zero :=
  Acorn.Rng.advance_nonzero 1 r hr

private theorem smallInitWeight_props (r : Acorn.Rng.Xoshiro256) (hr : r ≠ .zero) :
    (smallInitWeight defaultR2A2CapOps r).1.Finite ∧
      (smallInitWeight defaultR2A2CapOps r).2 ≠ .zero :=
  ⟨admitOp_default_finite _, xoshiro_next_nonzero hr⟩

private theorem initRandomWeights_props (count : Nat) (r : Acorn.Rng.Xoshiro256) (hr : r ≠ .zero) :
    ArrayAll Binary32.Finite (initRandomWeights defaultR2A2CapOps count r).1 ∧
      (initRandomWeights defaultR2A2CapOps count r).2 ≠ .zero := by
  unfold initRandomWeights foldNat
  exact foldNatRec_preserves
    (fun p : Array Binary32 × Acorn.Rng.Xoshiro256 =>
      ArrayAll Binary32.Finite p.1 ∧ p.2 ≠ .zero)
    count 0 (Array.mkEmpty count, r) _ ⟨arrayAll_empty count, hr⟩
    fun acc _ ⟨hArr, hRng⟩ =>
      ⟨arrayAll_push hArr (smallInitWeight_props acc.2 hRng).1,
        (smallInitWeight_props acc.2 hRng).2⟩

private theorem selectActionRawCosted_rng_nonzero {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (rng : Acorn.Rng.Xoshiro256) (hr : rng ≠ .zero) :
    (selectActionRawCosted ops cfg qVals mask rng).val.2 ≠ .zero := by
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val]
  have h1 : rng.nextF64.2 ≠ .zero := xoshiro_next_nonzero hr
  have hPick : ∀ (items : Array (Fin w.iface.maxActions.word.toNat))
      (fb : Fin w.iface.maxActions.word.toNat),
      (pickFromArray items fb rng.nextF64.2).2 ≠ .zero := by
    intro items fb
    unfold pickFromArray
    dsimp only
    split <;> exact xoshiro_next_nonzero h1
  split
  · exact hPick _ _
  · exact hPick _ _

structure WellFormedState (w : Acorn.Wire.WireInterface) (s : AgentState w) : Prop where
  cfgEq : s.cfg = Config.forWire w
  rngNonzero : s.rng ≠ Acorn.Rng.Xoshiro256.zero
  gtAccrualFinite : s.gtAccrual.Finite
  sigmaRNonneg : NonnegFinite s.sigmaR
  valWSize : s.sparse.valW.size = (Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2)
  valWFinite : ArrayAll Binary32.Finite s.sparse.valW
  valBSize : s.sparse.valB.size = (Config.forWire w).bankSize
  valBFinite : ArrayAll Binary32.Finite s.sparse.valB
  gateWSize : s.sparse.gateW.size = (Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2)
  gateWFinite : ArrayAll Binary32.Finite s.sparse.gateW
  gateBSize : s.sparse.gateB.size = (Config.forWire w).bankSize
  gateBFinite : ArrayAll Binary32.Finite s.sparse.gateB
  vSpSize : s.sparse.vSp.size = (Config.forWire w).bankSize
  vSpNonneg : ArrayAll NonnegFinite s.sparse.vSp
  wLinSize : s.head.wLin.size = w.iface.maxActions.word.toNat * (Config.forWire w).obsDim
  wLinFinite : ArrayAll Binary32.Finite s.head.wLin
  betaLinSize : s.head.betaLin.size = w.iface.maxActions.word.toNat * (Config.forWire w).obsDim
  betaLinBounded : ArrayAll r2a2CapBetaLinRange.Contains s.head.betaLin
  hLinSize : s.head.hLin.size = w.iface.maxActions.word.toNat * (Config.forWire w).obsDim
  hLinFinite : ArrayAll Binary32.Finite s.head.hLin
  vLinSize : s.head.vLin.size = w.iface.maxActions.word.toNat * (Config.forWire w).obsDim
  vLinNonneg : ArrayAll NonnegFinite s.head.vLin
  wNlSize : s.head.wNl.size = w.iface.maxActions.word.toNat * (Config.forWire w).bankSize
  wNlFinite : ArrayAll Binary32.Finite s.head.wNl
  betaNlSize : s.head.betaNl.size = w.iface.maxActions.word.toNat * (Config.forWire w).bankSize
  betaNlBounded : ArrayAll r2a2CapBetaNlRange.Contains s.head.betaNl
  hNlSize : s.head.hNl.size = w.iface.maxActions.word.toNat * (Config.forWire w).bankSize
  hNlFinite : ArrayAll Binary32.Finite s.head.hNl
  vNlSize : s.head.vNl.size = w.iface.maxActions.word.toNat * (Config.forWire w).bankSize
  vNlNonneg : ArrayAll NonnegFinite s.head.vNl
  wBiasSize : s.head.wBias.size = w.iface.maxActions.word.toNat
  wBiasFinite : ArrayAll Binary32.Finite s.head.wBias
  betaBiasSize : s.head.betaBias.size = w.iface.maxActions.word.toNat
  betaBiasBounded : ArrayAll r2a2CapBetaBiasRange.Contains s.head.betaBias
  hBiasSize : s.head.hBias.size = w.iface.maxActions.word.toNat
  hBiasFinite : ArrayAll Binary32.Finite s.head.hBias
  vBiasSize : s.head.vBias.size = w.iface.maxActions.word.toNat
  vBiasNonneg : ArrayAll NonnegFinite s.head.vBias
  fMeanSize : s.stats.fMean.size = (Config.forWire w).bankSize
  fMeanFinite : ArrayAll Binary32.Finite s.stats.fMean
  fVarSize : s.stats.fVar.size = (Config.forWire w).bankSize
  fVarFinite : ArrayAll Binary32.Finite s.stats.fVar
  rankUtilSize : s.stats.rankUtil.size = (Config.forWire w).bankSize
  rankUtilFinite : ArrayAll Binary32.Finite s.stats.rankUtil
  unitAgeSize : s.stats.unitAge.size = (Config.forWire w).bankSize
  prevWf :
    match s.prev with
    | none => True
    | some pr =>
      pr.obs.size = (Config.forWire w).obsDim ∧
      ArrayAll Binary32.Finite pr.obs ∧
      pr.feats.size = (Config.forWire w).bankSize ∧
      ArrayAll Binary32.Finite pr.feats ∧
      pr.pPre.size = (Config.forWire w).bankSize ∧
      ArrayAll Binary32.Finite pr.pPre ∧
      pr.qPre.size = (Config.forWire w).bankSize ∧
      ArrayAll Binary32.Finite pr.qPre ∧
      pr.qVal.Finite

theorem r2a2CapWireInit_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    WellFormedState w (r2a2CapWireFactory.init w seed) := by
  rw [r2a2CapWireFactory_init_eq]
  have hR0 : Acorn.Rng.Xoshiro256.seed seed ≠ .zero := Acorn.Rng.seed_nonzero seed
  have hW1 := initRandomWeights_props ((Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2))
    (Acorn.Rng.Xoshiro256.seed seed) hR0
  have hW2 := initRandomWeights_props ((Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2))
    (initRandomWeights defaultR2A2CapOps
      ((Config.forWire w).bankSize * ((Config.forWire w).fanIn / 2))
      (Acorn.Rng.Xoshiro256.seed seed)).2 hW1.2
  refine
    { cfgEq := rfl
      rngNonzero := hW2.2
      gtAccrualFinite := binary32_zero_finite
      sigmaRNonneg := binary32_zero_nonnegFinite
      valWSize := initRandomWeights_size _ _ _
      valWFinite := hW1.1
      valBSize := Array.size_replicate
      valBFinite := arrayAll_replicate _ _ binary32_zero_finite
      gateWSize := initRandomWeights_size _ _ _
      gateWFinite := hW2.1
      gateBSize := Array.size_replicate
      gateBFinite := arrayAll_replicate _ _ binary32_zero_finite
      vSpSize := Array.size_replicate
      vSpNonneg := arrayAll_replicate _ _ binary32_zero_nonnegFinite
      wLinSize := Array.size_replicate
      wLinFinite := arrayAll_replicate _ _ binary32_zero_finite
      betaLinSize := Array.size_replicate
      betaLinBounded := arrayAll_replicate _ _ (updateBetaOp_default_contains w .linear _ _)
      hLinSize := Array.size_replicate
      hLinFinite := arrayAll_replicate _ _ binary32_zero_finite
      vLinSize := Array.size_replicate
      vLinNonneg := arrayAll_replicate _ _ binary32_zero_nonnegFinite
      wNlSize := Array.size_replicate
      wNlFinite := arrayAll_replicate _ _ binary32_zero_finite
      betaNlSize := Array.size_replicate
      betaNlBounded := arrayAll_replicate _ _ (updateBetaOp_default_contains w .nonlinear _ _)
      hNlSize := Array.size_replicate
      hNlFinite := arrayAll_replicate _ _ binary32_zero_finite
      vNlSize := Array.size_replicate
      vNlNonneg := arrayAll_replicate _ _ binary32_zero_nonnegFinite
      wBiasSize := Array.size_replicate
      wBiasFinite := arrayAll_replicate _ _ binary32_zero_finite
      betaBiasSize := Array.size_replicate
      betaBiasBounded := arrayAll_replicate _ _ (updateBetaOp_default_contains w .bias _ _)
      hBiasSize := Array.size_replicate
      hBiasFinite := arrayAll_replicate _ _ binary32_zero_finite
      vBiasSize := Array.size_replicate
      vBiasNonneg := arrayAll_replicate _ _ binary32_zero_nonnegFinite
      fMeanSize := Array.size_replicate
      fMeanFinite := arrayAll_replicate _ _ binary32_zero_finite
      fVarSize := Array.size_replicate
      fVarFinite := arrayAll_replicate _ _ binary32_zero_finite
      rankUtilSize := Array.size_replicate
      rankUtilFinite := arrayAll_replicate _ _ binary32_zero_finite
      unitAgeSize := Array.size_replicate
      prevWf := trivial }

theorem forwardBank_sizes {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs : Array Binary32) :
    let res := (forwardBankCosted ops state obs).val
    res.1.size = state.cfg.bankSize ∧ res.2.1.size = state.cfg.bankSize ∧
      res.2.2.size = state.cfg.bankSize := by
  unfold forwardBankCosted
  dsimp only
  simpa only [Nat.zero_add] using
    foldRowsRecCosted_indexed
      (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
        t.1.size = k ∧ t.2.1.size = k ∧ t.2.2.size = k)
      state.cfg.bankSize 0 state.cfg.fanInIndices
      (Array.mkEmpty state.cfg.bankSize, Array.mkEmpty state.cfg.bankSize,
        Array.mkEmpty state.cfg.bankSize)
      _
      ⟨rfl, rfl, rfl⟩
      (fun k a row ⟨h1, h2, h3⟩ => by
        simp only [costedBind_val, CostedWith.op_val, Array.size_push]
        exact ⟨by omega, by omega, by omega⟩)

private theorem encodeObs_finite {maxTokens maxScalars : Nat} (cfg : Config)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    ArrayAll Binary32.Finite (encodeObsCosted defaultR2A2CapOps cfg obs).val := by
  unfold encodeObsCosted
  simp only [costedBind_val]
  exact foldNatCosted_preserves (ArrayAll Binary32.Finite) cfg.obsDim _ _ (arrayAll_empty _)
    (fun acc _ hArr => by
      simp only [CostedWith.op_val]
      exact arrayAll_push hArr (admitOp_default_finite _))

private theorem forwardBank_finite {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (obs : Array Binary32)
    (hVB : ArrayAll Binary32.Finite state.sparse.valB)
    (hGB : ArrayAll Binary32.Finite state.sparse.gateB) :
    let res := (forwardBankCosted defaultR2A2CapOps state obs).val
    ArrayAll Binary32.Finite res.1 ∧ ArrayAll Binary32.Finite res.2.1 ∧
      ArrayAll Binary32.Finite res.2.2 := by
  unfold forwardBankCosted
  dsimp only
  refine foldRowsRecCosted_preserves
    (fun t : Array Binary32 × Array Binary32 × Array Binary32 =>
      ArrayAll Binary32.Finite t.1 ∧ ArrayAll Binary32.Finite t.2.1 ∧
        ArrayAll Binary32.Finite t.2.2)
    state.cfg.bankSize 0 state.cfg.fanInIndices _ _
    ⟨arrayAll_empty state.cfg.bankSize, arrayAll_empty state.cfg.bankSize,
      arrayAll_empty state.cfg.bankSize⟩
    fun acc u row ⟨h1, h2, h3⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      let pRes := foldFanInHalfRecCosted state.cfg.obsDim u 0 (state.cfg.fanIn / 2) 0 row
        (getB32 state.sparse.valB u) fun s k idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps
              (s.add ((getB32 state.sparse.valW (u * (state.cfg.fanIn / 2) + k)).mul
                (getB32 obs idx))))
      have hP : pRes.val.1.Finite :=
        foldFanInHalfRecCosted_preserves Binary32.Finite _ _ _ _ _ _ _ _
          (getB32_finite hVB u)
          (fun _ _ _ _ => by simp only [CostedWith.op_val]; exact admitOp_default_finite _)
      have hQ : (foldFanInHalfRecCosted state.cfg.obsDim u (state.cfg.fanIn / 2)
          (state.cfg.fanIn / 2) 0 pRes.val.2 (getB32 state.sparse.gateB u) fun s k idx =>
            CostedWith.op .sparseForward
              (admitOp defaultR2A2CapOps
                (s.add ((getB32 state.sparse.gateW (u * (state.cfg.fanIn / 2) + k)).mul
                  (getB32 obs idx))))).val.1.Finite :=
        foldFanInHalfRecCosted_preserves Binary32.Finite _ _ _ _ _ _ _ _
          (getB32_finite hGB u)
          (fun _ _ _ _ => by simp only [CostedWith.op_val]; exact admitOp_default_finite _)
      exact ⟨arrayAll_push h1 (sparseUnitOp_default_finite _ _ _),
        arrayAll_push h2 hP, arrayAll_push h3 hQ⟩

private theorem evalQValues_finite {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (obs feats : Array Binary32) (hWB : ArrayAll Binary32.Finite state.head.wBias) :
    ArrayAll Binary32.Finite (evalQValuesCosted defaultR2A2CapOps state obs feats).val := by
  unfold evalQValuesCosted
  dsimp only
  refine foldNatCosted_preserves (ArrayAll Binary32.Finite) w.iface.maxActions.word.toNat _ _
    (arrayAll_empty _) fun out a hOut => by
      simp only [costedBind_val, CostedWith.op_val]
      have hQ1 : (foldNatCosted state.cfg.obsDim (getB32 state.head.wBias a) fun s i =>
          let wi := getB32 state.head.wLin (a * state.cfg.obsDim + i)
          CostedWith.op .readoutDot
            (if wi == .zero then s
             else admitOp defaultR2A2CapOps (s.add (wi.mul (getB32 obs i))))).val.Finite :=
        foldNatCosted_preserves Binary32.Finite state.cfg.obsDim _ _ (getB32_finite hWB a)
          fun s _ hs => by
            simp only [CostedWith.op_val]
            split
            · exact hs
            · exact admitOp_default_finite _
      have hQ2 : (foldNatCosted state.cfg.bankSize _ fun s u =>
          let wu := getB32 state.head.wNl (a * state.cfg.bankSize + u)
          CostedWith.op .readoutDot
            (if wu == .zero then s
             else admitOp defaultR2A2CapOps (s.add (wu.mul (getB32 feats u))))).val.Finite :=
        foldNatCosted_preserves Binary32.Finite state.cfg.bankSize _ _ hQ1
          fun s _ hs => by
            simp only [CostedWith.op_val]
            split
            · exact hs
            · exact admitOp_default_finite _
      exact arrayAll_push hOut hQ2

private theorem updateBlockBetas_props (w : Acorn.Wire.WireInterface) (block : Block)
    (count base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (hB : ArrayAll (r2a2CapBetaRangeOf block).Contains betas)
    (hV : ArrayAll NonnegFinite vs) :
    let r := (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) block count base td xs
      betas hs vs).val
    r.1.size = betas.size ∧ r.2.1.size = betas.size ∧
      ArrayAll (r2a2CapBetaRangeOf block).Contains r.2.1 ∧
      r.2.2.2.size = vs.size ∧ ArrayAll NonnegFinite r.2.2.2 := by
  unfold updateBlockBetasCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val]
  have h1 :
      let p1 := (foldNatCosted count (betas, .zero, vs) fun (bArr, acc, vArr) i =>
        let idx := base + i
        let xi := getB32 xs i
        let (vNew, dB) := computeDb defaultR2A2CapOps (Config.forWire w) td xi
          (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp defaultR2A2CapOps (Config.forWire w) block (getB32 bArr idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term),
            setB32 vArr idx vNew)).val
      p1.1.size = betas.size ∧ ArrayAll (r2a2CapBetaRangeOf block).Contains p1.1 ∧
        p1.2.2.size = vs.size ∧ ArrayAll NonnegFinite p1.2.2 :=
    foldNatCosted_preserves
      (fun p : Array Binary32 × Binary32 × Array Binary32 =>
        p.1.size = betas.size ∧ ArrayAll (r2a2CapBetaRangeOf block).Contains p.1 ∧
          p.2.2.size = vs.size ∧ ArrayAll NonnegFinite p.2.2)
      count _ _ ⟨rfl, hB, rfl, hV⟩ fun ⟨bArr, acc, vArr⟩ k ⟨hSz, hAll, hVSz, hVAll⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans hSz,
          arrayAll_setB32 hAll _ (updateBetaOp_default_contains w block _ _),
          (setB32_size _ _ _).trans hVSz,
          arrayAll_setB32 hVAll _
            (computeDb_default_fst_nonnegFinite (Config.forWire w) _ _ _ _
              defaultLambdaV_nonnegFinite defaultOneMinusLambdaV_nonnegFinite
              (getB32_nonnegFinite hVAll _))⟩
  split
  · have h2 := foldNatCosted_preserves
      (fun b : Array Binary32 =>
        b.size = betas.size ∧ ArrayAll (r2a2CapBetaRangeOf block).Contains b)
      count
      (foldNatCosted count (betas, .zero, vs) fun (bArr, acc, vArr) i =>
        let idx := base + i
        let xi := getB32 xs i
        let (vNew, dB) := computeDb defaultR2A2CapOps (Config.forWire w) td xi
          (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp defaultR2A2CapOps (Config.forWire w) block (getB32 bArr idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term),
            setB32 vArr idx vNew)).val.1
      (fun bArr i =>
        let idx := base + i
        let next :=
          if abs32 (getB32 xs i) != .zero then
            setB32 bArr idx (updateBetaOp defaultR2A2CapOps (Config.forWire w) block
              (getB32 bArr idx) (admitOp defaultR2A2CapOps (Portable.ln
                (admitOp defaultR2A2CapOps ((Config.forWire w).etaOf block |>.div
                  (foldNatCosted count (betas, .zero, vs) fun (bArr, acc, vArr) i =>
                    let idx := base + i
                    let xi := getB32 xs i
                    let (vNew, dB) := computeDb defaultR2A2CapOps (Config.forWire w) td xi
                      (getB32 hs idx) (getB32 vArr idx)
                    let bNew := updateBetaOp defaultR2A2CapOps (Config.forWire w) block
                      (getB32 bArr idx) dB
                    let term := admitOp defaultR2A2CapOps
                      ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
                    CostedWith.op .metaBeta
                      (setB32 bArr idx bNew, admitOp defaultR2A2CapOps (acc.add term),
                        setB32 vArr idx vNew)).val.2.1)))))
          else bArr
        CostedWith.op .metaBeta next)
      ⟨h1.1, h1.2.1⟩ fun a k ⟨hSz, hAll⟩ => by
        simp only [CostedWith.op_val]
        split
        · exact ⟨(setB32_size _ _ _).trans hSz,
            arrayAll_setB32 hAll _ (updateBetaOp_default_contains w block _ _)⟩
        · exact ⟨hSz, hAll⟩
    exact ⟨h1.1, h2.1, h2.2, h1.2.2.1, h1.2.2.2⟩
  · exact ⟨h1.1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩

private theorem updateWeightSlice_props (td scale : Binary32)
    (count base : Nat) (xs ws betas hs : Array Binary32)
    (hW : ArrayAll Binary32.Finite ws) (hH : ArrayAll Binary32.Finite hs) :
    let r := (updateWeightSliceCosted defaultR2A2CapOps defaultWeightBound.negate defaultWeightBound
      td scale count base xs ws betas hs).val
    r.1.size = ws.size ∧ ArrayAll Binary32.Finite r.1 ∧
      r.2.size = hs.size ∧ ArrayAll Binary32.Finite r.2 := by
  unfold updateWeightSliceCosted
  exact foldNatCosted_preserves
    (fun p : Array Binary32 × Array Binary32 =>
      p.1.size = ws.size ∧ ArrayAll Binary32.Finite p.1 ∧
      p.2.size = hs.size ∧ ArrayAll Binary32.Finite p.2)
    count (ws, hs) _ ⟨rfl, hW, rfl, hH⟩
    fun ⟨wArr, hArr⟩ k ⟨h1, h2, h3, h4⟩ => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h1, arrayAll_setB32 h2 _ (saturate_weight_finite _),
        (setB32_size _ _ _).trans h3, arrayAll_setB32 h4 _ (saturate_weight_finite _)⟩

private theorem updateSparseBankWeights_props {w : Acorn.Wire.WireInterface}
    (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hVW : ArrayAll Binary32.Finite sp.valW) (hVB : ArrayAll Binary32.Finite sp.valB)
    (hGW : ArrayAll Binary32.Finite sp.gateW) (hGB : ArrayAll Binary32.Finite sp.gateB)
    (hVS : ArrayAll NonnegFinite sp.vSp) :
    let s := (updateSparseBankWeightsCosted defaultR2A2CapOps (Config.forWire w) sp oldWNl pr td).val
    s.valW.size = sp.valW.size ∧ ArrayAll Binary32.Finite s.valW ∧
    s.valB.size = sp.valB.size ∧ ArrayAll Binary32.Finite s.valB ∧
    s.gateW.size = sp.gateW.size ∧ ArrayAll Binary32.Finite s.gateW ∧
    s.gateB.size = sp.gateB.size ∧ ArrayAll Binary32.Finite s.gateB ∧
    s.vSp.size = sp.vSp.size ∧ ArrayAll NonnegFinite s.vSp := by
  unfold updateSparseBankWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine foldRowsRecCosted_preserves
    (fun cur : SparseParams =>
      cur.valW.size = sp.valW.size ∧ ArrayAll Binary32.Finite cur.valW ∧
      cur.valB.size = sp.valB.size ∧ ArrayAll Binary32.Finite cur.valB ∧
      cur.gateW.size = sp.gateW.size ∧ ArrayAll Binary32.Finite cur.gateW ∧
      cur.gateB.size = sp.gateB.size ∧ ArrayAll Binary32.Finite cur.gateB ∧
      cur.vSp.size = sp.vSp.size ∧ ArrayAll NonnegFinite cur.vSp)
    (Config.forWire w).bankSize 0 (Config.forWire w).fanInIndices sp _
    ⟨rfl, hVW, rfl, hVB, rfl, hGW, rfl, hGB, rfl, hVS⟩
    fun cur u row ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      let steps := sparseUnitSteps defaultR2A2CapOps (Config.forWire w) td
        (getB32 oldWNl (pr.action.val * (Config.forWire w).bankSize + u))
        (getB32 pr.pPre u) (getB32 pr.qPre u)
        (admitOp defaultR2A2CapOps ((Config.forWire w).etaSparse.div
          (Binary32.ofUInt64 (max 1 (Config.forWire w).fanIn).toUInt64)))
        (getB32 cur.vSp u) u
      have hVW1 :
          let pRes := foldFanInHalfRecCosted (Config.forWire w).obsDim u 0
            ((Config.forWire w).fanIn / 2) 0 row cur.valW
            (fun vAcc k idxP =>
              let vNew := ((getB32 vAcc (u * ((Config.forWire w).fanIn / 2) + k)).add
                (steps.1.mul (getB32 pr.obs idxP))).saturate
                (Config.forWire w).weightBound.negate (Config.forWire w).weightBound
              CostedWith.op .sparseBackprop (setB32 vAcc (u * ((Config.forWire w).fanIn / 2) + k) vNew))
          pRes.val.1.size = sp.valW.size ∧ ArrayAll Binary32.Finite pRes.val.1 := by
        exact foldFanInHalfRecCosted_preserves
          (fun arr : Array Binary32 => arr.size = sp.valW.size ∧ ArrayAll Binary32.Finite arr)
          (Config.forWire w).obsDim u 0 ((Config.forWire w).fanIn / 2) 0 row cur.valW _
          ⟨h1, h2⟩
          fun vAcc k idxP ⟨hp1, hp2⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans hp1, arrayAll_setB32 hp2 _ (saturate_weight_finite _)⟩
      have hGW1 :
          let pRes := foldFanInHalfRecCosted (Config.forWire w).obsDim u 0
            ((Config.forWire w).fanIn / 2) 0 row cur.valW
            (fun vAcc k idxP =>
              let vNew := ((getB32 vAcc (u * ((Config.forWire w).fanIn / 2) + k)).add
                (steps.1.mul (getB32 pr.obs idxP))).saturate
                (Config.forWire w).weightBound.negate (Config.forWire w).weightBound
              CostedWith.op .sparseBackprop (setB32 vAcc (u * ((Config.forWire w).fanIn / 2) + k) vNew))
          let gRes := foldFanInHalfRecCosted (Config.forWire w).obsDim u ((Config.forWire w).fanIn / 2)
            ((Config.forWire w).fanIn / 2) 0 pRes.val.2 cur.gateW
            (fun gAcc k idxQ =>
              let gNew := ((getB32 gAcc (u * ((Config.forWire w).fanIn / 2) + k)).add
                (steps.2.1.mul (getB32 pr.obs idxQ))).saturate
                (Config.forWire w).weightBound.negate (Config.forWire w).weightBound
              CostedWith.op .sparseBackprop (setB32 gAcc (u * ((Config.forWire w).fanIn / 2) + k) gNew))
          gRes.val.1.size = sp.gateW.size ∧ ArrayAll Binary32.Finite gRes.val.1 := by
        exact foldFanInHalfRecCosted_preserves
          (fun arr : Array Binary32 => arr.size = sp.gateW.size ∧ ArrayAll Binary32.Finite arr)
          (Config.forWire w).obsDim u ((Config.forWire w).fanIn / 2)
          ((Config.forWire w).fanIn / 2) 0 _ cur.gateW _
          ⟨h5, h6⟩
          fun gAcc k idxQ ⟨hp3, hp4⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans hp3, arrayAll_setB32 hp4 _ (saturate_weight_finite _)⟩
      exact ⟨hVW1.1, hVW1.2,
        (setB32_size _ _ _).trans h3, arrayAll_setB32 h4 _ (saturate_weight_finite _),
        hGW1.1, hGW1.2,
        (setB32_size _ _ _).trans h7, arrayAll_setB32 h8 _ (saturate_weight_finite _),
        (setB32_size _ _ _).trans h9,
        arrayAll_setB32 h10 _
          (sparseUnitSteps_default_vSp_nonnegFinite (Config.forWire w) _ _ _ _ _ _ _
            defaultLambdaV_nonnegFinite defaultOneMinusLambdaV_nonnegFinite
            (getB32_nonnegFinite h10 _))⟩

private theorem learnFromPrev_wellFormed (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32)
    (hWf : WellFormedState w state) :
    WellFormedState w (learnFromPrevCosted defaultR2A2CapOps state pr rew qAct).val := by
  rcases state with ⟨cfg, rng, sc, gt, sig, sp, hd, st, pr0⟩
  have hCfg : cfg = Config.forWire w := hWf.cfgEq
  subst hCfg
  unfold learnFromPrevCosted updateHeadBetasCosted updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]
  let td := (rew.add (((Config.forWire w).gamma.mul qAct).sub pr.qVal)).project ⟨0x43800000⟩
  have hBL := updateBlockBetas_props w .linear (Config.forWire w).obsDim
    (pr.action.val * (Config.forWire w).obsDim) td pr.obs hd.betaLin hd.hLin hd.vLin
    hWf.betaLinBounded hWf.vLinNonneg
  have hBN := updateBlockBetas_props w .nonlinear (Config.forWire w).bankSize
    (pr.action.val * (Config.forWire w).bankSize) td pr.feats hd.betaNl hd.hNl hd.vNl
    hWf.betaNlBounded hWf.vNlNonneg
  have hWL := updateWeightSlice_props td
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear (Config.forWire w).obsDim
      (pr.action.val * (Config.forWire w).obsDim) td pr.obs hd.betaLin hd.hLin hd.vLin).val.2.2.1
    (Config.forWire w).obsDim (pr.action.val * (Config.forWire w).obsDim) pr.obs hd.wLin
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .linear (Config.forWire w).obsDim
      (pr.action.val * (Config.forWire w).obsDim) td pr.obs hd.betaLin hd.hLin hd.vLin).val.1
    hd.hLin hWf.wLinFinite hWf.hLinFinite
  have hWN := updateWeightSlice_props td
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear (Config.forWire w).bankSize
      (pr.action.val * (Config.forWire w).bankSize) td pr.feats hd.betaNl hd.hNl hd.vNl).val.2.2.1
    (Config.forWire w).bankSize (pr.action.val * (Config.forWire w).bankSize) pr.feats hd.wNl
    (updateBlockBetasCosted defaultR2A2CapOps (Config.forWire w) .nonlinear (Config.forWire w).bankSize
      (pr.action.val * (Config.forWire w).bankSize) td pr.feats hd.betaNl hd.hNl hd.vNl).val.1
    hd.hNl hWf.wNlFinite hWf.hNlFinite
  have hSp := updateSparseBankWeights_props sp hd.wNl pr td
    hWf.valWFinite hWf.valBFinite hWf.gateWFinite hWf.gateBFinite hWf.vSpNonneg
  refine
    { cfgEq := rfl
      rngNonzero := hWf.rngNonzero
      gtAccrualFinite := hWf.gtAccrualFinite
      sigmaRNonneg := hWf.sigmaRNonneg
      valWSize := hSp.1.trans hWf.valWSize
      valWFinite := hSp.2.1
      valBSize := hSp.2.2.1.trans hWf.valBSize
      valBFinite := hSp.2.2.2.1
      gateWSize := hSp.2.2.2.2.1.trans hWf.gateWSize
      gateWFinite := hSp.2.2.2.2.2.1
      gateBSize := hSp.2.2.2.2.2.2.1.trans hWf.gateBSize
      gateBFinite := hSp.2.2.2.2.2.2.2.1
      vSpSize := hSp.2.2.2.2.2.2.2.2.1.trans hWf.vSpSize
      vSpNonneg := hSp.2.2.2.2.2.2.2.2.2
      wLinSize := hWL.1.trans hWf.wLinSize
      wLinFinite := hWL.2.1
      betaLinSize := hBL.2.1.trans hWf.betaLinSize
      betaLinBounded := hBL.2.2.1
      hLinSize := hWL.2.2.1.trans hWf.hLinSize
      hLinFinite := hWL.2.2.2
      vLinSize := hBL.2.2.2.1.trans hWf.vLinSize
      vLinNonneg := hBL.2.2.2.2
      wNlSize := hWN.1.trans hWf.wNlSize
      wNlFinite := hWN.2.1
      betaNlSize := hBN.2.1.trans hWf.betaNlSize
      betaNlBounded := hBN.2.2.1
      hNlSize := hWN.2.2.1.trans hWf.hNlSize
      hNlFinite := hWN.2.2.2
      vNlSize := hBN.2.2.2.1.trans hWf.vNlSize
      vNlNonneg := hBN.2.2.2.2
      wBiasSize := (setB32_size _ _ _).trans hWf.wBiasSize
      wBiasFinite := arrayAll_setB32 hWf.wBiasFinite _ (saturate_weight_finite _)
      betaBiasSize := (setB32_size _ _ _).trans hWf.betaBiasSize
      betaBiasBounded := arrayAll_setB32 hWf.betaBiasBounded _ (by
        split
        · exact updateBetaOp_default_contains w .bias _ _
        · exact updateBetaOp_default_contains w .bias _ _)
      hBiasSize := (setB32_size _ _ _).trans hWf.hBiasSize
      hBiasFinite := arrayAll_setB32 hWf.hBiasFinite _ (saturate_weight_finite _)
      vBiasSize := (setB32_size _ _ _).trans hWf.vBiasSize
      vBiasNonneg := arrayAll_setB32 hWf.vBiasNonneg _
        (computeDb_default_fst_nonnegFinite (Config.forWire w) _ _ _ _
          defaultLambdaV_nonnegFinite defaultOneMinusLambdaV_nonnegFinite
          (getB32_nonnegFinite hWf.vBiasNonneg _))
      fMeanSize := hWf.fMeanSize
      fMeanFinite := hWf.fMeanFinite
      fVarSize := hWf.fVarSize
      fVarFinite := hWf.fVarFinite
      rankUtilSize := hWf.rankUtilSize
      rankUtilFinite := hWf.rankUtilFinite
      unitAgeSize := hWf.unitAgeSize
      prevWf := hWf.prevWf }

private theorem updateUtilities_wellFormed (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (feats : Array Binary32) (hWf : WellFormedState w state) :
    WellFormedState w (updateUtilitiesCosted defaultR2A2CapOps state feats).val := by
  rcases state with ⟨cfg, rng, sc, gt, sig, sp, hd, st, pr0⟩
  have hCfg : cfg = Config.forWire w := hWf.cfgEq
  subst hCfg
  unfold updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]
  suffices hGoal : ∀ t : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat,
      (t.1.size = (Config.forWire w).bankSize ∧ ArrayAll Binary32.Finite t.1 ∧
        t.2.1.size = (Config.forWire w).bankSize ∧ ArrayAll Binary32.Finite t.2.1 ∧
        t.2.2.1.size = (Config.forWire w).bankSize ∧ ArrayAll Binary32.Finite t.2.2.1 ∧
        t.2.2.2.size = (Config.forWire w).bankSize) →
      WellFormedState w
        { cfg := Config.forWire w, rng := rng, stepCount := sc, gtAccrual := gt, sigmaR := sig,
          sparse := sp, head := hd,
          stats := { fMean := t.1, fVar := t.2.1, rankUtil := t.2.2.1, unitAge := t.2.2.2 },
          prev := pr0 } by
    apply hGoal
    exact foldNatCosted_preserves
      (fun t : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
        t.1.size = (Config.forWire w).bankSize ∧ ArrayAll Binary32.Finite t.1 ∧
        t.2.1.size = (Config.forWire w).bankSize ∧ ArrayAll Binary32.Finite t.2.1 ∧
        t.2.2.1.size = (Config.forWire w).bankSize ∧ ArrayAll Binary32.Finite t.2.2.1 ∧
        t.2.2.2.size = (Config.forWire w).bankSize)
      (Config.forWire w).bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge) _
      ⟨hWf.fMeanSize, hWf.fMeanFinite, hWf.fVarSize, hWf.fVarFinite,
        hWf.rankUtilSize, hWf.rankUtilFinite, hWf.unitAgeSize⟩
      fun ⟨fmArr, fvArr, ruArr, ageArr⟩ k ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
        simp only [costedBind_val, CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans h1, arrayAll_setB32 h2 _ (admitOp_default_finite _),
          (setB32_size _ _ _).trans h3, arrayAll_setB32 h4 _ (clampNonnegOp_default_finite _),
          (setB32_size _ _ _).trans h5, arrayAll_setB32 h6 _ (admitOp_default_finite _),
          (setNat_size _ _ _).trans h7⟩
  intro t hFold
  exact
    { hWf with
      fMeanSize := hFold.1
      fMeanFinite := hFold.2.1
      fVarSize := hFold.2.2.1
      fVarFinite := hFold.2.2.2.1
      rankUtilSize := hFold.2.2.2.2.1
      rankUtilFinite := hFold.2.2.2.2.2.1
      unitAgeSize := hFold.2.2.2.2.2.2 }

private theorem replaceGtHead_props (w : Acorn.Wire.WireInterface) (actCount u : Nat)
    (fm : Binary32) (hd : ReadoutParams)
    (hWN : ArrayAll Binary32.Finite hd.wNl)
    (hBN : ArrayAll r2a2CapBetaNlRange.Contains hd.betaNl)
    (hHN : ArrayAll Binary32.Finite hd.hNl)
    (hVN : ArrayAll NonnegFinite hd.vNl)
    (hWB : ArrayAll Binary32.Finite hd.wBias) :
    let h := (replaceGtHeadCosted defaultR2A2CapOps (Config.forWire w) actCount u fm hd).val
    h.wLin = hd.wLin ∧ h.betaLin = hd.betaLin ∧ h.hLin = hd.hLin ∧ h.vLin = hd.vLin ∧
    h.wNl.size = hd.wNl.size ∧ ArrayAll Binary32.Finite h.wNl ∧
    h.betaNl.size = hd.betaNl.size ∧ ArrayAll r2a2CapBetaNlRange.Contains h.betaNl ∧
    h.hNl.size = hd.hNl.size ∧ ArrayAll Binary32.Finite h.hNl ∧
    h.vNl.size = hd.vNl.size ∧ ArrayAll NonnegFinite h.vNl ∧
    h.wBias.size = hd.wBias.size ∧ ArrayAll Binary32.Finite h.wBias ∧
    h.betaBias = hd.betaBias ∧ h.hBias = hd.hBias ∧ h.vBias = hd.vBias := by
  unfold replaceGtHeadCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact foldNatCosted_preserves
    (fun cur : ReadoutParams =>
      cur.wLin = hd.wLin ∧ cur.betaLin = hd.betaLin ∧ cur.hLin = hd.hLin ∧ cur.vLin = hd.vLin ∧
      cur.wNl.size = hd.wNl.size ∧ ArrayAll Binary32.Finite cur.wNl ∧
      cur.betaNl.size = hd.betaNl.size ∧ ArrayAll r2a2CapBetaNlRange.Contains cur.betaNl ∧
      cur.hNl.size = hd.hNl.size ∧ ArrayAll Binary32.Finite cur.hNl ∧
      cur.vNl.size = hd.vNl.size ∧ ArrayAll NonnegFinite cur.vNl ∧
      cur.wBias.size = hd.wBias.size ∧ ArrayAll Binary32.Finite cur.wBias ∧
      cur.betaBias = hd.betaBias ∧ cur.hBias = hd.hBias ∧ cur.vBias = hd.vBias)
    actCount _ _
      ⟨rfl, rfl, rfl, rfl, rfl, hWN, rfl, hBN, rfl, hHN, rfl, hVN, rfl, hWB, rfl, rfl, rfl⟩
    fun cur a ⟨h1, h2, h3, h3v, h4, h5, h6, h7, h8, h9, h9a, h9b, h10, h11, h12, h13, h14⟩ => by
      simp only [CostedWith.op_val]
      exact ⟨h1, h2, h3, h3v,
        (setB32_size _ _ _).trans h4, arrayAll_setB32 h5 _ binary32_zero_finite,
        (setB32_size _ _ _).trans h6, arrayAll_setB32 h7 _ (updateBetaOp_default_contains w .nonlinear _ _),
        (setB32_size _ _ _).trans h8, arrayAll_setB32 h9 _ binary32_zero_finite,
        (setB32_size _ _ _).trans h9a, arrayAll_setB32 h9b _ binary32_zero_nonnegFinite,
        (setB32_size _ _ _).trans h10, arrayAll_setB32 h11 _ (biasTransferOp_default_finite w _ _ _),
        h12, h13, h14⟩

private theorem replaceGtSparse_props (cfg : Config) (u : Nat)
    (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256)
    (hVW : ArrayAll Binary32.Finite sp.valW) (hVB : ArrayAll Binary32.Finite sp.valB)
    (hGW : ArrayAll Binary32.Finite sp.gateW) (hGB : ArrayAll Binary32.Finite sp.gateB)
    (hVS : ArrayAll NonnegFinite sp.vSp)
    (hRng : rng ≠ .zero) :
    let res := (replaceGtSparseCosted defaultR2A2CapOps cfg u sp rng).val
    res.1.valW.size = sp.valW.size ∧ ArrayAll Binary32.Finite res.1.valW ∧
    res.1.valB.size = sp.valB.size ∧ ArrayAll Binary32.Finite res.1.valB ∧
    res.1.gateW.size = sp.gateW.size ∧ ArrayAll Binary32.Finite res.1.gateW ∧
    res.1.gateB.size = sp.gateB.size ∧ ArrayAll Binary32.Finite res.1.gateB ∧
    res.1.vSp.size = sp.vSp.size ∧ ArrayAll NonnegFinite res.1.vSp ∧
    res.2 ≠ .zero := by
  unfold replaceGtSparseCosted
  simp only [costedBind_val, CostedWith.op_val]
  suffices hGoal : ∀ t : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256,
      (t.1.size = sp.valW.size ∧ ArrayAll Binary32.Finite t.1 ∧
        t.2.1.size = sp.gateW.size ∧ ArrayAll Binary32.Finite t.2.1 ∧
        t.2.2 ≠ .zero) →
      t.1.size = sp.valW.size ∧ ArrayAll Binary32.Finite t.1 ∧
      (setB32 sp.valB u .zero).size = sp.valB.size ∧ ArrayAll Binary32.Finite (setB32 sp.valB u .zero) ∧
      t.2.1.size = sp.gateW.size ∧ ArrayAll Binary32.Finite t.2.1 ∧
      (setB32 sp.gateB u .zero).size = sp.gateB.size ∧ ArrayAll Binary32.Finite (setB32 sp.gateB u .zero) ∧
      (setB32 sp.vSp u .zero).size = sp.vSp.size ∧
      ArrayAll NonnegFinite (setB32 sp.vSp u .zero) ∧
      t.2.2 ≠ .zero by
    apply hGoal
    exact foldNatCosted_preserves
      (fun t : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256 =>
        t.1.size = sp.valW.size ∧ ArrayAll Binary32.Finite t.1 ∧
        t.2.1.size = sp.gateW.size ∧ ArrayAll Binary32.Finite t.2.1 ∧
        t.2.2 ≠ .zero)
      (cfg.fanIn / 2) (sp.valW, sp.gateW, rng) _ ⟨rfl, hVW, rfl, hGW, hRng⟩
      fun ⟨vw, gw, r⟩ k ⟨h1, h2, h3, h4, h5⟩ => by
        simp only [CostedWith.op_val]
        have hw1 := smallInitWeight_props r h5
        have hw2 := smallInitWeight_props (smallInitWeight defaultR2A2CapOps r).2 hw1.2
        exact ⟨(setB32_size _ _ _).trans h1, arrayAll_setB32 h2 _ hw1.1,
          (setB32_size _ _ _).trans h3, arrayAll_setB32 h4 _ hw2.1, hw2.2⟩
  intro t hFold
  exact ⟨hFold.1, hFold.2.1,
    setB32_size _ _ _, arrayAll_setB32 hVB _ binary32_zero_finite,
    hFold.2.2.1, hFold.2.2.2.1,
    setB32_size _ _ _, arrayAll_setB32 hGB _ binary32_zero_finite,
    setB32_size _ _ _, arrayAll_setB32 hVS _ binary32_zero_nonnegFinite,
    hFold.2.2.2.2⟩

private theorem applyGtReplacement_wellFormed (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (hWf : WellFormedState w state) :
    WellFormedState w (applyGtReplacementCosted defaultR2A2CapOps state).val.1 := by
  rcases state with ⟨cfg, rng, sc, gt, sig, sp, hd, st, pr0⟩
  have hCfg : cfg = Config.forWire w := hWf.cfgEq
  subst hCfg
  unfold applyGtReplacementCosted
  simp only [CostedWith.ite_val, costedBind_val, CostedWith.op_val]
  have hGtFin :
      (if (Config.forWire w).maturity ≤ sc then
          ((admitOp defaultR2A2CapOps gt).add
            (admitOp defaultR2A2CapOps
              ((Config.forWire w).replaceRate.mul
                (Binary32.ofUInt64 (Config.forWire w).bankSize.toUInt64)))).saturate
            .zero Binary32.one
        else admitOp defaultR2A2CapOps gt).Finite := by
    split
    · exact (r2a2CapGtAccrualRange.saturate_contains _).1
    · exact admitOp_default_finite _
  generalize (if (Config.forWire w).maturity ≤ sc then
      ((admitOp defaultR2A2CapOps gt).add
        (admitOp defaultR2A2CapOps
          ((Config.forWire w).replaceRate.mul
            (Binary32.ofUInt64 (Config.forWire w).bankSize.toUInt64)))).saturate
        .zero Binary32.one
    else admitOp defaultR2A2CapOps gt) = gtA at hGtFin ⊢
  cases h1 : gtA.less Binary32.one with
  | true =>
    simp only [↓reduceIte]
    exact { hWf with gtAccrualFinite := hGtFin }
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (findGtVictimCosted defaultR2A2CapOps
        (AgentState.mk (Config.forWire w) rng sc gt sig sp hd st pr0) true).val with
    | none =>
      simp only [CostedWith.op_val]
      exact { hWf with gtAccrualFinite := hGtFin }
    | some u =>
      simp only [costedBind_val, CostedWith.op_val]
      have hH := replaceGtHead_props w w.iface.maxActions.word.toNat u (getB32 st.fMean u) hd
        hWf.wNlFinite hWf.betaNlBounded hWf.hNlFinite hWf.vNlNonneg hWf.wBiasFinite
      have hS := replaceGtSparse_props (Config.forWire w) u sp rng
        hWf.valWFinite hWf.valBFinite hWf.gateWFinite hWf.gateBFinite hWf.vSpNonneg hWf.rngNonzero
      rcases hH with ⟨hh1, hh2, hh3, hh3v, hh4, hh5, hh6, hh7, hh8, hh9, hh9a, hh9b, hh10, hh11,
        hh12, hh13, hh14⟩
      rcases hS with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11⟩
      unfold resetGtStats
      exact
        { cfgEq := rfl
          rngNonzero := hs11
          gtAccrualFinite := clampNonnegOp_default_finite _
          sigmaRNonneg := hWf.sigmaRNonneg
          valWSize := hs1.trans hWf.valWSize
          valWFinite := hs2
          valBSize := hs3.trans hWf.valBSize
          valBFinite := hs4
          gateWSize := hs5.trans hWf.gateWSize
          gateWFinite := hs6
          gateBSize := hs7.trans hWf.gateBSize
          gateBFinite := hs8
          vSpSize := hs9.trans hWf.vSpSize
          vSpNonneg := hs10
          wLinSize := hh1.symm ▸ hWf.wLinSize
          wLinFinite := hh1.symm ▸ hWf.wLinFinite
          betaLinSize := hh2.symm ▸ hWf.betaLinSize
          betaLinBounded := hh2.symm ▸ hWf.betaLinBounded
          hLinSize := hh3.symm ▸ hWf.hLinSize
          hLinFinite := hh3.symm ▸ hWf.hLinFinite
          vLinSize := hh3v.symm ▸ hWf.vLinSize
          vLinNonneg := hh3v.symm ▸ hWf.vLinNonneg
          wNlSize := hh4.trans hWf.wNlSize
          wNlFinite := hh5
          betaNlSize := hh6.trans hWf.betaNlSize
          betaNlBounded := hh7
          hNlSize := hh8.trans hWf.hNlSize
          hNlFinite := hh9
          vNlSize := hh9a.trans hWf.vNlSize
          vNlNonneg := hh9b
          wBiasSize := hh10.trans hWf.wBiasSize
          wBiasFinite := hh11
          betaBiasSize := hh12.symm ▸ hWf.betaBiasSize
          betaBiasBounded := hh12.symm ▸ hWf.betaBiasBounded
          hBiasSize := hh13.symm ▸ hWf.hBiasSize
          hBiasFinite := hh13.symm ▸ hWf.hBiasFinite
          vBiasSize := hh14.symm ▸ hWf.vBiasSize
          vBiasNonneg := hh14.symm ▸ hWf.vBiasNonneg
          fMeanSize := (setB32_size _ _ _).trans hWf.fMeanSize
          fMeanFinite := arrayAll_setB32 hWf.fMeanFinite _ binary32_zero_finite
          fVarSize := (setB32_size _ _ _).trans hWf.fVarSize
          fVarFinite := arrayAll_setB32 hWf.fVarFinite _ binary32_zero_finite
          rankUtilSize := (setB32_size _ _ _).trans hWf.rankUtilSize
          rankUtilFinite := arrayAll_setB32 hWf.rankUtilFinite _ binary32_zero_finite
          unitAgeSize := (setNat_size _ _ _).trans hWf.unitAgeSize
          prevWf := hWf.prevWf }

theorem r2a2CapStep_preserves_wellFormed (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hWf : WellFormedState w state) :
    WellFormedState w (r2a2CapStep w state percept).2 := by
  rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
  unfold stepCoreCosted stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  let obs := (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps state obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps state obs fwd.1).val
  let sel := (selectActionRawCosted defaultR2A2CapOps state.cfg qVals percept.available state.rng).val
  let act := if percept.available.allowed[sel.1] = true then sel.1 else percept.available.firstLegal
  let qAct := getB32 qVals act.val
  let st1 : AgentState w := { state with rng := sel.2 }
  have hObsSz : obs.size = (Config.forWire w).obsDim :=
    (encodeObs_size defaultR2A2CapOps state.cfg percept.obs).trans (congrArg Config.obsDim hWf.cfgEq)
  have hObsFin : ArrayAll Binary32.Finite obs := encodeObs_finite state.cfg percept.obs
  have hFwdSz := forwardBank_sizes defaultR2A2CapOps state obs
  have hFwdSz1 : fwd.1.size = (Config.forWire w).bankSize :=
    hFwdSz.1.trans (congrArg Config.bankSize hWf.cfgEq)
  have hFwdSz2 : fwd.2.1.size = (Config.forWire w).bankSize :=
    hFwdSz.2.1.trans (congrArg Config.bankSize hWf.cfgEq)
  have hFwdSz3 : fwd.2.2.size = (Config.forWire w).bankSize :=
    hFwdSz.2.2.trans (congrArg Config.bankSize hWf.cfgEq)
  have hFwdFin := forwardBank_finite state obs hWf.valBFinite hWf.gateBFinite
  have hQActFin : qAct.Finite :=
    getB32_finite (evalQValues_finite state obs fwd.1 hWf.wBiasFinite) act.val
  have hWf1 : WellFormedState w st1 :=
    { hWf with
      rngNonzero := selectActionRawCosted_rng_nonzero defaultR2A2CapOps state.cfg qVals
        percept.available state.rng hWf.rngNonzero }
  let st2 := (match st1.prev with
    | none => CostedWith.pure (σ := R2A2CapSite) st1
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp
          (applyRewNorm defaultR2A2CapOps st1.cfg st1.sigmaR
            (admitOp defaultR2A2CapOps percept.reward)))
        fun rn =>
          learnFromPrevCosted defaultR2A2CapOps { st1 with sigmaR := rn.1 } pr rn.2 qAct).val
  have hWf2 : WellFormedState w st2 := by
    dsimp only [st2]
    cases hP : st1.prev with
    | none =>
      simp only [CostedWith.pure_val]
      exact hWf1
    | some pr =>
      simp only [costedBind_val, CostedWith.op_val]
      have hWf1' : WellFormedState w
          { st1 with
            sigmaR := (applyRewNorm defaultR2A2CapOps st1.cfg st1.sigmaR
              (admitOp defaultR2A2CapOps percept.reward)).1,
            prev := some pr } :=
        { hWf1 with
          sigmaRNonneg := applyRewNorm_default_nonnegFinite st1.cfg st1.sigmaR
            (admitOp defaultR2A2CapOps percept.reward)
            (hWf1.cfgEq.symm ▸ defaultLambdaV_nonnegFinite)
            (hWf1.cfgEq.symm ▸ defaultOneMinusLambdaV_nonnegFinite)
            hWf1.sigmaRNonneg
          prevWf := hP ▸ hWf1.prevWf }
      exact learnFromPrev_wellFormed w _ pr _ qAct hWf1'
  let st3 := (updateUtilitiesCosted defaultR2A2CapOps st2 fwd.1).val
  have hWf3 : WellFormedState w st3 := updateUtilities_wellFormed w st2 fwd.1 hWf2
  let st3Inc : AgentState w := { st3 with stepCount := st3.stepCount + 1 }
  have hWf3Inc : WellFormedState w st3Inc := { hWf3 with cfgEq := hWf3.cfgEq }
  have hWf4 : WellFormedState w (applyGtReplacementCosted defaultR2A2CapOps st3Inc).val.1 :=
    applyGtReplacement_wellFormed w st3Inc hWf3Inc
  refine { hWf4 with cfgEq := hWf.cfgEq, prevWf := ?_ }
  cases (applyGtReplacementCosted defaultR2A2CapOps st3Inc).val.2 with
  | none =>
    exact ⟨hObsSz, hObsFin, hFwdSz1, hFwdFin.1, hFwdSz2, hFwdFin.2.1, hFwdSz3, hFwdFin.2.2,
      hQActFin⟩
  | some u =>
    exact ⟨hObsSz, hObsFin,
      (setB32_size _ _ _).trans hFwdSz1, arrayAll_setB32 hFwdFin.1 _ binary32_zero_finite,
      (setB32_size _ _ _).trans hFwdSz2, arrayAll_setB32 hFwdFin.2.1 _ binary32_zero_finite,
      (setB32_size _ _ _).trans hFwdSz3, arrayAll_setB32 hFwdFin.2.2 _ binary32_zero_finite,
      hQActFin⟩

theorem r2a2CapStepCosted_wire_linear (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hWf : WellFormedState w state) :
    (r2a2CapStepCosted w state percept).Within (fun _ => 1) (r2a2CapWireStepUnitWorkBound w) := by
  have hCfg : state.cfg = Config.forWire w := hWf.cfgEq
  have hRu : state.stats.rankUtil.size = state.cfg.bankSize := by
    rw [hCfg]
    exact hWf.rankUtilSize
  refine (r2a2CapStepCosted_within w state percept (fun _ => 1)).mono ?_
  rw [hRu]
  refine Nat.le_trans (r2a2CapStepWork_unit_poly state.cfg w.iface.maxTokens w.iface.maxScalars
    w.iface.maxActions.word.toNat) ?_
  rw [hCfg]
  exact Nat.le_of_eq (r2a2CapStepPolyBound_forWire w)


end Acorn.R2A2Cap
