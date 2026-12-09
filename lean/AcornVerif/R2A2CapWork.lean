module

public import AcornPrimitives.R2A2Cap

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
  refine foldNatCosted_within state.cfg.bankSize _ _ κ _ fun acc u => ?_
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNatCosted_within (state.cfg.fanIn / 2) _ _ κ (κ .sparseForward)
        (fun _ _ => CostedWith.op_within .sparseForward _ κ)
    · apply bind_within'
      · exact foldNatCosted_within (state.cfg.fanIn / 2) _ _ κ (κ .sparseForward)
          (fun _ _ => CostedWith.op_within .sparseForward _ κ)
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
    · exact foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
        (fun _ _ => CostedWith.op_within .actionSelect _ κ)
    · apply bind_within'
      · exact foldNatCosted_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
          (fun _ _ => CostedWith.op_within .actionSelect _ κ)
      · exact CostedWith.op_within .actionSelect _ κ
  · omega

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
    (count base : Nat) (td : Binary32) (xs betas hs : Array Binary32) (κ : CostsOf R2A2CapSite) :
    (updateBlockBetasCosted ops cfg block count base td xs betas hs).Within κ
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
    · exact updateBlockBetasCosted_within ops state.cfg .linear state.cfg.obsDim _ td _ _ _ κ
    · apply bind_within'
      · exact updateBlockBetasCosted_within ops state.cfg .nonlinear state.cfg.bankSize _ td _ _ _ κ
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
    (foldNatWork κ (cfg.fanIn / 2) (κ .sparseBackprop) + κ .sparseBackprop) + κ .sparseBackprop

private theorem updateSparseBankWeightsCosted_within {w : Acorn.Wire.WireInterface}
    (ops : R2A2CapOps) (cfg : Config) (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) (κ : CostsOf R2A2CapSite) :
    (updateSparseBankWeightsCosted ops cfg sp oldWNl pr td).Within κ
      (updateSparseBankWeightsWork κ cfg) := by
  unfold updateSparseBankWeightsCosted updateSparseBankWeightsWork
  dsimp only
  exact bind_within'
    (foldNatCosted_within cfg.bankSize _ _ κ _ fun _ _ =>
      bind_within'
        (foldNatCosted_within (cfg.fanIn / 2) _ _ κ (κ .sparseBackprop)
          (fun _ _ => CostedWith.op_within .sparseBackprop _ κ))
        (CostedWith.op_within .sparseBackprop _ κ))
    (CostedWith.op_within .sparseBackprop _ κ)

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
  learnFromPrevWork κ cfg +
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
      | some pr => learnFromPrevCosted ops state1 pr admittedReward qAct).Within κ
      (learnFromPrevWork κ state.cfg) := by
    cases hP : state1.prev with
    | none => exact (CostedWith.pure_within _ κ).mono (Nat.zero_le _)
    | some pr => exact learnFromPrevCosted_within ops state1 pr admittedReward qAct κ
  have hSt2Cfg :
      (match state1.prev with
       | none => CostedWith.pure (σ := R2A2CapSite) state1
       | some pr => learnFromPrevCosted ops state1 pr admittedReward qAct).val.cfg = state.cfg := by
    cases state1.prev with
    | none => simp only [CostedWith.pure_val]; rfl
    | some pr => exact learnFromPrev_cfg ops state1 pr admittedReward qAct
  have hSt2Ru :
      (match state1.prev with
       | none => CostedWith.pure (σ := R2A2CapSite) state1
       | some pr => learnFromPrevCosted ops state1 pr admittedReward qAct).val.stats.rankUtil.size =
        state.stats.rankUtil.size := by
    cases state1.prev with
    | none => simp only [CostedWith.pure_val]; rfl
    | some pr =>
      unfold learnFromPrevCosted
      simp only [costedBind_val, CostedWith.op_val]
      rfl
  let st2 := (match state1.prev with
      | none => CostedWith.pure (σ := R2A2CapSite) state1
      | some pr => learnFromPrevCosted ops state1 pr admittedReward qAct).val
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

theorem r2a2CapStepCostedWith_within (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) (κ : CostsOf R2A2CapSite) :
    (r2a2CapStepCostedWith ops w state percept).Within κ
      (r2a2CapStepWork κ state.cfg w.iface.maxTokens w.iface.maxScalars
        w.iface.maxActions.word.toNat state.stats.rankUtil.size) := by
  rw [r2a2CapStepCostedWith_eq]
  unfold stepCoreCosted r2a2CapStepWork
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact CostedWith.op_within .scalarOp _ κ
    · apply bind_within'
      · apply bind_within'
        · exact encodeObsCosted_within ops state.cfg percept.obs κ
        · apply bind_within'
          · exact forwardBankCosted_within ops state _ κ
          · apply bind_within'
            · exact evalQValuesCosted_within ops state _ _ κ
            · apply bind_within'
              · exact selectActionRawCosted_within ops state.cfg _ percept.available state.rng κ
              · exact stepCoreUpdateCosted_within ops w state _ _ _ _ _ _ _ _ κ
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
    8 * obsDim + 29 * bankSize + fanIn + 10 * actCount +
    3 * (bankSize * fanIn) + 2 * (actCount * obsDim) + 6 * (actCount * bankSize) +
    2 * (bankSize * bankSize) + 64

theorem r2a2CapStepWork_unit_poly (cfg : Config) (maxTokens maxScalars actCount : Nat) :
    r2a2CapStepWork (fun _ => 1) cfg maxTokens maxScalars actCount cfg.bankSize ≤
      r2a2CapStepPolyBound maxTokens maxScalars cfg.tokenBuckets cfg.scalarBuckets
        cfg.obsDim cfg.bankSize cfg.fanIn actCount := by
  have hHalf : 2 * (cfg.fanIn / 2) ≤ cfg.fanIn := Nat.mul_div_le cfg.fanIn 2
  have hBankHalf : cfg.bankSize * (cfg.fanIn / 2) * 2 ≤ cfg.bankSize * cfg.fanIn := by
    rw [Nat.mul_assoc, Nat.mul_comm (cfg.fanIn / 2) 2]
    exact Nat.mul_le_mul_left cfg.bankSize hHalf
  have hCommBA : cfg.bankSize * actCount = actCount * cfg.bankSize :=
    Nat.mul_comm cfg.bankSize actCount
  unfold r2a2CapStepWork r2a2CapStepPolyBound encodeObsWork forwardBankWork evalQValuesWork
    selectActionRawWork stepCoreUpdateWork learnFromPrevWork updateHeadBetasWork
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
  2 * w.iface.maxTokens + 2 * w.iface.maxScalars + 522 * w.iface.maxActions.word.toNat + 13776

theorem r2a2CapStepPolyBound_forWire (w : Acorn.Wire.WireInterface) :
    let cfg := Config.forWire w
    r2a2CapStepPolyBound w.iface.maxTokens w.iface.maxScalars cfg.tokenBuckets cfg.scalarBuckets
      cfg.obsDim cfg.bankSize cfg.fanIn w.iface.maxActions.word.toNat =
      r2a2CapWireStepUnitWorkBound w := by
  unfold r2a2CapStepPolyBound r2a2CapWireStepUnitWorkBound Config.forWire
  dsimp only
  omega

@[expose] def WellFormedState (w : Acorn.Wire.WireInterface) (s : AgentState w) : Prop :=
  let c := Config.forWire w
  let actCount := w.iface.maxActions.word.toNat
  s.cfg = c ∧
  s.sparse.valW.size = c.bankSize * (c.fanIn / 2) ∧
  s.sparse.valB.size = c.bankSize ∧
  s.sparse.gateW.size = c.bankSize * (c.fanIn / 2) ∧
  s.sparse.gateB.size = c.bankSize ∧
  s.head.wLin.size = actCount * c.obsDim ∧
  s.head.betaLin.size = actCount * c.obsDim ∧
  s.head.hLin.size = actCount * c.obsDim ∧
  s.head.wNl.size = actCount * c.bankSize ∧
  s.head.betaNl.size = actCount * c.bankSize ∧
  s.head.hNl.size = actCount * c.bankSize ∧
  s.head.wBias.size = actCount ∧
  s.head.betaBias.size = actCount ∧
  s.head.hBias.size = actCount ∧
  s.stats.fMean.size = c.bankSize ∧
  s.stats.fVar.size = c.bankSize ∧
  s.stats.rankUtil.size = c.bankSize ∧
  s.stats.unitAge.size = c.bankSize ∧
  match s.prev with
  | none => True
  | some pr =>
    pr.obs.size = c.obsDim ∧
    pr.feats.size = c.bankSize ∧
    pr.pPre.size = c.bankSize ∧
    pr.qPre.size = c.bankSize

theorem r2a2CapWireInit_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    WellFormedState w (r2a2CapWireFactory.init w seed) := by
  rw [r2a2CapWireFactory_init_eq]
  refine ⟨rfl, initRandomWeights_size _ _ _, Array.size_replicate,
    initRandomWeights_size _ _ _, Array.size_replicate,
    Array.size_replicate, Array.size_replicate, Array.size_replicate,
    Array.size_replicate, Array.size_replicate, Array.size_replicate,
    Array.size_replicate, Array.size_replicate, Array.size_replicate,
    Array.size_replicate, Array.size_replicate, Array.size_replicate,
    Array.size_replicate, trivial⟩

theorem forwardBank_sizes {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs : Array Binary32) :
    let res := (forwardBankCosted ops state obs).val
    res.1.size = state.cfg.bankSize ∧ res.2.1.size = state.cfg.bankSize ∧
      res.2.2.size = state.cfg.bankSize := by
  have hRec : ∀ n i (acc : Array Binary32 × Array Binary32 × Array Binary32)
      (f : (Array Binary32 × Array Binary32 × Array Binary32) → Nat →
        (Array Binary32 × Array Binary32 × Array Binary32)),
      (∀ a k, (f a k).1.size = a.1.size + 1 ∧ (f a k).2.1.size = a.2.1.size + 1 ∧
        (f a k).2.2.size = a.2.2.size + 1) →
      let r := foldNatRec n i acc f
      r.1.size = acc.1.size + n ∧ r.2.1.size = acc.2.1.size + n ∧ r.2.2.size = acc.2.2.size + n := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | succ rem ih =>
      intro i acc f hf
      unfold foldNatRec
      have h1 := ih (i + 1) (f acc i) f hf
      have h2 := hf acc i
      exact ⟨by omega, by omega, by omega⟩
  unfold forwardBankCosted
  rw [foldNatCosted_val]
  unfold foldNat
  simpa using hRec state.cfg.bankSize 0
    (Array.mkEmpty state.cfg.bankSize, Array.mkEmpty state.cfg.bankSize,
      Array.mkEmpty state.cfg.bankSize) _
    (fun a k => by
      simp only [costedBind_val, CostedWith.op_val]
      exact ⟨Array.size_push _, Array.size_push _, Array.size_push _⟩)

private theorem updateBlockBetas_sizes (ops : R2A2CapOps) (cfg : Config) (block : Block)
    (count base : Nat) (td : Binary32) (xs betas hs : Array Binary32) :
    let r := (updateBlockBetasCosted ops cfg block count base td xs betas hs).val
    r.1.size = betas.size ∧ r.2.1.size = betas.size := by
  unfold updateBlockBetasCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val]
  have h1 : (foldNatCosted count (betas, .zero) fun (bArr, acc) i =>
      let idx := base + i
      let xi := getB32 xs i
      let dB := admitOp ops (((cfg.metaStep.mul td).mul xi).mul (getB32 hs idx))
      let bNew := updateBetaOp ops cfg block (getB32 bArr idx) dB
      let term := admitOp ops ((stepSizeOp ops bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta (setB32 bArr idx bNew, admitOp ops (acc.add term))).val.1.size =
      betas.size :=
    foldNatCosted_preserves (fun p : Array Binary32 × Binary32 => p.1.size = betas.size)
      count _ _ rfl (fun a k h => by
        simp only [CostedWith.op_val]
        exact (setB32_size _ _ _).trans h)
  split
  · refine ⟨h1, ?_⟩
    exact foldNatCosted_preserves (fun b : Array Binary32 => b.size = betas.size)
      count _ _ h1 (fun a k h => by
        simp only [CostedWith.op_val]
        exact (setB32_size _ _ _).trans h)
  · exact ⟨h1, h1⟩

private theorem updateWeightSlice_sizes (ops : R2A2CapOps) (wLo wHi td scale : Binary32)
    (count base : Nat) (xs ws betas hs : Array Binary32) :
    let r := (updateWeightSliceCosted ops wLo wHi td scale count base xs ws betas hs).val
    r.1.size = ws.size ∧ r.2.size = hs.size := by
  unfold updateWeightSliceCosted
  exact foldNatCosted_preserves (fun p : Array Binary32 × Array Binary32 => p.1.size = ws.size ∧ p.2.size = hs.size)
    count (ws, hs) _ ⟨rfl, rfl⟩
    (fun a k ⟨h1, h2⟩ => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h1, (setB32_size _ _ _).trans h2⟩)

private theorem updateSparseBankWeights_sizes {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    let s := (updateSparseBankWeightsCosted ops cfg sp oldWNl pr td).val
    s.valW.size = sp.valW.size ∧ s.valB.size = sp.valB.size ∧
      s.gateW.size = sp.gateW.size ∧ s.gateB.size = sp.gateB.size := by
  unfold updateSparseBankWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_preserves
    (fun cur : SparseParams =>
      cur.valW.size = sp.valW.size ∧ cur.valB.size = sp.valB.size ∧
      cur.gateW.size = sp.gateW.size ∧ cur.gateB.size = sp.gateB.size)
    cfg.bankSize _ _ ⟨rfl, rfl, rfl, rfl⟩ fun cur u ⟨h1, h2, h3, h4⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      refine ⟨?_, (setB32_size _ _ _).trans h2, ?_, (setB32_size _ _ _).trans h4⟩
      · exact (foldNatCosted_preserves
          (fun p : Array Binary32 × Array Binary32 => p.1.size = sp.valW.size ∧ p.2.size = sp.gateW.size)
          (cfg.fanIn / 2) _ _ ⟨h1, h3⟩ fun p k ⟨hp1, hp2⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans hp1, (setB32_size _ _ _).trans hp2⟩).1
      · exact (foldNatCosted_preserves
          (fun p : Array Binary32 × Array Binary32 => p.1.size = sp.valW.size ∧ p.2.size = sp.gateW.size)
          (cfg.fanIn / 2) _ _ ⟨h1, h3⟩ fun p k ⟨hp1, hp2⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans hp1, (setB32_size _ _ _).trans hp2⟩).2

private theorem learnFromPrev_sizes {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    let n := (learnFromPrevCosted ops state pr rew qAct).val
    n.cfg = state.cfg ∧
    n.sparse.valW.size = state.sparse.valW.size ∧
    n.sparse.valB.size = state.sparse.valB.size ∧
    n.sparse.gateW.size = state.sparse.gateW.size ∧
    n.sparse.gateB.size = state.sparse.gateB.size ∧
    n.head.wLin.size = state.head.wLin.size ∧
    n.head.betaLin.size = state.head.betaLin.size ∧
    n.head.hLin.size = state.head.hLin.size ∧
    n.head.wNl.size = state.head.wNl.size ∧
    n.head.betaNl.size = state.head.betaNl.size ∧
    n.head.hNl.size = state.head.hNl.size ∧
    n.head.wBias.size = state.head.wBias.size ∧
    n.head.betaBias.size = state.head.betaBias.size ∧
    n.head.hBias.size = state.head.hBias.size ∧
    n.stats = state.stats := by
  unfold learnFromPrevCosted updateHeadBetasCosted updateReadoutWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]
  let td := (rew.add ((state.cfg.gamma.mul qAct).sub pr.qVal)).project ⟨0x43800000⟩
  have hBL := updateBlockBetas_sizes ops state.cfg .linear state.cfg.obsDim
    (pr.action.val * state.cfg.obsDim) td pr.obs state.head.betaLin state.head.hLin
  have hBN := updateBlockBetas_sizes ops state.cfg .nonlinear state.cfg.bankSize
    (pr.action.val * state.cfg.bankSize) td pr.feats state.head.betaNl state.head.hNl
  have hWL := updateWeightSlice_sizes ops state.cfg.weightBound.negate state.cfg.weightBound td
    (updateBlockBetasCosted ops state.cfg .linear state.cfg.obsDim
      (pr.action.val * state.cfg.obsDim) td pr.obs state.head.betaLin state.head.hLin).val.2.2
    state.cfg.obsDim (pr.action.val * state.cfg.obsDim) pr.obs state.head.wLin
    (updateBlockBetasCosted ops state.cfg .linear state.cfg.obsDim
      (pr.action.val * state.cfg.obsDim) td pr.obs state.head.betaLin state.head.hLin).val.1
    state.head.hLin
  have hWN := updateWeightSlice_sizes ops state.cfg.weightBound.negate state.cfg.weightBound td
    (updateBlockBetasCosted ops state.cfg .nonlinear state.cfg.bankSize
      (pr.action.val * state.cfg.bankSize) td pr.feats state.head.betaNl state.head.hNl).val.2.2
    state.cfg.bankSize (pr.action.val * state.cfg.bankSize) pr.feats state.head.wNl
    (updateBlockBetasCosted ops state.cfg .nonlinear state.cfg.bankSize
      (pr.action.val * state.cfg.bankSize) td pr.feats state.head.betaNl state.head.hNl).val.1
    state.head.hNl
  have hSp := updateSparseBankWeights_sizes ops state.cfg state.sparse state.head.wNl pr td
  exact ⟨trivial, hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2,
    hWL.1, hBL.2, hWL.2, hWN.1, hBN.2, hWN.2,
    setB32_size _ _ _, setB32_size _ _ _, setB32_size _ _ _, trivial⟩

private theorem replaceGtHead_sizes (ops : R2A2CapOps) (cfg : Config) (actCount u : Nat)
    (fm : Binary32) (hd : ReadoutParams) :
    let h := (replaceGtHeadCosted ops cfg actCount u fm hd).val
    h.wLin = hd.wLin ∧ h.betaLin = hd.betaLin ∧ h.hLin = hd.hLin ∧
      h.wNl.size = hd.wNl.size ∧ h.betaNl.size = hd.betaNl.size ∧ h.hNl.size = hd.hNl.size ∧
      h.wBias.size = hd.wBias.size ∧ h.betaBias = hd.betaBias ∧ h.hBias = hd.hBias := by
  unfold replaceGtHeadCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact foldNatCosted_preserves
    (fun cur : ReadoutParams =>
      cur.wLin = hd.wLin ∧ cur.betaLin = hd.betaLin ∧ cur.hLin = hd.hLin ∧
      cur.wNl.size = hd.wNl.size ∧ cur.betaNl.size = hd.betaNl.size ∧ cur.hNl.size = hd.hNl.size ∧
      cur.wBias.size = hd.wBias.size ∧ cur.betaBias = hd.betaBias ∧ cur.hBias = hd.hBias)
    actCount _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    fun cur a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
      simp only [CostedWith.op_val]
      exact ⟨h1, h2, h3, (setB32_size _ _ _).trans h4, (setB32_size _ _ _).trans h5,
        (setB32_size _ _ _).trans h6, (setB32_size _ _ _).trans h7, h8, h9⟩

private theorem replaceGtSparse_sizes (ops : R2A2CapOps) (cfg : Config) (u : Nat)
    (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) :
    let s := (replaceGtSparseCosted ops cfg u sp rng).val.1
    s.valW.size = sp.valW.size ∧ s.valB.size = sp.valB.size ∧
      s.gateW.size = sp.gateW.size ∧ s.gateB.size = sp.gateB.size := by
  unfold replaceGtSparseCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine ⟨?_, setB32_size _ _ _, ?_, setB32_size _ _ _⟩
  · exact (foldNatCosted_preserves
      (fun t : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256 =>
        t.1.size = sp.valW.size ∧ t.2.1.size = sp.gateW.size)
      (cfg.fanIn / 2) _ _ ⟨rfl, rfl⟩ fun a k ⟨h1, h2⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans h1, (setB32_size _ _ _).trans h2⟩).1
  · exact (foldNatCosted_preserves
      (fun t : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256 =>
        t.1.size = sp.valW.size ∧ t.2.1.size = sp.gateW.size)
      (cfg.fanIn / 2) _ _ ⟨rfl, rfl⟩ fun a k ⟨h1, h2⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans h1, (setB32_size _ _ _).trans h2⟩).2

private theorem applyGtReplacement_sizes {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) :
    let n := (applyGtReplacementCosted ops state).val.1
    n.cfg = state.cfg ∧
    n.sparse.valW.size = state.sparse.valW.size ∧
    n.sparse.valB.size = state.sparse.valB.size ∧
    n.sparse.gateW.size = state.sparse.gateW.size ∧
    n.sparse.gateB.size = state.sparse.gateB.size ∧
    n.head.wLin.size = state.head.wLin.size ∧
    n.head.betaLin.size = state.head.betaLin.size ∧
    n.head.hLin.size = state.head.hLin.size ∧
    n.head.wNl.size = state.head.wNl.size ∧
    n.head.betaNl.size = state.head.betaNl.size ∧
    n.head.hNl.size = state.head.hNl.size ∧
    n.head.wBias.size = state.head.wBias.size ∧
    n.head.betaBias.size = state.head.betaBias.size ∧
    n.head.hBias.size = state.head.hBias.size ∧
    n.stats.fMean.size = state.stats.fMean.size ∧
    n.stats.fVar.size = state.stats.fVar.size ∧
    n.stats.rankUtil.size = state.stats.rankUtil.size ∧
    n.stats.unitAge.size = state.stats.unitAge.size := by
  unfold applyGtReplacementCosted
  simp only [CostedWith.ite_val, costedBind_val, CostedWith.op_val]
  generalize (if state.cfg.maturity ≤ state.stepCount then
      ((admitOp ops state.gtAccrual).add
        (admitOp ops (state.cfg.replaceRate.mul (Binary32.ofUInt64 state.cfg.bankSize.toUInt64)))).saturate
        .zero Binary32.one
    else admitOp ops state.gtAccrual) = gtA
  cases h1 : gtA.less Binary32.one with
  | true =>
    simp only [↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (findGtVictimCosted ops state true).val with
    | none =>
      simp only [CostedWith.op_val]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    | some u =>
      simp only [costedBind_val, CostedWith.op_val]
      have hH := replaceGtHead_sizes ops state.cfg w.iface.maxActions.word.toNat u
        (getB32 state.stats.fMean u) state.head
      have hS := replaceGtSparse_sizes ops state.cfg u state.sparse state.rng
      unfold resetGtStats
      exact ⟨trivial, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
        congrArg Array.size hH.1, congrArg Array.size hH.2.1, congrArg Array.size hH.2.2.1,
        hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1,
        congrArg Array.size hH.2.2.2.2.2.2.2.1, congrArg Array.size hH.2.2.2.2.2.2.2.2,
        setB32_size _ _ _, setB32_size _ _ _, setB32_size _ _ _, setNat_size _ _ _⟩

theorem r2a2CapStep_preserves_wellFormed (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hWf : WellFormedState w state) :
    WellFormedState w (r2a2CapStep w state percept).2 := by
  rcases hWf with ⟨hCfg, hVW, hVB, hGW, hGB, hWL, hBL, hHL, hWN, hBN, hHN, hWB, hBB, hHB,
    hFM, hFV, hRU, hUA, _⟩
  rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]; unfold stepCoreCosted stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hObsSz : (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val.size =
      (Config.forWire w).obsDim :=
    (encodeObs_size defaultR2A2CapOps state.cfg percept.obs).trans (congrArg Config.obsDim hCfg)
  have hFwdSz0 := forwardBank_sizes defaultR2A2CapOps state
    (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
  have hFwdSz1 : (forwardBankCosted defaultR2A2CapOps state
      (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1.size =
      (Config.forWire w).bankSize := hFwdSz0.1.trans (congrArg Config.bankSize hCfg)
  have hFwdSz2 : (forwardBankCosted defaultR2A2CapOps state
      (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.2.1.size =
      (Config.forWire w).bankSize := hFwdSz0.2.1.trans (congrArg Config.bankSize hCfg)
  have hFwdSz3 : (forwardBankCosted defaultR2A2CapOps state
      (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.2.2.size =
      (Config.forWire w).bankSize := hFwdSz0.2.2.trans (congrArg Config.bankSize hCfg)
  let rng1 := (selectActionRawCosted defaultR2A2CapOps state.cfg
    (evalQValuesCosted defaultR2A2CapOps state
      (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
      (forwardBankCosted defaultR2A2CapOps state
        (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val
    percept.available state.rng).val.2
  let st1 : AgentState w := { state with rng := rng1 }
  let qAct := getB32 (evalQValuesCosted defaultR2A2CapOps state
      (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
      (forwardBankCosted defaultR2A2CapOps state
        (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val
    (if percept.available.allowed[(selectActionRawCosted defaultR2A2CapOps state.cfg
        (evalQValuesCosted defaultR2A2CapOps state
          (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
          (forwardBankCosted defaultR2A2CapOps state
            (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val
        percept.available state.rng).val.1] = true then
      (selectActionRawCosted defaultR2A2CapOps state.cfg
        (evalQValuesCosted defaultR2A2CapOps state
          (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
          (forwardBankCosted defaultR2A2CapOps state
            (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val
        percept.available state.rng).val.1
    else percept.available.firstLegal).val
  let st2 := (match st1.prev with
    | none => CostedWith.pure (σ := R2A2CapSite) st1
    | some pr => learnFromPrevCosted defaultR2A2CapOps st1 pr
        (admitOp defaultR2A2CapOps percept.reward) qAct).val
  have h2 :
      st2.sparse.valW.size = state.sparse.valW.size ∧
      st2.sparse.valB.size = state.sparse.valB.size ∧
      st2.sparse.gateW.size = state.sparse.gateW.size ∧
      st2.sparse.gateB.size = state.sparse.gateB.size ∧
      st2.head.wLin.size = state.head.wLin.size ∧
      st2.head.betaLin.size = state.head.betaLin.size ∧
      st2.head.hLin.size = state.head.hLin.size ∧
      st2.head.wNl.size = state.head.wNl.size ∧
      st2.head.betaNl.size = state.head.betaNl.size ∧
      st2.head.hNl.size = state.head.hNl.size ∧
      st2.head.wBias.size = state.head.wBias.size ∧
      st2.head.betaBias.size = state.head.betaBias.size ∧
      st2.head.hBias.size = state.head.hBias.size ∧
      st2.stats = state.stats := by
    dsimp only [st2]
    cases hP : st1.prev with
    | none =>
      simp only [CostedWith.pure_val]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some pr =>
      have hL := learnFromPrev_sizes defaultR2A2CapOps st1 pr
        (admitOp defaultR2A2CapOps percept.reward) qAct
      exact ⟨hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1,
        hL.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.1,
        hL.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have h3 := updateUtilities_stats_sizes defaultR2A2CapOps st2
    (forwardBankCosted defaultR2A2CapOps state
      (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1
  have h4 := applyGtReplacement_sizes defaultR2A2CapOps
    { (updateUtilitiesCosted defaultR2A2CapOps st2
        (forwardBankCosted defaultR2A2CapOps state
          (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val with
      stepCount := (updateUtilitiesCosted defaultR2A2CapOps st2
        (forwardBankCosted defaultR2A2CapOps state
          (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val.stepCount + 1 }
  refine ⟨hCfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h4.2.1.trans ((congrArg (fun x => x.valW.size) h3.2.1).trans (h2.1.trans hVW))
  · exact h4.2.2.1.trans ((congrArg (fun x => x.valB.size) h3.2.1).trans (h2.2.1.trans hVB))
  · exact h4.2.2.2.1.trans ((congrArg (fun x => x.gateW.size) h3.2.1).trans (h2.2.2.1.trans hGW))
  · exact h4.2.2.2.2.1.trans ((congrArg (fun x => x.gateB.size) h3.2.1).trans (h2.2.2.2.1.trans hGB))
  · exact h4.2.2.2.2.2.1.trans ((congrArg (fun x => x.wLin.size) h3.2.2.1).trans (h2.2.2.2.2.1.trans hWL))
  · exact h4.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.betaLin.size) h3.2.2.1).trans (h2.2.2.2.2.2.1.trans hBL))
  · exact h4.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.hLin.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.1.trans hHL))
  · exact h4.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.wNl.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.2.1.trans hWN))
  · exact h4.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.betaNl.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.2.2.1.trans hBN))
  · exact h4.2.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.hNl.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.2.2.2.1.trans hHN))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.wBias.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.2.2.2.2.1.trans hWB))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.betaBias.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBB))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.hBias.size) h3.2.2.1).trans (h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHB))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.2.2.1.trans ((congrArg (fun x => x.fMean.size) h2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hFM))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.2.2.2.1.trans ((congrArg (fun x => x.fVar.size) h2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hFV))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.2.2.2.2.1.trans ((congrArg (fun x => x.rankUtil.size) h2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hRU))
  · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (h3.2.2.2.2.2.2.trans ((congrArg (fun x => x.unitAge.size) h2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hUA))
  · cases (applyGtReplacementCosted defaultR2A2CapOps
      { (updateUtilitiesCosted defaultR2A2CapOps st2
          (forwardBankCosted defaultR2A2CapOps state
            (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val with
        stepCount := (updateUtilitiesCosted defaultR2A2CapOps st2
          (forwardBankCosted defaultR2A2CapOps state
            (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val.stepCount + 1 }).val.2 with
    | none => exact ⟨hObsSz, hFwdSz1, hFwdSz2, hFwdSz3⟩
    | some u =>
      exact ⟨hObsSz, (setB32_size _ _ _).trans hFwdSz1,
        (setB32_size _ _ _).trans hFwdSz2, (setB32_size _ _ _).trans hFwdSz3⟩

theorem r2a2CapStepCosted_wire_linear (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hWf : WellFormedState w state) :
    (r2a2CapStepCosted w state percept).Within (fun _ => 1) (r2a2CapWireStepUnitWorkBound w) := by
  have hCfg : state.cfg = Config.forWire w := hWf.1
  have hRu : state.stats.rankUtil.size = state.cfg.bankSize := by
    rw [hCfg]
    exact hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine (r2a2CapStepCosted_within w state percept (fun _ => 1)).mono ?_
  rw [hRu]
  refine Nat.le_trans (r2a2CapStepWork_unit_poly state.cfg w.iface.maxTokens w.iface.maxScalars
    w.iface.maxActions.word.toNat) ?_
  rw [hCfg]
  exact Nat.le_of_eq (r2a2CapStepPolyBound_forWire w)


end Acorn.R2A2Cap
