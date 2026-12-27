module

public import AcornPrimitives.CsluStep

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

private theorem bind_within' {α β : Type} {first : CostedWith CsluSite α}
    {next : α → CostedWith CsluSite β} {κ : CostsOf CsluSite} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

@[expose] def csluFoldWork (κ : CostsOf CsluSite) (n body : Nat) : Nat :=
  n * (κ .visit + body) + κ .visit

private theorem foldNatRec_within {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith CsluSite α) (κ : CostsOf CsluSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (foldNatRecCosted rem i acc f).Within κ (csluFoldWork κ rem bound) := by
  induction rem generalizing i acc with
  | zero =>
    unfold foldNatRecCosted csluFoldWork
    simpa only [Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | succ rem ih =>
    unfold foldNatRecCosted csluFoldWork
    have hNext := ih (i + 1) (f acc i).val
    unfold csluFoldWork at hNext
    refine (CostedWith.charge_within (bind_within' (hf acc i) hNext)).mono ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem foldNat_within {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith CsluSite α) (κ : CostsOf CsluSite) (bound : Nat)
    (hf : ∀ a k, (f a k).Within κ bound) :
    (foldNatCosted n init f).Within κ (csluFoldWork κ n bound) :=
  foldNatRec_within n 0 init f κ bound hf

private theorem findLegalRec_within {n : Nat} (allowed : Vector Bool n) (rem i : Nat)
    (κ : CostsOf CsluSite) :
    (findLegalRecCosted allowed rem i).Within κ (rem * κ .visit + κ .read) := by
  induction rem generalizing i with
  | zero =>
    unfold findLegalRecCosted
    simpa only [Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .read (none : Option (Fin n)) κ
  | succ rem ih =>
    unfold findLegalRecCosted
    have hBody : (if h : i < n then
        if allowed[i] = true then CostedWith.op (σ := CsluSite) .read (some ⟨i, h⟩)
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

@[expose] def csluFirstLegalWork (κ : CostsOf CsluSite) (actCount : Nat) : Nat :=
  actCount * κ .visit + κ .read + κ .actionSelect

private theorem firstLegal_within {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) (κ : CostsOf CsluSite) :
    (firstLegalCosted mask).Within κ (csluFirstLegalWork κ maxActions.word.toNat) := by
  unfold firstLegalCosted csluFirstLegalWork
  apply bind_within'
  · exact findLegalRec_within mask.allowed maxActions.word.toNat 0 κ
  · cases (findLegalRecCosted mask.allowed maxActions.word.toNat 0).val with
    | some a => exact CostedWith.op_within .actionSelect a κ
    | none => exact CostedWith.op_within .actionSelect (⟨0, maxActions.positive⟩ : Fin maxActions.word.toNat) κ

private theorem replicateArray_within {α : Type} (n : Nat) (v : α) (κ : CostsOf CsluSite) :
    (replicateArrayCosted n v).Within κ (Library.replicate.control (κ .visit) n) := by
  unfold replicateArrayCosted
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact CostedWith.replicate_within n v κ
    · exact CostedWith.pure_within _ κ
  · dsimp only [CostSite.visit]; omega

private theorem listGet_within {α : Type} (xs : List α) (n : Nat) (κ : CostsOf CsluSite) :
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
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem insertSorted32_len (x : Binary32) (xs : List Binary32) :
    (insertSorted32Costed x xs).val.length = xs.length + 1 := by
  induction xs with
  | nil => unfold insertSorted32Costed; simp only [CostedWith.op_val, List.length_singleton, List.length_nil]
  | cons y ys ih =>
    unfold insertSorted32Costed
    simp only [CostedWith.charge_val, CostedWith.ite_val, CostedWith.pure_val, costedBind_val]
    split
    · rfl
    · simp only [List.length_cons, ih]

private theorem insertSorted32_within (x : Binary32) (xs : List Binary32) (κ : CostsOf CsluSite) :
    (insertSorted32Costed x xs).Within κ ((xs.length + 1) * κ .compare) := by
  induction xs with
  | nil =>
    unfold insertSorted32Costed
    simpa only [List.length_nil, Nat.zero_add, Nat.one_mul] using CostedWith.op_within .compare [x] κ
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
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem sort32_len (acc xs : List Binary32) :
    (sort32Costed acc xs).val.length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => unfold sort32Costed; simp only [CostedWith.op_val, List.length_nil, Nat.add_zero]
  | cons x rest ih =>
    unfold sort32Costed
    simp only [CostedWith.charge_val, costedBind_val]
    rw [ih, insertSorted32_len]
    simp only [List.length_cons]; omega

private theorem sort32_within (acc xs : List Binary32) (κ : CostsOf CsluSite) :
    (sort32Costed acc xs).Within κ
      (xs.length * (κ .visit + (acc.length + xs.length) * κ .compare) + κ .visit) := by
  induction xs generalizing acc with
  | nil =>
    unfold sort32Costed
    simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using CostedWith.op_within .visit acc κ
  | cons x rest ih =>
    unfold sort32Costed
    have hIns := insertSorted32_within x acc κ
    have hRest := ih (insertSorted32Costed x acc).val
    rw [insertSorted32_len] at hRest
    have hEq : acc.length + 1 + rest.length = acc.length + (rest.length + 1) := by omega
    rw [hEq] at hRest
    refine (CostedWith.charge_within (bind_within' hIns hRest)).mono ?_
    have hStepLe : (acc.length + 1) * κ .compare ≤
        (acc.length + (rest.length + 1)) * κ .compare :=
      Nat.mul_le_mul_right (κ .compare) (by omega)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

@[expose] def csluMedianWork (κ : CostsOf CsluSite) (len : Nat) : Nat :=
  (len * (κ .visit + len * κ .compare) + κ .visit) +
    Library.length.control (κ .visit) len + (len * κ .visit + κ .read) + κ .scalarOp

private theorem csluMedianWork_mono (κ : CostsOf CsluSite) {a b : Nat} (h : a ≤ b) :
    csluMedianWork κ a ≤ csluMedianWork κ b := by
  unfold csluMedianWork
  have hSq : a * a ≤ b * b := Nat.mul_le_mul h h
  have h1 : a * (κ .visit + a * κ .compare) ≤ b * (κ .visit + b * κ .compare) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ hSq)
  have h2 : a * κ .visit ≤ b * κ .visit := Nat.mul_le_mul_right _ h
  have h3 := Library.control_mono .length (visit := κ .visit) h
  omega

private theorem median32_within (ops : R2A2CapOps) (xs : List Binary32) (κ : CostsOf CsluSite) :
    (median32Costed ops xs).Within κ (csluMedianWork κ xs.length) := by
  unfold median32Costed csluMedianWork
  have hSort := sort32_within [] xs κ
  simp only [List.length_nil, Nat.zero_add] at hSort
  have hLenEq : (sort32Costed [] xs).val.length = xs.length := by
    simpa only [List.length_nil, Nat.zero_add] using sort32_len [] xs
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact hSort
    · apply bind_within'
      · exact CostedWith.length_within (sort32Costed [] xs).val κ
      · apply bind_within'
        · exact listGet_within (sort32Costed [] xs).val _ κ
        · cases (listGetCosted (sort32Costed [] xs).val _).val <;>
            exact CostedWith.op_within R2A2CapSite.scalarOp _ κ
  · rw [hLenEq]; dsimp only [CostSite.visit]; omega

@[expose] def csluEncodeObsWork (κ : CostsOf CsluSite) (bCfg : Acorn.R2A2Cap.Config)
    (maxTokens maxScalars : Nat) : Nat :=
  Library.replicate.control (κ .visit) (max 1 bCfg.tokenBuckets) +
    Library.foldl.work (κ .visit) maxTokens (κ .encodeToken) +
    Library.replicate.control (κ .visit) (max 1 bCfg.scalarBuckets) +
    Library.replicate.control (κ .visit) (max 1 bCfg.scalarBuckets) +
    csluFoldWork κ maxScalars (κ .encodeScalar) +
    csluFoldWork κ bCfg.obsDim (κ .encodeOut)

private theorem encodeObs_within {maxTokens maxScalars : Nat} (ops : R2A2CapOps)
    (bCfg : Acorn.R2A2Cap.Config) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf CsluSite) :
    (encodeObsCosted ops bCfg obs).Within κ (csluEncodeObsWork κ bCfg maxTokens maxScalars) := by
  unfold encodeObsCosted csluEncodeObsWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact replicateArray_within _ _ κ
    · apply bind_within'
      · exact (CostedWith.foldl_within (fun _ _ _ => CostedWith.op_within .encodeToken _ κ)).mono
          (Library.work_mono .foldl obs.tokensBounded (Nat.le_refl _))
      · apply bind_within'
        · exact replicateArray_within _ _ κ
        · apply bind_within'
          · exact replicateArray_within _ _ κ
          · apply bind_within'
            · exact foldNat_within maxScalars _ _ κ (κ .encodeScalar)
                (fun _ _ => CostedWith.op_within .encodeScalar _ κ)
            · exact foldNat_within bCfg.obsDim _ _ κ (κ .encodeOut)
                (fun _ _ => CostedWith.op_within .encodeOut _ κ)
  · dsimp only [CostSite.visit]; omega

private theorem dotWide_within (ws xs : Array Binary32) (count base : Nat) (init64 : Binary64)
    (κ : CostsOf CsluSite) :
    (dotWideCosted ws xs count base init64).Within κ (csluFoldWork κ count (κ .readoutDot)) := by
  unfold dotWideCosted
  exact foldNat_within count init64 _ κ (κ .readoutDot)
    (fun _ _ => CostedWith.op_within .readoutDot _ κ)

@[expose] def recForwardWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.memUnits
    (csluFoldWork κ cfg.sparseFanIn (κ .sparseForward) + κ .sparseForward + κ .sparseForward)

private theorem recForward_within (ops : CsluOps) (cfg : Config) (rec : RecState)
    (obs : Array Binary32) (κ : CostsOf CsluSite) :
    (recForwardCosted ops cfg rec obs).Within κ (recForwardWork κ cfg) := by
  unfold recForwardCosted recForwardWork
  dsimp only
  refine foldNat_within cfg.memUnits _ _ κ _ fun _ _ => ?_
  apply bind_within'
  · unfold recForwardUnitCosted
    dsimp only
    apply bind_within'
    · exact foldNat_within cfg.sparseFanIn _ _ κ (κ .sparseForward)
        (fun _ _ => CostedWith.op_within .sparseForward _ κ)
    · exact CostedWith.op_within .sparseForward _ κ
  · exact CostedWith.op_within .sparseForward _ κ

@[expose] def forwardBankCsluWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  let bCfg := cfg.baseCfg
  let unitWork :=
    max (csluFoldWork κ (bCfg.fanIn / 2) (κ .sparseForward) + κ .sparseForward)
      (csluFoldWork κ cfg.memUnits (κ .readoutDot) + κ .sparseForward) + κ .sparseForward
  csluFoldWork κ bCfg.bankSize unitWork

private theorem forwardBankCslu_within {w : Acorn.Wire.WireInterface} (ops : CsluOps)
    (state : CsluState w) (obs hNext : Array Binary32) (κ : CostsOf CsluSite) :
    (forwardBankCsluCosted ops state obs hNext).Within κ (forwardBankCsluWork κ state.cfg) := by
  unfold forwardBankCsluCosted forwardBankCsluWork
  dsimp only
  refine foldNat_within state.cfg.baseCfg.bankSize _ _ κ _ fun acc u => ?_
  apply bind_within'
  · refine CostedWith.ite_within
      (fun _ => by
        unfold forwardPool0UnitCosted
        dsimp only
        apply CostedWith.Within.mono
        · apply bind_within'
          · exact foldNat_within (state.cfg.baseCfg.fanIn / 2) _ _ κ (κ .sparseForward)
              (fun _ _ => CostedWith.op_within .sparseForward _ κ)
          · exact CostedWith.op_within .sparseForward _ κ
        · exact Nat.le_max_left _ _)
      (fun _ => by
        unfold forwardPool1UnitCosted
        dsimp only
        apply CostedWith.Within.mono
        · apply bind_within'
          · exact dotWide_within state.cross.gateWMem hNext state.cfg.memUnits _ _ κ
          · exact CostedWith.op_within .sparseForward _ κ
        · exact Nat.le_max_right _ _)
  · exact CostedWith.op_within .sparseForward _ κ

@[expose] def evalQValuesCsluWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  csluFoldWork κ actCount
    (csluFoldWork κ cfg.baseCfg.obsDim (κ .readoutDot) +
      csluFoldWork κ cfg.baseCfg.bankSize (κ .readoutDot) +
      csluFoldWork κ cfg.memUnits (κ .readoutDot) + κ .readoutDot)

private theorem evalQValuesCslu_within {w : Acorn.Wire.WireInterface} (ops : CsluOps)
    (state : CsluState w) (obs feats hNext : Array Binary32) (κ : CostsOf CsluSite) :
    (evalQValuesCsluCosted ops state obs feats hNext).Within κ
      (evalQValuesCsluWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold evalQValuesCsluCosted evalQValuesCsluWork
  dsimp only
  refine foldNat_within w.iface.maxActions.word.toNat _ _ κ _ fun out a => ?_
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact dotWide_within state.head.wLin obs state.cfg.baseCfg.obsDim _ _ κ
    · apply bind_within'
      · exact dotWide_within state.head.wNl feats state.cfg.baseCfg.bankSize _ _ κ
      · apply bind_within'
        · exact dotWide_within state.memHead.wMem hNext state.cfg.memUnits _ _ κ
        · exact CostedWith.op_within .readoutDot _ κ
  · omega

@[expose] def csluSelectActionRawWork (κ : CostsOf CsluSite) (actCount : Nat) : Nat :=
  csluFirstLegalWork κ actCount +
    csluFoldWork κ actCount (κ .actionSelect) +
    csluFoldWork κ actCount (κ .actionSelect) + κ .actionSelect

private theorem selectActionRaw_within {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (bCfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (rng : Acorn.Rng.Xoshiro256)
    (κ : CostsOf CsluSite) :
    (selectActionRawCosted ops bCfg qVals mask rng).Within κ
      (csluSelectActionRawWork κ w.iface.maxActions.word.toNat) := by
  unfold selectActionRawCosted csluSelectActionRawWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact firstLegal_within mask κ
    · apply bind_within'
      · exact foldNat_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
          (fun _ _ => CostedWith.op_within .actionSelect _ κ)
      · apply bind_within'
        · exact foldNat_within w.iface.maxActions.word.toNat _ _ κ (κ .actionSelect)
            (fun _ _ => CostedWith.op_within .actionSelect _ κ)
        · exact CostedWith.op_within .actionSelect _ κ
  · omega

@[expose] def csluUpdateBlockBetasWork (κ : CostsOf CsluSite) (count : Nat) : Nat :=
  csluFoldWork κ count (κ .metaBeta) + csluFoldWork κ count (κ .metaBeta) + κ .scalarOp

private theorem updateBlockBetas_within (ops : R2A2CapOps) (bCfg : Acorn.R2A2Cap.Config)
    (block : Block) (count base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (κ : CostsOf CsluSite) :
    (updateBlockBetasCosted ops bCfg block count base td xs betas hs vs).Within κ
      (csluUpdateBlockBetasWork κ count) := by
  unfold updateBlockBetasCosted csluUpdateBlockBetasWork
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNat_within count _ _ κ (κ .metaBeta)
        (fun _ _ => CostedWith.op_within .metaBeta _ κ)
    · refine CostedWith.ite_within (bound := csluFoldWork κ count (κ .metaBeta) + κ .scalarOp)
        (fun _ => bind_within'
          (foldNat_within count _ _ κ (κ .metaBeta) (fun _ _ => CostedWith.op_within .metaBeta _ κ))
          (CostedWith.op_within .scalarOp _ κ))
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
  · omega

@[expose] def updateReadoutCsluWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluUpdateBlockBetasWork κ cfg.baseCfg.obsDim +
    csluUpdateBlockBetasWork κ cfg.baseCfg.bankSize +
    csluUpdateBlockBetasWork κ cfg.memUnits +
    csluFoldWork κ cfg.baseCfg.obsDim (κ .weightUpdate) +
    csluFoldWork κ cfg.baseCfg.bankSize (κ .weightUpdate) +
    csluFoldWork κ cfg.memUnits (κ .weightUpdate) + κ .weightUpdate

private theorem updateReadoutCslu_within {actCount : Nat} (ops : CsluOps) (cfg : Config)
    (hd : ReadoutParams) (mh : MemReadout) (pr : CsluPrevRecord actCount) (td : Binary32)
    (κ : CostsOf CsluSite) :
    (updateReadoutCsluCosted ops cfg hd mh pr td).Within κ (updateReadoutCsluWork κ cfg) := by
  unfold updateReadoutCsluCosted updateReadoutCsluWork updateWeightSliceCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact updateBlockBetas_within _ _ .linear _ _ _ _ _ _ _ κ
    · apply bind_within'
      · exact updateBlockBetas_within _ _ .nonlinear _ _ _ _ _ _ _ κ
      · apply bind_within'
        · exact updateBlockBetas_within _ _ .linear _ _ _ _ _ _ _ κ
        · apply bind_within'
          · exact foldNat_within cfg.baseCfg.obsDim _ _ κ (κ .weightUpdate)
              (fun _ _ => CostedWith.op_within .weightUpdate _ κ)
          · apply bind_within'
            · exact foldNat_within cfg.baseCfg.bankSize _ _ κ (κ .weightUpdate)
                (fun _ _ => CostedWith.op_within .weightUpdate _ κ)
            · apply bind_within'
              · exact foldNat_within cfg.memUnits _ _ κ (κ .weightUpdate)
                  (fun _ _ => CostedWith.op_within .weightUpdate _ κ)
              · exact CostedWith.op_within .weightUpdate _ κ
  · omega

@[expose] def computeJPrevWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.memUnits (κ .read) +
    csluFoldWork κ (cfg.baseCfg.bankSize / 2)
      (max (κ .scalarOp) (csluFoldWork κ cfg.memUnits (κ .sparseBackprop))) +
    csluFoldWork κ cfg.memUnits (κ .sparseBackprop)

private theorem computeJPrev_within (ops : CsluOps) (cfg : Config)
    (wMem oldWNl gateWMem prevP prevQ : Array Binary32) (pa : Nat) (κ : CostsOf CsluSite) :
    (computeJPrevCosted ops cfg wMem oldWNl gateWMem prevP prevQ pa).Within κ
      (computeJPrevWork κ cfg) := by
  unfold computeJPrevCosted computeJPrevWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNat_within cfg.memUnits _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ)
    · apply bind_within'
      · refine foldNat_within (cfg.baseCfg.bankSize / 2) _ _ κ
          (max (κ .scalarOp) (csluFoldWork κ cfg.memUnits (κ .sparseBackprop))) fun _ _ => ?_
        refine CostedWith.ite_within
          (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _))
          (fun _ => (foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
            (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)).mono (Nat.le_max_right _ _))
      · exact foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
          (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
  · omega

@[expose] def updateBankBackpropWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  let bCfg := cfg.baseCfg
  let unitWork :=
    max (κ .scalarOp)
      (max (csluFoldWork κ cfg.memUnits (κ .sparseBackprop) + κ .sparseBackprop)
        (csluFoldWork κ (bCfg.fanIn / 2) (κ .sparseBackprop) + κ .sparseBackprop + κ .sparseBackprop))
  csluFoldWork κ bCfg.bankSize unitWork

private theorem updateBankBackprop_within {actCount : Nat} (ops : CsluOps) (cfg : Config)
    (sp : SparseParams) (cr : CrossExtra) (oldWNl : Array Binary32) (pr : CsluPrevRecord actCount)
    (td : Binary32) (κ : CostsOf CsluSite) :
    (updateBankBackpropCosted ops cfg sp cr oldWNl pr td).Within κ
      (updateBankBackpropWork κ cfg) := by
  unfold updateBankBackpropCosted updateBankBackpropWork
  dsimp only
  refine foldNat_within cfg.baseCfg.bankSize _ _ κ _ fun _ u => ?_
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _))
    (fun _ =>
      (CostedWith.ite_within
        (fun _ => by
          unfold updatePool1BackpropCosted
          dsimp only
          apply CostedWith.Within.mono
          · apply bind_within'
            · exact foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
                (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
            · exact CostedWith.op_within .sparseBackprop _ κ
          · exact Nat.le_max_left _ _)
        (fun _ => by
          apply CostedWith.Within.mono
          · apply bind_within'
            · unfold updatePool0BackpropCosted
              dsimp only
              apply bind_within'
              · exact foldNat_within (cfg.baseCfg.fanIn / 2) _ _ κ (κ .sparseBackprop)
                  (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
              · exact CostedWith.op_within .sparseBackprop _ κ
            · exact CostedWith.op_within .sparseBackprop _ κ
          · exact Nat.le_max_right _ _)).mono (Nat.le_max_right _ _))

@[expose] def l2ProjectMatrixWork (κ : CostsOf CsluSite) (rows cols : Nat) : Nat :=
  csluFoldWork κ rows
    (csluFoldWork κ cols (κ .sparseBackprop) +
      max (csluFoldWork κ cols (κ .sparseBackprop)) (κ .scalarOp))

private theorem l2ProjectMatrix_within (ops : CsluOps) (rows cols : Nat) (maxNorm : Binary32)
    (w : Array Binary32) (κ : CostsOf CsluSite) :
    (l2ProjectMatrixCosted ops rows cols maxNorm w).Within κ (l2ProjectMatrixWork κ rows cols) := by
  unfold l2ProjectMatrixCosted l2ProjectMatrixWork l2ProjectRowCosted
  dsimp only
  refine foldNat_within rows _ _ κ _ fun arr i => ?_
  apply bind_within'
  · exact foldNat_within cols _ _ κ (κ .sparseBackprop)
      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
  · refine CostedWith.ite_within
      (fun _ => (foldNat_within cols _ _ κ (κ .sparseBackprop)
        (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)).mono (Nat.le_max_left _ _))
      (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_right _ _))

@[expose] def recLearnCoreWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  let h := cfg.memUnits
  let nW := h * cfg.sparseFanIn
  csluFoldWork κ h (κ .sparseBackprop) +
    csluFoldWork κ h (κ .sparseBackprop) +
    csluFoldWork κ nW (κ .sparseBackprop) +
    csluFoldWork κ nW (κ .sparseBackprop) +
    csluFoldWork κ h (κ .sparseBackprop) +
    csluFoldWork κ h (κ .sparseBackprop) +
    csluFoldWork κ nW (κ .sparseBackprop) +
    csluFoldWork κ nW (κ .sparseBackprop) +
    l2ProjectMatrixWork κ h cfg.sparseFanIn +
    l2ProjectMatrixWork κ h cfg.sparseFanIn + κ .sparseBackprop

private theorem recLearnCore_within (ops : CsluOps) (cfg : Config) (rec : RecState)
    (jPrev : Array Binary32) (td : Binary32) (κ : CostsOf CsluSite) :
    (recLearnCoreCosted ops cfg rec jPrev td).Within κ (recLearnCoreWork κ cfg) := by
  unfold recLearnCoreCosted recLearnBiasVecCosted recLearnMatCosted applyParamSliceCosted
    recLearnCoreWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
        (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
    · apply bind_within'
      · exact foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
          (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
      · apply bind_within'
        · exact foldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
            (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
        · apply bind_within'
          · exact foldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
              (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
          · apply bind_within'
            · exact foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
                (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
            · apply bind_within'
              · exact foldNat_within cfg.memUnits _ _ κ (κ .sparseBackprop)
                  (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
              · apply bind_within'
                · exact foldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
                    (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
                · apply bind_within'
                  · exact foldNat_within (cfg.memUnits * cfg.sparseFanIn) _ _ κ (κ .sparseBackprop)
                      (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
                  · apply bind_within'
                    · exact l2ProjectMatrix_within ops cfg.memUnits cfg.sparseFanIn _ _ κ
                    · apply bind_within'
                      · exact l2ProjectMatrix_within ops cfg.memUnits cfg.sparseFanIn _ _ κ
                      · exact CostedWith.op_within .sparseBackprop _ κ
  · omega

@[expose] def recLearnWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.memUnits (κ .read) + max (recLearnCoreWork κ cfg) (κ .scalarOp)

private theorem recLearn_within (ops : CsluOps) (cfg : Config) (rec : RecState)
    (jPrev : Array Binary32) (td : Binary32) (κ : CostsOf CsluSite) :
    (recLearnCosted ops cfg rec jPrev td).Within κ (recLearnWork κ cfg) := by
  unfold recLearnCosted anyNonZeroCosted recLearnWork
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
    (fun _ => by
      apply bind_within'
      · exact foldNat_within cfg.memUnits _ _ κ (κ .read)
          (fun _ _ => CostedWith.op_within .read _ κ)
      · exact CostedWith.ite_within
          (fun _ => (recLearnCore_within ops cfg rec jPrev td κ).mono (Nat.le_max_left _ _))
          (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_right _ _)))

@[expose] def proposerUpdateLearnWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.baseCfg.obsDim (κ .utilUpdate) + κ .utilUpdate

private theorem proposerUpdateLearn_within (ops : CsluOps) (pOps : ProposerOps) (cfg : Config)
    (prop : ProposerState) (pa : Nat) (td : Binary32) (prevObs : Array Binary32)
    (κ : CostsOf CsluSite) :
    (proposerUpdateLearnCosted ops pOps cfg prop pa td prevObs).Within κ
      (proposerUpdateLearnWork κ cfg) := by
  unfold proposerUpdateLearnCosted proposerUpdateLearnWork
  apply bind_within'
  · exact foldNat_within cfg.baseCfg.obsDim _ _ κ (κ .utilUpdate)
      (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
  · exact CostedWith.op_within .utilUpdate _ κ

@[expose] def learnFromPrevCsluWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  computeJPrevWork κ cfg +
    proposerUpdateLearnWork κ cfg +
    updateReadoutCsluWork κ cfg +
    updateBankBackpropWork κ cfg +
    recLearnWork κ cfg + κ .scalarOp

private theorem learnFromPrevCslu_within {w : Acorn.Wire.WireInterface} (ops : CsluOps)
    (pOps : ProposerOps) (state : CsluState w) (pr : CsluPrevRecord w.iface.maxActions.word.toNat)
    (rewNorm qAct : Binary32) (κ : CostsOf CsluSite) :
    (learnFromPrevCsluCosted ops pOps state pr rewNorm qAct).Within κ
      (learnFromPrevCsluWork κ state.cfg) := by
  unfold learnFromPrevCsluCosted learnFromPrevCsluWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact computeJPrev_within ops state.cfg _ _ _ _ _ _ κ
    · apply bind_within'
      · exact proposerUpdateLearn_within ops pOps state.cfg _ _ _ _ κ
      · apply bind_within'
        · exact updateReadoutCslu_within ops state.cfg state.head state.memHead pr _ κ
        · apply bind_within'
          · exact updateBankBackprop_within ops state.cfg _ _ _ pr _ κ
          · apply bind_within'
            · exact recLearn_within ops state.cfg _ _ _ κ
            · exact CostedWith.op_within .scalarOp _ κ
  · omega

@[expose] def recAdvanceTracesWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.memUnits
    (csluFoldWork κ cfg.sparseFanIn (κ .sparseBackprop) + κ .sparseBackprop) + κ .sparseBackprop

private theorem recAdvanceTraces_within (ops : CsluOps) (cfg : Config) (rec : RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (κ : CostsOf CsluSite) :
    (recAdvanceTracesCosted ops cfg rec obs fwdG fwdV fwdHNext).Within κ
      (recAdvanceTracesWork κ cfg) := by
  unfold recAdvanceTracesCosted recAdvanceTracesWork
  dsimp only
  apply bind_within'
  · refine foldNat_within cfg.memUnits _ _ κ _ fun _ _ => ?_
    apply bind_within'
    · unfold recAdvanceUnitTracesCosted
      dsimp only
      exact foldNat_within cfg.sparseFanIn _ _ κ (κ .sparseBackprop)
        (fun _ _ => CostedWith.op_within .sparseBackprop _ κ)
    · exact CostedWith.op_within .sparseBackprop _ κ
  · exact CostedWith.op_within .sparseBackprop _ κ

@[expose] def pickGBcastWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.memUnits (κ .read) + κ .scalarOp

private theorem pickGBcast_within (cfg : Config) (recUtil fwdG : Array Binary32)
    (κ : CostsOf CsluSite) :
    (pickGBcastCosted cfg recUtil fwdG).Within κ (pickGBcastWork κ cfg) := by
  unfold pickGBcastCosted pickGBcastWork
  apply bind_within'
  · exact foldNat_within cfg.memUnits _ _ κ (κ .read)
      (fun _ _ => CostedWith.op_within .read _ κ)
  · cases (foldNatCosted cfg.memUnits (none : Option (Nat × Binary32)) _).val <;>
      exact CostedWith.op_within .scalarOp _ κ

@[expose] def proposerAdvanceTracesWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.baseCfg.obsDim (κ .utilUpdate) + κ .utilUpdate

private theorem proposerAdvanceTraces_within (ops : CsluOps) (cfg : Config)
    (prop : ProposerState) (obs : Array Binary32) (gBcast : Binary32) (κ : CostsOf CsluSite) :
    (proposerAdvanceTracesCosted ops cfg prop obs gBcast).Within κ
      (proposerAdvanceTracesWork κ cfg) := by
  unfold proposerAdvanceTracesCosted proposerAdvanceTracesWork
  dsimp only
  apply bind_within'
  · exact foldNat_within cfg.baseCfg.obsDim _ _ κ (κ .utilUpdate)
      (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
  · exact CostedWith.op_within .utilUpdate _ κ

@[expose] def updateBankUtilitiesCsluWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) :
    Nat :=
  csluFoldWork κ cfg.memUnits (κ .read) +
    csluFoldWork κ cfg.baseCfg.bankSize (csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate) +
    κ .utilUpdate

private theorem updateBankUtilitiesCslu_within (cfg : Config) (actCount : Nat)
    (wNl feats hCur : Array Binary32) (stats : UnitStats) (κ : CostsOf CsluSite) :
    (updateBankUtilitiesCsluCosted cfg actCount wNl feats hCur stats).Within κ
      (updateBankUtilitiesCsluWork κ cfg actCount) := by
  unfold updateBankUtilitiesCsluCosted updateBankUtilitiesCsluWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNat_within cfg.memUnits _ _ κ (κ .read)
        (fun _ _ => CostedWith.op_within .read _ κ)
    · apply bind_within'
      · refine foldNat_within cfg.baseCfg.bankSize _ _ κ
          (csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate) fun _ _ => ?_
        apply bind_within'
        · exact foldNat_within actCount _ _ κ (κ .utilUpdate)
            (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
        · exact CostedWith.op_within .utilUpdate _ κ
      · exact CostedWith.op_within .utilUpdate _ κ
  · omega

@[expose] def findBankPoolVictimWork (κ : CostsOf CsluSite) (count actCount : Nat) : Nat :=
  csluFoldWork κ count (csluFoldWork κ actCount (κ .gtVictim) + κ .gtVictim) +
    Library.toList.control (κ .visit) count +
    csluMedianWork κ count +
    Library.toList.control (κ .visit) count +
    csluMedianWork κ count +
    csluFoldWork κ count (κ .gtVictim) + κ .scalarOp

private theorem findBankPoolVictim_within (ops : CsluOps) (cfg : Config) (actCount uStart count : Nat)
    (betaNl : Array Binary32) (stats : UnitStats) (κ : CostsOf CsluSite) :
    (findBankPoolVictimCosted ops cfg actCount uStart count betaNl stats).Within κ
      (findBankPoolVictimWork κ count actCount) := by
  unfold findBankPoolVictimCosted findBankPoolVictimWork
  dsimp only
  have hSz : ∀ (rem i : Nat) (acc : Array Binary32 × Array Binary32),
      let r := (foldNatRecCosted rem i acc fun (mA, pU) idx =>
        CostedWith.bind
          (foldNatCosted actCount Binary32.zero fun s a =>
            CostedWith.op (σ := CsluSite) .gtVictim
              (admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * cfg.baseCfg.bankSize + (uStart + idx)))))))
          fun sumA =>
            CostedWith.op .gtVictim
              (mA.push (admitNonneg32 (sumA.div (Binary32.ofUInt64 (max 1 actCount).toUInt64))),
                pU.push (getB32 stats.rankUtil (uStart + idx)))).val
      r.1.size = acc.1.size + rem ∧ r.2.size = acc.2.size + rem := by
    intro rem
    induction rem with
    | zero =>
      intro i acc
      unfold foldNatRecCosted
      simp only [CostedWith.op_val, Nat.add_zero, and_self]
    | succ rem ih =>
      intro i acc
      unfold foldNatRecCosted
      dsimp only
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      have hNext := ih (i + 1)
        (acc.1.push (admitNonneg32 ((foldNatCosted actCount Binary32.zero fun s a =>
            CostedWith.op (σ := CsluSite) .gtVictim
              (admitNonneg32 (s.add (stepSize32 (getB32 betaNl (a * cfg.baseCfg.bankSize + (uStart + i))))))).val.div
          (Binary32.ofUInt64 (max 1 actCount).toUInt64))),
          acc.2.push (getB32 stats.rankUtil (uStart + i)))
      dsimp only at hNext
      rw [Array.size_push, Array.size_push] at hNext
      omega
  obtain ⟨hSz1, hSz2⟩ := hSz count 0 (Array.mkEmpty count, Array.mkEmpty count)
  dsimp only at hSz1 hSz2
  have hE : (Array.mkEmpty (α := Binary32) count).size = 0 := rfl
  rw [hE, Nat.zero_add] at hSz1 hSz2
  apply CostedWith.Within.mono
  · apply bind_within'
    · refine foldNat_within count _ _ κ (csluFoldWork κ actCount (κ .gtVictim) + κ .gtVictim)
        fun _ _ => ?_
      apply bind_within'
      · exact foldNat_within actCount _ _ κ (κ .gtVictim)
          (fun _ _ => CostedWith.op_within .gtVictim _ κ)
      · exact CostedWith.op_within .gtVictim _ κ
    · apply bind_within'
      · exact CostedWith.arrayToList_within _ κ
      · apply bind_within'
        · exact median32_within (r2a2OpsFor ops cfg) _ κ
        · apply bind_within'
          · exact CostedWith.arrayToList_within _ κ
          · apply bind_within'
            · exact median32_within (r2a2OpsFor ops cfg) _ κ
            · apply bind_within'
              · exact foldNat_within count _ _ κ (κ .gtVictim)
                  (fun _ _ => CostedWith.op_within .gtVictim _ κ)
              · exact CostedWith.op_within .scalarOp _ κ
  · have hS1 : (foldNatCosted count (Array.mkEmpty count, Array.mkEmpty count) _).val.1.size = count := hSz1
    have hS2 : (foldNatCosted count (Array.mkEmpty count, Array.mkEmpty count) _).val.2.size = count := hSz2
    dsimp only [CostSite.visit]
    rw [CostedWith.arrayToList_val, Array.length_toList, CostedWith.arrayToList_val,
      Array.length_toList, hS1, hS2]
    omega

@[expose] def replaceGtHeadWork (κ : CostsOf CsluSite) (actCount : Nat) : Nat :=
  csluFoldWork κ actCount (κ .gtReplace) + κ .gtReplace

private theorem replaceGtHead_within (ops : R2A2CapOps) (bCfg : Acorn.R2A2Cap.Config)
    (actCount u : Nat) (fm : Binary32) (hd : ReadoutParams) (κ : CostsOf CsluSite) :
    (replaceGtHeadCosted ops bCfg actCount u fm hd).Within κ (replaceGtHeadWork κ actCount) := by
  unfold replaceGtHeadCosted replaceGtHeadWork
  dsimp only
  apply bind_within'
  · exact foldNat_within actCount _ _ κ (κ .gtReplace)
      (fun _ _ => CostedWith.op_within .gtReplace _ κ)
  · exact CostedWith.op_within .gtReplace _ κ

@[expose] def resetPool1UnitWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  csluFoldWork κ actCount (κ .gtReplace) +
    csluFoldWork κ actCount (κ .gtReplace) +
    csluFoldWork κ cfg.memUnits (κ .gtReplace) + κ .gtReplace

private theorem resetPool1Unit_within (ops : CsluOps) (cfg : Config) (actCount u : Nat)
    (urRng : Acorn.Rng.Xoshiro256) (hd : ReadoutParams) (sp : SparseParams) (cr : CrossExtra)
    (prop : ProposerState) (κ : CostsOf CsluSite) :
    (resetPool1UnitCosted ops cfg actCount u urRng hd sp cr prop).Within κ
      (resetPool1UnitWork κ cfg actCount) := by
  unfold resetPool1UnitCosted resetPool1UnitWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNat_within actCount _ _ κ (κ .gtReplace)
        (fun _ _ => CostedWith.op_within .gtReplace _ κ)
    · apply bind_within'
      · exact foldNat_within actCount _ _ κ (κ .gtReplace)
          (fun _ _ => CostedWith.op_within .gtReplace _ κ)
      · apply bind_within'
        · exact foldNat_within cfg.memUnits _ _ κ (κ .gtReplace)
            (fun _ _ => by split <;> exact CostedWith.op_within .gtReplace _ κ)
        · exact CostedWith.op_within .gtReplace _ κ
  · omega

@[expose] def replaceGtSparseWork (κ : CostsOf CsluSite) (bCfg : Acorn.R2A2Cap.Config) : Nat :=
  csluFoldWork κ (bCfg.fanIn / 2) (κ .gtReplace) + κ .gtReplace

private theorem replaceGtSparse_within (ops : R2A2CapOps) (bCfg : Acorn.R2A2Cap.Config)
    (u : Nat) (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) (κ : CostsOf CsluSite) :
    (replaceGtSparseCosted ops bCfg u sp rng).Within κ (replaceGtSparseWork κ bCfg) := by
  unfold replaceGtSparseCosted replaceGtSparseWork
  dsimp only
  apply bind_within'
  · exact foldNat_within (bCfg.fanIn / 2) _ _ κ (κ .gtReplace)
      (fun _ _ => CostedWith.op_within .gtReplace _ κ)
  · exact CostedWith.op_within .gtReplace _ κ

@[expose] def runBankGtPoolWork (κ : CostsOf CsluSite) (cfg : Config) (count actCount : Nat) :
    Nat :=
  findBankPoolVictimWork κ count actCount +
    replaceGtHeadWork κ actCount +
    max (resetPool1UnitWork κ cfg actCount) (replaceGtSparseWork κ cfg.baseCfg + κ .gtReplace) +
    κ .gtReplace + κ .scalarOp

private theorem runBankGtPool_within {w : Acorn.Wire.WireInterface} (ops : CsluOps)
    (state : CsluState w) (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (κ : CostsOf CsluSite) :
    (runBankGtPoolCosted ops state uStart count accrual isCross).Within κ
      (runBankGtPoolWork κ state.cfg count w.iface.maxActions.word.toNat) := by
  unfold runBankGtPoolCosted runBankGtPoolWork
  dsimp only
  refine CostedWith.ite_within
    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
    (fun _ => ?_)
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact findBankPoolVictim_within ops state.cfg w.iface.maxActions.word.toNat uStart count _ _ κ
    · cases (findBankPoolVictimCosted ops state.cfg w.iface.maxActions.word.toNat uStart count
          state.head.betaNl state.stats).val with
      | none =>
        exact (CostedWith.op_within .scalarOp _ κ).mono
          (show κ .scalarOp ≤ replaceGtHeadWork κ w.iface.maxActions.word.toNat +
            max (resetPool1UnitWork κ state.cfg w.iface.maxActions.word.toNat)
              (replaceGtSparseWork κ state.cfg.baseCfg + κ .gtReplace) +
            κ .gtReplace + κ .scalarOp by omega)
      | some u =>
        apply CostedWith.Within.mono
        · apply bind_within'
          · exact replaceGtHead_within _ state.cfg.baseCfg w.iface.maxActions.word.toNat u _ _ κ
          · apply bind_within'
            · refine CostedWith.ite_within
                (fun _ => (resetPool1Unit_within ops state.cfg w.iface.maxActions.word.toNat u _ _ _ _ _ κ).mono
                  (Nat.le_max_left _ _))
                (fun _ => by
                  apply CostedWith.Within.mono
                  · apply bind_within'
                    · exact replaceGtSparse_within _ state.cfg.baseCfg u _ _ κ
                    · exact CostedWith.op_within .gtReplace _ κ
                  · exact Nat.le_max_right _ _)
            · exact CostedWith.op_within .gtReplace _ κ
        · omega
  · omega

@[expose] def proposerRefreshScoresWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) :
    Nat :=
  let obsDim := cfg.baseCfg.obsDim
  let topN := min obsDim csluTopChansK
  let varN := min obsDim csluTopVarK
  csluFoldWork κ obsDim (csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate) +
    Library.replicate.control (κ .visit) topN +
    Library.replicate.control (κ .visit) topN +
    Library.replicate.control (κ .visit) varN +
    Library.replicate.control (κ .visit) varN +
    csluFoldWork κ obsDim
      (csluFoldWork κ actCount (κ .utilUpdate) +
        (csluFoldWork κ topN (κ .compare) + κ .scalarOp) +
        (csluFoldWork κ varN (κ .compare) + κ .scalarOp) + κ .utilUpdate) +
    csluFoldWork κ varN (κ .read) + κ .utilUpdate

private theorem insertTopK_within (topN obsDim : Nat) (isVar : Bool) (idxs : Array Nat)
    (vals : Array Binary32) (ch : Nat) (score : Binary32) (κ : CostsOf CsluSite) :
    (insertTopKCosted topN obsDim isVar idxs vals ch score).Within κ
      (csluFoldWork κ topN (κ .compare) + κ .scalarOp) := by
  unfold insertTopKCosted
  apply bind_within'
  · exact foldNat_within topN _ _ κ (κ .compare) (fun _ _ => CostedWith.op_within .compare _ κ)
  · exact CostedWith.op_within .scalarOp _ κ

private theorem proposerRefreshScores_within (pOps : ProposerOps) (cfg : Config) (actCount : Nat)
    (wLin : Array Binary32) (prop : ProposerState) (κ : CostsOf CsluSite) :
    (proposerRefreshScoresCosted pOps cfg actCount wLin prop).Within κ
      (proposerRefreshScoresWork κ cfg actCount) := by
  unfold proposerRefreshScoresCosted proposerRefreshScoresWork computeMaxLinCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · refine foldNat_within cfg.baseCfg.obsDim _ _ κ
        (csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate) fun _ _ => ?_
      apply bind_within'
      · exact foldNat_within actCount _ _ κ (κ .utilUpdate)
          (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
      · exact CostedWith.op_within .utilUpdate _ κ
    · apply bind_within'
      · exact replicateArray_within _ _ κ
      · apply bind_within'
        · exact replicateArray_within _ _ κ
        · apply bind_within'
          · exact replicateArray_within _ _ κ
          · apply bind_within'
            · exact replicateArray_within _ _ κ
            · apply bind_within'
              · refine foldNat_within cfg.baseCfg.obsDim _ _ κ
                  (csluFoldWork κ actCount (κ .utilUpdate) +
                    (csluFoldWork κ (min cfg.baseCfg.obsDim csluTopChansK) (κ .compare) + κ .scalarOp) +
                    (csluFoldWork κ (min cfg.baseCfg.obsDim csluTopVarK) (κ .compare) + κ .scalarOp) +
                    κ .utilUpdate) fun _ _ => ?_
                apply CostedWith.Within.mono
                · apply bind_within'
                  · exact foldNat_within actCount _ _ κ (κ .utilUpdate)
                      (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
                  · apply bind_within'
                    · exact insertTopK_within _ _ _ _ _ _ _ κ
                    · apply bind_within'
                      · exact insertTopK_within _ _ _ _ _ _ _ κ
                      · exact CostedWith.op_within .utilUpdate _ κ
                · omega
              · apply bind_within'
                · exact foldNat_within (min cfg.baseCfg.obsDim csluTopVarK) _ _ κ (κ .read)
                    (fun _ _ => CostedWith.op_within .read _ κ)
                · exact CostedWith.op_within .utilUpdate _ κ
  · omega

@[expose] def proposerTopMissingWork (κ : CostsOf CsluSite) (count : Nat) : Nat :=
  csluFoldWork κ 16 (max (κ .read) (csluFoldWork κ count (κ .read) + κ .compare))

private theorem proposerTopMissing_within (prop : ProposerState) (existing : Array Nat)
    (base count : Nat) (minScore : Binary32) (κ : CostsOf CsluSite) :
    (proposerTopMissingCosted prop existing base count minScore).Within κ
      (proposerTopMissingWork κ count) := by
  unfold proposerTopMissingCosted proposerTopMissingWork containsInSliceCosted
  dsimp only
  have hLe : min 16 prop.scores.topChans.size ≤ 16 := Nat.min_le_left _ _
  refine (foldNat_within (min 16 prop.scores.topChans.size) _ _ κ
    (max (κ .read) (csluFoldWork κ count (κ .read) + κ .compare)) fun picked? k => ?_).mono ?_
  · cases picked? with
    | some _ => exact (CostedWith.op_within .read _ κ).mono (Nat.le_max_left _ _)
    | none =>
      refine CostedWith.ite_within
        (fun _ => (CostedWith.op_within .compare _ κ).mono
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)))
        (fun _ => by
          apply CostedWith.Within.mono
          · apply bind_within'
            · exact foldNat_within count _ _ κ (κ .read) (fun _ _ => CostedWith.op_within .read _ κ)
            · exact CostedWith.op_within .compare _ κ
          · exact Nat.le_max_right _ _)
  · unfold csluFoldWork
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hLe) _

@[expose] def recSlotRewireBatchWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ (min 4 cfg.memUnits)
    (proposerTopMissingWork κ cfg.sparseFanIn +
      (csluFoldWork κ (min cfg.sparseFanIn cfg.adaptSlots) (κ .gtVictim) + κ .scalarOp) +
      max (κ .scalarOp) (κ .gtReplace))

private theorem recSlotRewireBatch_within (pOps : ProposerOps) (cfg : Config) (stepCount : Nat)
    (rec : RecState) (prop : ProposerState) (κ : CostsOf CsluSite) :
    (recSlotRewireBatchCosted pOps cfg stepCount rec prop).Within κ
      (recSlotRewireBatchWork κ cfg) := by
  unfold recSlotRewireBatchCosted recSlotRewireBatchWork
  dsimp only
  refine foldNat_within (min 4 cfg.memUnits) _ _ κ _ fun cur bi => ?_
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact proposerTopMissing_within prop cur.wiring.inIdx _ cfg.sparseFanIn _ κ
    · cases (proposerTopMissingCosted prop cur.wiring.inIdx _ cfg.sparseFanIn _).val with
      | none =>
        exact (CostedWith.op_within .scalarOp cur κ).mono
          (show κ .scalarOp ≤ (csluFoldWork κ (min cfg.sparseFanIn cfg.adaptSlots) (κ .gtVictim) + κ .scalarOp) +
            max (κ .scalarOp) (κ .gtReplace) by
            have := Nat.le_max_left (κ .scalarOp) (κ .gtReplace); omega)
      | some newCh =>
        unfold findRewireSlotCosted
        dsimp only
        apply bind_within'
        · apply bind_within'
          · exact foldNat_within (min cfg.sparseFanIn cfg.adaptSlots) _ _ κ (κ .gtVictim)
              (fun _ _ => CostedWith.op_within .gtVictim _ κ)
          · exact CostedWith.op_within .scalarOp _ κ
        · cases (CostedWith.bind
            (foldNatCosted (min cfg.sparseFanIn cfg.adaptSlots) (none : Option (Nat × Int)) _) _).val with
          | none => exact (CostedWith.op_within .scalarOp cur κ).mono (Nat.le_max_left _ _)
          | some k => exact (CostedWith.op_within .gtReplace _ κ).mono (Nat.le_max_right _ _)
  · omega

@[expose] def recSlotAndCrossGtWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  csluFoldWork κ (cfg.memUnits * cfg.sparseFanIn) (κ .utilUpdate) + κ .utilUpdate +
    proposerRefreshScoresWork κ cfg actCount +
    recSlotRewireBatchWork κ cfg +
    csluFoldWork κ (cfg.baseCfg.bankSize / 2) (κ .gtReplace) +
    κ .gtReplace + κ .scalarOp + κ .scalarOp + κ .scalarOp

private theorem recSlotAndCrossGt_within {w : Acorn.Wire.WireInterface} (pOps : ProposerOps)
    (state : CsluState w) (κ : CostsOf CsluSite) :
    (recSlotAndCrossGtStepCosted pOps state).Within κ
      (recSlotAndCrossGtWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold recSlotAndCrossGtStepCosted recSlotAndCrossGtWork updateSlotUtilitiesCosted
    crossBindPool1Costed
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · apply bind_within'
      · exact foldNat_within (state.cfg.memUnits * state.cfg.sparseFanIn) _ _ κ (κ .utilUpdate)
          (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
      · exact CostedWith.op_within .utilUpdate _ κ
    · refine CostedWith.ite_within
        (bound := proposerRefreshScoresWork κ state.cfg w.iface.maxActions.word.toNat +
          recSlotRewireBatchWork κ state.cfg +
          csluFoldWork κ (state.cfg.baseCfg.bankSize / 2) (κ .gtReplace) +
          κ .gtReplace + κ .scalarOp + κ .scalarOp + κ .scalarOp)
        (fun _ => by
          apply CostedWith.Within.mono
          · apply bind_within'
            · exact proposerRefreshScores_within pOps state.cfg w.iface.maxActions.word.toNat _ _ κ
            · apply bind_within'
              · refine CostedWith.ite_within
                  (bound := recSlotRewireBatchWork κ state.cfg + κ .scalarOp)
                  (fun _ => (recSlotRewireBatch_within pOps state.cfg state.stepCount _ _ κ).mono
                    (Nat.le_add_right _ _))
                  (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
              · apply bind_within'
                · refine CostedWith.ite_within
                    (bound := csluFoldWork κ (state.cfg.baseCfg.bankSize / 2) (κ .gtReplace) +
                      κ .scalarOp)
                    (fun _ => CostedWith.ite_within
                      (fun _ => (foldNat_within (state.cfg.baseCfg.bankSize / 2) _ _ κ (κ .gtReplace)
                        (fun _ _ => CostedWith.op_within .gtReplace _ κ)).mono (Nat.le_add_right _ _))
                      (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _)))
                    (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_add_left _ _))
                · exact CostedWith.op_within .gtReplace _ κ
          · omega)
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
  · omega

@[expose] def updateRecUnitStatsWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  csluFoldWork κ cfg.memUnits
    (csluFoldWork κ actCount (κ .utilUpdate) +
      csluFoldWork κ (cfg.baseCfg.bankSize / 2)
        (csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate + κ .scalarOp) +
      κ .utilUpdate) + κ .utilUpdate

private theorem updateRecUnitStats_within (cfg : Config) (actCount : Nat) (rec : RecState)
    (wMem wNl gateWMem : Array Binary32) (κ : CostsOf CsluSite) :
    (updateRecUnitStatsCosted cfg actCount rec wMem wNl gateWMem).Within κ
      (updateRecUnitStatsWork κ cfg actCount) := by
  unfold updateRecUnitStatsCosted updateRecUnitStatsWork computeRecUnitOutWeightCosted
  dsimp only
  apply bind_within'
  · refine foldNat_within cfg.memUnits _ _ κ _ fun _ i => ?_
    apply CostedWith.Within.mono
    · apply bind_within'
      · apply bind_within'
        · exact foldNat_within actCount _ _ κ (κ .utilUpdate)
            (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
        · refine foldNat_within (cfg.baseCfg.bankSize / 2) _ _ κ
            (csluFoldWork κ actCount (κ .utilUpdate) + κ .utilUpdate + κ .scalarOp) fun _ _ => ?_
          refine CostedWith.ite_within
            (fun _ => by
              apply CostedWith.Within.mono
              · apply bind_within'
                · exact foldNat_within actCount _ _ κ (κ .utilUpdate)
                    (fun _ _ => CostedWith.op_within .utilUpdate _ κ)
                · exact CostedWith.op_within .utilUpdate _ κ
              · omega)
            (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
      · exact CostedWith.op_within .utilUpdate _ κ
    · omega
  · exact CostedWith.op_within .utilUpdate _ κ

@[expose] def findDeadRecVictimWork (κ : CostsOf CsluSite) (cfg : Config) : Nat :=
  csluFoldWork κ cfg.memUnits (κ .gtVictim) +
    Library.toList.control (κ .visit) cfg.memUnits +
    csluMedianWork κ cfg.memUnits +
    csluFoldWork κ cfg.memUnits (κ .gtVictim) + κ .scalarOp

private theorem findDeadRecVictim_within (ops : CsluOps) (cfg : Config) (dyn : RecDyn) (parity : Nat)
    (κ : CostsOf CsluSite) :
    (findDeadRecVictimCosted ops cfg dyn parity).Within κ (findDeadRecVictimWork κ cfg) := by
  unfold findDeadRecVictimCosted findDeadRecVictimWork
  dsimp only
  have hSz : ∀ (rem j : Nat) (acc : Array Binary32 × Binary32),
      (foldNatRecCosted rem j acc fun (arr, pMax) i =>
        let next :=
          if (i % 2 == parity) = true then
            let u := admitNonneg32 (getB32 dyn.recUtil i)
            let pm := if pMax.less u = true then u else pMax
            (arr.push u, pm)
          else (arr, pMax)
        CostedWith.op (σ := CsluSite) .gtVictim next).val.1.size ≤ acc.1.size + rem := by
    intro rem
    induction rem with
    | zero => intro j acc; unfold foldNatRecCosted; simp only [CostedWith.op_val, Nat.add_zero]; exact Nat.le_refl _
    | succ rem ih =>
      intro j acc
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      refine Nat.le_trans (ih (j + 1) _) ?_
      dsimp only
      split
      · simp only [Array.size_push]; omega
      · dsimp only; omega
  have hPoolSz : (foldNatCosted cfg.memUnits (Array.mkEmpty (cfg.memUnits / 2), Binary32.zero)
      fun (arr, pMax) i =>
        let next :=
          if (i % 2 == parity) = true then
            let u := admitNonneg32 (getB32 dyn.recUtil i)
            let pm := if pMax.less u = true then u else pMax
            (arr.push u, pm)
          else (arr, pMax)
        CostedWith.op (σ := CsluSite) .gtVictim next).val.1.size ≤ cfg.memUnits := by
    have h := hSz cfg.memUnits 0 (Array.mkEmpty (cfg.memUnits / 2), Binary32.zero)
    have hE : (Array.mkEmpty (α := Binary32) (cfg.memUnits / 2)).size = 0 := rfl
    rw [hE, Nat.zero_add] at h
    exact h
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact foldNat_within cfg.memUnits _ _ κ (κ .gtVictim)
        (fun _ _ => CostedWith.op_within .gtVictim _ κ)
    · apply bind_within'
      · exact CostedWith.arrayToList_within _ κ
      · apply bind_within'
        · exact median32_within (r2a2OpsFor ops cfg) _ κ
        · apply bind_within'
          · exact foldNat_within cfg.memUnits _ _ κ (κ .gtVictim)
              (fun _ _ => CostedWith.op_within .gtVictim _ κ)
          · exact CostedWith.op_within .scalarOp _ κ
  · have hToList := Library.control_mono .toList (visit := κ .visit) hPoolSz
    have hLenLe : (CostedWith.arrayToList (σ := CsluSite)
        (foldNatCosted cfg.memUnits (Array.mkEmpty (cfg.memUnits / 2), Binary32.zero)
          fun (arr, pMax) i =>
            let next :=
              if (i % 2 == parity) = true then
                let u := admitNonneg32 (getB32 dyn.recUtil i)
                let pm := if pMax.less u = true then u else pMax
                (arr.push u, pm)
              else (arr, pMax)
            CostedWith.op (σ := CsluSite) .gtVictim next).val.1).val.length ≤ cfg.memUnits := by
      rw [CostedWith.arrayToList_val, Array.length_toList]
      exact hPoolSz
    have hMed := csluMedianWork_mono κ hLenLe
    dsimp only [CostSite.visit]
    have hA : csluFoldWork κ cfg.memUnits (κ .gtVictim) +
        (Library.toList.control (κ .visit) _ +
          (csluMedianWork κ _ + (csluFoldWork κ cfg.memUnits (κ .gtVictim) + κ .scalarOp))) ≤
        csluFoldWork κ cfg.memUnits (κ .gtVictim) +
          (Library.toList.control (κ .visit) cfg.memUnits +
            (csluMedianWork κ cfg.memUnits +
              (csluFoldWork κ cfg.memUnits (κ .gtVictim) + κ .scalarOp))) :=
      Nat.add_le_add_left (Nat.add_le_add hToList (Nat.add_le_add hMed (Nat.le_refl _))) _
    exact Nat.le_trans hA (by omega)

@[expose] def recResetUnitWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  (csluFoldWork κ actCount (κ .gtReplace) +
    csluFoldWork κ actCount (κ .gtReplace) +
    csluFoldWork κ actCount (κ .gtReplace) + κ .gtReplace + κ .scalarOp) +
  (csluFoldWork κ cfg.sparseFanIn (κ .gtReplace) + κ .gtReplace) +
  (csluFoldWork κ (min cfg.sparseFanIn cfg.adaptSlots)
    (proposerTopMissingWork κ cfg.sparseFanIn + max (κ .scalarOp) (κ .gtReplace)) + κ .gtReplace) +
  κ .gtReplace

private theorem recResetUnit_within (ops : CsluOps) (cfg : Config) (actCount victim : Nat)
    (baseSeed : UInt64) (wBias : Array Binary32) (memHd : MemReadout) (rec : RecState)
    (prop : ProposerState) (κ : CostsOf CsluSite) :
    (recResetUnitCosted ops cfg actCount victim baseSeed wBias memHd rec prop).Within κ
      (recResetUnitWork κ cfg actCount) := by
  unfold recResetUnitCosted recResetUnitWork resetRecUnitReadoutCosted resetRecUnitWeightsCosted
    reloadRecAdaptSlotsCosted
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · apply bind_within'
      · exact foldNat_within actCount _ _ κ (κ .gtReplace)
          (fun _ _ => CostedWith.op_within .gtReplace _ κ)
      · refine CostedWith.ite_within
          (bound := csluFoldWork κ actCount (κ .gtReplace) + csluFoldWork κ actCount (κ .gtReplace) +
            κ .gtReplace + κ .scalarOp)
          (fun _ => by
            apply CostedWith.Within.mono
            · apply bind_within'
              · exact foldNat_within actCount _ _ κ (κ .gtReplace)
                  (fun _ _ => CostedWith.op_within .gtReplace _ κ)
              · apply bind_within'
                · exact foldNat_within actCount _ _ κ (κ .gtReplace)
                    (fun _ _ => CostedWith.op_within .gtReplace _ κ)
                · exact CostedWith.op_within .gtReplace _ κ
            · omega)
          (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
    · apply bind_within'
      · apply bind_within'
        · exact foldNat_within cfg.sparseFanIn _ _ κ (κ .gtReplace)
            (fun _ _ => CostedWith.op_within .gtReplace _ κ)
        · exact CostedWith.op_within .gtReplace _ κ
      · apply bind_within'
        · apply bind_within'
          · refine foldNat_within (min cfg.sparseFanIn cfg.adaptSlots) _ _ κ
              (proposerTopMissingWork κ cfg.sparseFanIn + max (κ .scalarOp) (κ .gtReplace))
              fun arr s => ?_
            apply bind_within'
            · exact proposerTopMissing_within prop arr _ cfg.sparseFanIn _ κ
            · cases (proposerTopMissingCosted prop arr _ cfg.sparseFanIn _).val with
              | none => exact (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _)
              | some _ => exact (CostedWith.op_within .gtReplace _ κ).mono (Nat.le_max_right _ _)
          · exact CostedWith.op_within .gtReplace _ κ
        · exact CostedWith.op_within .gtReplace _ κ
  · omega

@[expose] def recUnitGtWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  updateRecUnitStatsWork κ cfg actCount +
    csluFoldWork κ 2 (findDeadRecVictimWork κ cfg + max (κ .scalarOp) (recResetUnitWork κ cfg actCount)) +
    κ .gtReplace + κ .scalarOp

private theorem recUnitGt_within {w : Acorn.Wire.WireInterface} (ops : CsluOps)
    (state : CsluState w) (κ : CostsOf CsluSite) :
    (recUnitGtStepCosted ops state).Within κ
      (recUnitGtWork κ state.cfg w.iface.maxActions.word.toNat) := by
  unfold recUnitGtStepCosted recUnitGtWork
  dsimp only
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact updateRecUnitStats_within state.cfg w.iface.maxActions.word.toNat state.mem _ _ _ κ
    · refine CostedWith.ite_within
        (bound := csluFoldWork κ 2
          (findDeadRecVictimWork κ state.cfg +
            max (κ .scalarOp) (recResetUnitWork κ state.cfg w.iface.maxActions.word.toNat)) +
          κ .gtReplace + κ .scalarOp)
        (fun _ => by
          apply CostedWith.Within.mono
          · apply bind_within'
            · refine foldNat_within 2 _ _ κ
                (findDeadRecVictimWork κ state.cfg +
                  max (κ .scalarOp) (recResetUnitWork κ state.cfg w.iface.maxActions.word.toNat))
                fun acc parity => ?_
              apply bind_within'
              · exact findDeadRecVictim_within ops state.cfg acc.2.2.dyn parity κ
              · cases (findDeadRecVictimCosted ops state.cfg acc.2.2.dyn parity).val with
                | none => exact (CostedWith.op_within .scalarOp _ κ).mono (Nat.le_max_left _ _)
                | some v =>
                  exact (recResetUnit_within ops state.cfg w.iface.maxActions.word.toNat v _ _ _ _ _ κ).mono
                    (Nat.le_max_right _ _)
            · exact CostedWith.op_within .gtReplace _ κ
          · omega)
        (fun _ => (CostedWith.op_within .scalarOp _ κ).mono (by omega))
  · omega

@[expose] def stepCorePostLearnWork (κ : CostsOf CsluSite) (cfg : Config) (actCount : Nat) : Nat :=
  recAdvanceTracesWork κ cfg +
    pickGBcastWork κ cfg +
    proposerAdvanceTracesWork κ cfg +
    updateBankUtilitiesCsluWork κ cfg actCount +
    runBankGtPoolWork κ cfg (cfg.baseCfg.bankSize / 2) actCount +
    runBankGtPoolWork κ cfg (cfg.baseCfg.bankSize - cfg.baseCfg.bankSize / 2) actCount +
    recSlotAndCrossGtWork κ cfg actCount +
    recUnitGtWork κ cfg actCount + κ .stepClose

private theorem stepCorePostLearn_within (ops : CsluOps) (pOps : ProposerOps)
    (w : Acorn.Wire.WireInterface) (st2 : CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32) (κ : CostsOf CsluSite) :
    (stepCorePostLearnCosted ops pOps w st2 obs fwdG fwdV fwdHNext feats pPre qPre action qAct).Within
      κ (stepCorePostLearnWork κ st2.cfg w.iface.maxActions.word.toNat) := by
  unfold stepCorePostLearnCosted stepCorePostLearnWork
  dsimp only
  have hRunCfg : ∀ (s : CsluState w) uStart count acc isCross,
      (runBankGtPoolCosted ops s uStart count acc isCross).val.1.cfg = s.cfg := by
    intro s uStart count acc isCross
    unfold runBankGtPoolCosted
    dsimp only
    generalize (if s.cfg.baseCfg.maturity ≤ s.stepCount then
      ((admitNonneg32 acc).add
        (admitNonneg32 (s.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        Binary32.zero Binary32.one
      else admitNonneg32 acc) = acc1
    rw [CostedWith.ite_val]
    split
    · simp only [CostedWith.op_val]
    · rw [costedBind_val]
      cases (findBankPoolVictimCosted ops s.cfg w.iface.maxActions.word.toNat uStart count
        s.head.betaNl s.stats).val with
      | none => simp only [CostedWith.op_val]
      | some _ => simp only [costedBind_val, CostedWith.op_val]
  have hSlotCfg : ∀ (s : CsluState w), (recSlotAndCrossGtStepCosted pOps s).val.cfg = s.cfg := by
    intro s
    unfold recSlotAndCrossGtStepCosted
    simp only [costedBind_val, CostedWith.ite_val]
    split <;> simp only [CostedWith.op_val]
  let rec3 := (recAdvanceTracesCosted ops st2.cfg st2.mem obs fwdG fwdV fwdHNext).val
  let gBcast := (pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  let prop3 := (proposerAdvanceTracesCosted ops st2.cfg st2.prop obs gBcast).val
  let stats3 := (updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
    st2.head.wNl feats rec3.dyn.hCur st2.stats).val
  let st3 : CsluState w :=
    { st2 with mem := rec3, prop := prop3, stats := stats3, stepCount := st2.stepCount + 1 }
  let p0 := (runBankGtPoolCosted ops st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val
  let st4 : CsluState w := { p0.1 with gtAccrualP0 := p0.2.1 }
  let p1 := (runBankGtPoolCosted ops st4 (st3.cfg.baseCfg.bankSize / 2)
    (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val
  let st5 : CsluState w := { p1.1 with gtAccrualP1 := p1.2.1 }
  let st6 := (recSlotAndCrossGtStepCosted pOps st5).val
  have hCfg4 : st4.cfg = st2.cfg := hRunCfg st3 0 _ _ false
  have hCfg5 : st5.cfg = st2.cfg := (hRunCfg st4 _ _ _ true).trans hCfg4
  have hCfg6 : st6.cfg = st2.cfg := (hSlotCfg st5).trans hCfg5
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact recAdvanceTraces_within ops st2.cfg st2.mem obs fwdG fwdV fwdHNext κ
    · apply bind_within'
      · exact pickGBcast_within st2.cfg _ fwdG κ
      · apply bind_within'
        · exact proposerAdvanceTraces_within ops st2.cfg st2.prop obs _ κ
        · apply bind_within'
          · exact updateBankUtilitiesCslu_within st2.cfg _ _ feats _ st2.stats κ
          · apply bind_within'
            · exact runBankGtPool_within ops st3 0 (st2.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false κ
            · apply bind_within'
              · exact (runBankGtPool_within ops st4 (st2.cfg.baseCfg.bankSize / 2)
                  (st2.cfg.baseCfg.bankSize - st2.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true κ).mono
                  (by rw [hCfg4]; exact Nat.le_refl _)
              · apply bind_within'
                · exact (recSlotAndCrossGt_within pOps st5 κ).mono
                    (by rw [hCfg5]; exact Nat.le_refl _)
                · apply bind_within'
                  · exact (recUnitGt_within ops st6 κ).mono
                      (by rw [hCfg6]; exact Nat.le_refl _)
                  · exact CostedWith.op_within .stepClose _ κ
  · dsimp only [st3]
    omega

@[expose] def csluStepWork (κ : CostsOf CsluSite) (cfg : Config)
    (maxTokens maxScalars actCount : Nat) : Nat :=
  κ .scalarOp +
    csluEncodeObsWork κ cfg.baseCfg maxTokens maxScalars +
    recForwardWork κ cfg +
    forwardBankCsluWork κ cfg +
    evalQValuesCsluWork κ cfg actCount +
    csluSelectActionRawWork κ actCount +
    csluFirstLegalWork κ actCount +
    κ .scalarOp +
    learnFromPrevCsluWork κ cfg +
    stepCorePostLearnWork κ cfg actCount +
    csluFirstLegalWork κ actCount +
    κ .stepClose

theorem csluStepCosted_within (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (κ : CostsOf CsluSite) :
    (csluStepCosted w state percept).Within κ
      (csluStepWork κ state.cfg w.iface.maxTokens w.iface.maxScalars w.iface.maxActions.word.toNat) := by
  rw [csluStepCosted_eq, csluStepCostedWith_eq]
  unfold stepCoreCsluCosted stepCoreUpdateCsluCosted csluStepWork
  dsimp only
  have hLearnW : ∀ (rng1 : Acorn.Rng.Xoshiro256) (rew qAct : Binary32),
      (match state.prev with
       | none => CostedWith.pure (σ := CsluSite) { state with actRng := rng1 }
       | some pr =>
         CostedWith.bind
           (CostedWith.op .scalarOp
             (applyRewNorm (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg state.sigmaR rew))
           fun rn =>
             learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
               { state with actRng := rng1, sigmaR := rn.1 } pr rn.2 qAct).Within κ
      (κ .scalarOp + learnFromPrevCsluWork κ state.cfg) := by
    intro rng1 rew qAct
    cases state.prev with
    | none => exact (CostedWith.pure_within _ κ).mono (Nat.zero_le _)
    | some pr =>
      exact bind_within' (CostedWith.op_within .scalarOp _ κ)
        (learnFromPrevCslu_within defaultCsluOps defaultProposerOps _ pr _ _ κ)
  apply CostedWith.Within.mono
  · apply bind_within'
    · exact CostedWith.op_within .scalarOp _ κ
    · apply bind_within'
      · apply bind_within'
        · exact encodeObs_within _ state.cfg.baseCfg percept.obs κ
        · apply bind_within'
          · exact recForward_within defaultCsluOps state.cfg state.mem _ κ
          · apply bind_within'
            · exact forwardBankCslu_within defaultCsluOps state _ _ κ
            · apply bind_within'
              · exact evalQValuesCslu_within defaultCsluOps state _ _ _ κ
              · apply bind_within'
                · exact selectActionRaw_within _ state.cfg.baseCfg _ percept.available state.actRng κ
                · apply bind_within'
                  · exact CostedWith.ite_within
                      (fun _ => (CostedWith.pure_within _ κ).mono (Nat.zero_le _))
                      (fun _ => firstLegal_within percept.available κ)
                  · apply bind_within'
                    · exact hLearnW _ _ _
                    · exact (show (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w _
                          _ _ _ _ _ _ _ _ _).Within κ
                          (stepCorePostLearnWork κ state.cfg w.iface.maxActions.word.toNat) from
                        (stepCorePostLearn_within defaultCsluOps defaultProposerOps w _
                          _ _ _ _ _ _ _ _ _ κ).mono
                          (by
                            cases state.prev with
                            | none => simp only [CostedWith.pure_val]; exact Nat.le_refl _
                            | some pr =>
                              unfold learnFromPrevCsluCosted
                              simp only [costedBind_val, CostedWith.op_val]
                              exact Nat.le_refl _))
      · apply bind_within'
        · exact CostedWith.ite_within
            (fun _ => (CostedWith.pure_within _ κ).mono (Nat.zero_le _))
            (fun _ => firstLegal_within percept.available κ)
        · exact CostedWith.op_within .stepClose _ κ
  · omega

@[expose] def csluWireStepUnitWorkBound (w : Acorn.Wire.WireInterface) : Nat :=
  2 * w.iface.maxTokens + 2 * w.iface.maxScalars + 2000 * w.iface.maxActions.word.toNat + 50000

theorem csluStepWork_forWire_le (w : Acorn.Wire.WireInterface) :
    csluStepWork (fun _ => 1) (Config.forWire w) w.iface.maxTokens w.iface.maxScalars
      w.iface.maxActions.word.toNat ≤ csluWireStepUnitWorkBound w := by
  simp only [csluStepWork, csluWireStepUnitWorkBound, Config.forWire, Acorn.R2A2Cap.Config.forWire,
    csluEncodeObsWork, recForwardWork, forwardBankCsluWork, evalQValuesCsluWork,
    csluSelectActionRawWork, csluFirstLegalWork, learnFromPrevCsluWork, updateReadoutCsluWork,
    csluUpdateBlockBetasWork, computeJPrevWork, updateBankBackpropWork, recLearnWork,
    recLearnCoreWork, l2ProjectMatrixWork, proposerUpdateLearnWork, stepCorePostLearnWork,
    recAdvanceTracesWork, pickGBcastWork, proposerAdvanceTracesWork, updateBankUtilitiesCsluWork,
    runBankGtPoolWork, findBankPoolVictimWork, replaceGtHeadWork, resetPool1UnitWork,
    replaceGtSparseWork, recSlotAndCrossGtWork, proposerRefreshScoresWork, recSlotRewireBatchWork,
    proposerTopMissingWork, recUnitGtWork, updateRecUnitStatsWork, findDeadRecVictimWork,
    recResetUnitWork, csluMedianWork, csluFoldWork,
    csluObsDim, csluMemUnits, csluSparseFanIn, csluAdaptSlots, csluTopChansK, csluTopVarK,
    Library.control, Library.work, Library.passes, Nat.min_def, Nat.max_def]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reduceLeDiff,
    ↓reduceIte]
  omega

theorem csluStepCosted_wire_linear (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hCfg : state.cfg = Config.forWire w) :
    (csluStepCosted w state percept).Within (fun _ => 1) (csluWireStepUnitWorkBound w) := by
  refine (csluStepCosted_within w state percept (fun _ => 1)).mono ?_
  rw [hCfg]
  exact csluStepWork_forWire_le w

end Acorn.Cslu
