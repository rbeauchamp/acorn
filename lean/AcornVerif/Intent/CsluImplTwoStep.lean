module

public import AcornVerif.Intent.CsluImplOps

@[expose] public section

namespace AcornVerif.Intent.CsluImplementation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.R2A2CapImplementation
open AcornVerif.Intent.R2A2CapImplementation.Internal
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)

private def IsZero32 (x : Binary32) : Prop := x.Finite ∧ numerical32 x = 0
private def IsZero64 (y : Binary64) : Prop := y.Finite ∧ numerical64 y = 0

private theorem isZero32_zero : IsZero32 Binary32.zero := ⟨zero32_finite, zero32_val⟩
private theorem isZero64_zero : IsZero64 PortableTrig.zero64 := ⟨zero64_finite, zero64_val⟩

private theorem narrow_isZero64 {y : Binary64} (hy : IsZero64 y) :
    IsZero32 (admit32 (Conversion.narrow y)) := by
  have hNar := (narrow_finite_and_error y hy.1 (by norm_num : (1 : ℝ) ≤ 2048)
    (by rw [hy.2, Rat.cast_zero, abs_zero]; norm_num)).1
  rw [admit32_of_finite _ hNar]
  refine ⟨hNar, ?_⟩
  have hR := narrow_roundNearestEven y hy.1 hNar
  rw [hy.2, Rat.cast_zero, roundNearestEven_zero] at hR
  exact Rat.cast_eq_zero.mp hR

private theorem getB32_push_pred {P : Binary32 → Prop} (arr : Array Binary32) (v : Binary32)
    (hArr : ∀ i, P (getB32 arr i)) (hV : P v) (hZero : P .zero) (i : Nat) :
    P (getB32 (arr.push v) i) := by
  unfold getB32
  by_cases hLt : i < (arr.push v).size
  · rw [dite_eq_left hLt]
    rw [Array.size_push] at hLt
    by_cases hOld : i < arr.size
    · rw [Array.getElem_push_lt hOld]
      have hI := hArr i
      unfold getB32 at hI
      simpa only [dite_eq_left hOld] using hI
    · have hEq : i = arr.size := by omega
      subst hEq
      rw [Array.getElem_push_eq]
      exact hV
  · rw [dite_eq_right hLt]
    exact hZero

private theorem foldNatRec_const_val {α : Type} (rem start : Nat) (init : α)
    (f : α → Nat → CostedWith CsluSite α)
    (hStep : ∀ k, start ≤ k → k < start + rem → (f init k).val = init) :
    (foldNatRecCosted rem start init f).val = init := by
  induction rem generalizing start with
  | zero => unfold foldNatRecCosted; rw [CostedWith.op_val]
  | succ rem ih =>
    unfold foldNatRecCosted
    rw [CostedWith.charge_val, costedBind_val, hStep start le_rfl (by omega)]
    exact ih (start + 1) (fun k h1 h2 => hStep k (by omega) (by omega))

private theorem foldNatRec_push_pred {P : Binary32 → Prop} (hZero : P .zero)
    (rem start : Nat) (init : Array Binary32)
    (f : Array Binary32 → Nat → CostedWith CsluSite (Array Binary32))
    (hStep : ∀ acc k, ∃ v, (f acc k).val = acc.push v ∧ P v)
    (hInit : ∀ i, P (getB32 init i)) :
    ∀ i, P (getB32 (foldNatRecCosted rem start init f).val i) := by
  induction rem generalizing start init with
  | zero =>
    unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hInit
  | succ rem ih =>
    unfold foldNatRecCosted
    rw [CostedWith.charge_val, costedBind_val]
    rcases hStep init start with ⟨v, hF, hV⟩
    rw [hF]
    exact ih (start + 1) (init.push v) (getB32_push_pred init v hInit hV hZero)

private theorem encodeObs_zero_of_blank {maxTokens maxScalars : Nat}
    (cfg : Acorn.Cslu.Config) (obs : StructuredObs maxTokens maxScalars)
    (hTok : obs.tokens = []) (hMask : ∀ i : Fin maxScalars, obs.scalarMask.get i = false) :
    ∀ j,
      getB32 (encodeObsCosted (r2a2OpsFor defaultCsluOps cfg) cfg.baseCfg obs).val j = .zero := by
  unfold encodeObsCosted replicateArrayCosted
  simp only [costedBind_val, CostedWith.pure_val, hTok]
  have hFoldNil : (CostedWith.foldl (σ := CsluSite)
      (fun (acc : Array Binary64) word =>
        let b := (tokenHash word).toNat % max 1 cfg.baseCfg.tokenBuckets
        let next :=
          if h : b < acc.size then
            acc.set b ((acc[b]'h).add (tokenContribution64 word)) h
          else acc
        CostedWith.op .encodeToken next)
      (CostedWith.replicate (σ := CsluSite) (max 1 cfg.baseCfg.tokenBuckets)
        PortableTrig.zero64).val.toArray []).val =
      (CostedWith.replicate (σ := CsluSite) (max 1 cfg.baseCfg.tokenBuckets)
        PortableTrig.zero64).val.toArray := by
    rw [CostedWith.foldl_val (σ := CsluSite)]; rfl
  rw [hFoldNil]
  have hScal :
      (foldNatCosted maxScalars
        ((CostedWith.replicate (σ := CsluSite) (max 1 cfg.baseCfg.scalarBuckets)
            PortableTrig.zero64).val.toArray,
         (CostedWith.replicate (σ := CsluSite) (max 1 cfg.baseCfg.scalarBuckets)
            PortableTrig.zero64).val.toArray)
        fun acc i =>
          let next :=
            if hI : i < maxScalars then
              let idx : Fin maxScalars := ⟨i, hI⟩
              if obs.scalarMask.get idx = true then
                let b := i % max 1 cfg.baseCfg.scalarBuckets
                let vArr := if h : b < acc.1.size then
                  acc.1.set b ((acc.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
                else acc.1
                let mArr := if h : b < acc.2.size then
                  acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h
                else acc.2
                (vArr, mArr)
              else acc
            else acc
          CostedWith.op .encodeScalar next).val =
      ((CostedWith.replicate (σ := CsluSite) (max 1 cfg.baseCfg.scalarBuckets)
          PortableTrig.zero64).val.toArray,
       (CostedWith.replicate (σ := CsluSite) (max 1 cfg.baseCfg.scalarBuckets)
          PortableTrig.zero64).val.toArray) := by
    unfold foldNatCosted
    refine foldNatRec_const_val maxScalars 0 _ _ fun k _ hk => ?_
    rw [CostedWith.op_val]
    have hK : k < maxScalars := by omega
    simp [hK, hMask ⟨k, hK⟩]
  rw [hScal]
  have hRepGet : ∀ (n i : Nat) (h : i < (CostedWith.replicate (σ := CsluSite) n
      PortableTrig.zero64).val.toArray.size),
      (CostedWith.replicate (σ := CsluSite) n PortableTrig.zero64).val.toArray[i]'h =
        PortableTrig.zero64 := by
    intro n i h
    have hEq : (CostedWith.replicate (σ := CsluSite) n PortableTrig.zero64).val =
        Vector.replicate n PortableTrig.zero64 :=
      CostedWith.replicate_val (σ := CsluSite) n PortableTrig.zero64
    simp [hEq]
  have hNar0 :
      admitOp (r2a2OpsFor defaultCsluOps cfg) (narrowTanh64 PortableTrig.zero64) = .zero := by
    change admit32 (narrowTanh64 PortableTrig.zero64) = .zero
    decide
  unfold foldNatCosted
  refine foldNatRec_push_pred (P := fun x => x = .zero) rfl
    cfg.baseCfg.obsDim 0 (Array.mkEmpty cfg.baseCfg.obsDim) _ ?_
    (fun i => by unfold getB32; simp)
  intro acc idx
  refine ⟨.zero, ?_, rfl⟩
  rw [CostedWith.op_val]
  congr 1
  split
  · rename_i hTok'
    rw [hRepGet _ _ hTok', hNar0]
  · split
    · rename_i hVal'
      rw [hRepGet _ _ hVal', hNar0]
    · split
      · rename_i hM'
        rw [hRepGet _ _ hM', hNar0]
      · exact hNar0

private theorem dotWide_isZero (ws xs : Array Binary32) (count base : Nat) (init64 : Binary64)
    (hInit : IsZero64 init64)
    (hWs : ∀ i, (getB32 ws (base + i)).Finite)
    (hXs : ∀ i, IsZero32 (getB32 xs i)) :
    IsZero64 (dotWideCosted ws xs count base init64).val := by
  unfold dotWideCosted foldNatCosted
  have hRec : ∀ (rem start : Nat) (s : Binary64), IsZero64 s →
      IsZero64 (foldNatRecCosted rem start s fun acc i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then acc
          else acc.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val := by
    intro rem
    induction rem with
    | zero =>
      intro start s hs
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hs
    | succ rem ih =>
      intro start s hs
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      apply ih (start + 1)
      split
      · exact hs
      · have hwF := Conversion.widen_finite _ (hWs start)
        have hxF := Conversion.widen_finite _ (hXs start).1
        have hxV : numerical64 (Conversion.widen (getB32 xs start)) = 0 :=
          (numerical_widen_exact _ (hXs start).1).trans (hXs start).2
        have hMF := (binary64_mul_finite_error _ _ hwF hxF
          (by rw [hxV, mul_zero, abs_zero]; norm_num)).1
        have hMR := binary64_mul_roundNearestEven _ _ hwF hxF hMF
        rw [hxV, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hMR
        have hMV : numerical64 ((Conversion.widen (getB32 ws (base + start))).mul
            (Conversion.widen (getB32 xs start))) = 0 := Rat.cast_eq_zero.mp hMR
        have hAF := (binary64_add_finite_error _ _ hs.1 hMF
          (by rw [hs.2, hMV, add_zero, abs_zero]; norm_num)).1
        have hAR := binary64_add_roundNearestEven _ _ hs.1 hMF hAF
        rw [hs.2, hMV, Rat.cast_zero, add_zero, roundNearestEven_zero] at hAR
        exact ⟨hAF, Rat.cast_eq_zero.mp hAR⟩
  exact hRec count 0 init64 hInit

private theorem csluStep32_zero_of_isZero {hPrev g v : Binary32}
    (hh : IsZero32 hPrev) (hgF : g.Finite) (hgLo : 0 ≤ numerical32 g) (hgHi : numerical32 g ≤ 1)
    (hv : IsZero32 v) : IsZero32 (csluStep32 hPrev g v) := by
  unfold csluStep32; dsimp only
  rw [admit32_of_finite hPrev hh.1, admit32_of_finite g hgF, admit32_of_finite v hv.1]
  have hh64F := Conversion.widen_finite hPrev hh.1
  have hg64F := Conversion.widen_finite g hgF
  have hv64F := Conversion.widen_finite v hv.1
  have hh64V : numerical64 (Conversion.widen hPrev) = 0 :=
    (numerical_widen_exact hPrev hh.1).trans hh.2
  have hg64V : numerical64 (Conversion.widen g) = numerical32 g := numerical_widen_exact g hgF
  have hv64V : numerical64 (Conversion.widen v) = 0 :=
    (numerical_widen_exact v hv.1).trans hv.2
  have hOm := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g)
    one64_finite hg64F (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith)).1
  have hM1F := (binary64_mul_finite_error _ _ hOm hh64F
    (by rw [hh64V, mul_zero, abs_zero]; norm_num)).1
  have hM1R := binary64_mul_roundNearestEven _ _ hOm hh64F hM1F
  rw [hh64V, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hM1R
  have hM1V : numerical64 ((PortableTrig.one64.sub (Conversion.widen g)).mul
      (Conversion.widen hPrev)) = 0 := Rat.cast_eq_zero.mp hM1R
  have hM2F := (binary64_mul_finite_error _ _ hg64F hv64F
    (by rw [hv64V, mul_zero, abs_zero]; norm_num)).1
  have hM2R := binary64_mul_roundNearestEven _ _ hg64F hv64F hM2F
  rw [hv64V, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hM2R
  have hM2V : numerical64 ((Conversion.widen g).mul (Conversion.widen v)) = 0 :=
    Rat.cast_eq_zero.mp hM2R
  have hAF := (binary64_add_finite_error _ _ hM1F hM2F
    (by rw [hM1V, hM2V, add_zero, abs_zero]; norm_num)).1
  have hAR := binary64_add_roundNearestEven _ _ hM1F hM2F hAF
  rw [hM1V, hM2V, Rat.cast_zero, add_zero, roundNearestEven_zero] at hAR
  exact narrow_isZero64 ⟨hAF, Rat.cast_eq_zero.mp hAR⟩

private theorem recForward_isZero_hNext (cfg : Acorn.Cslu.Config) (rec : RecState)
    (obs : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hBv : ∀ i, getB32 rec.params.bv i = .zero)
    (hCur : ∀ i, IsZero32 (getB32 rec.dyn.hCur i)) :
    ∀ j, IsZero32 (getB32 (recForwardCosted defaultCsluOps cfg rec obs).val.2.2 j) := by
  have hAd0 : admitCsluOp defaultCsluOps Binary32.zero = .zero := by
    unfold admitCsluOp defaultCsluOps; decide
  have hNW0 : admitCsluOp defaultCsluOps (Conversion.narrow (Conversion.widen Binary32.zero)) =
      .zero := by
    unfold admitCsluOp defaultCsluOps; decide
  have hVal0 : defaultCsluOps.unitAct .value .zero = .zero :=
    (unitAct32_props .zero).2.2.2.2.2.2.1
  have hUnit : ∀ i, IsZero32 (recForwardUnitCosted defaultCsluOps cfg rec obs i).val.2.2 := by
    intro i
    unfold recForwardUnitCosted foldNatCosted
    simp only [costedBind_val, CostedWith.op_val]
    have hFold :
        (foldNatRecCosted cfg.sparseFanIn 0
          (Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.bg i)),
           Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.bv i)))
          fun (zg, zv) k =>
            let idx := i * cfg.sparseFanIn + k
            let ch := getNat rec.wiring.inIdx idx
            let xk := getB32 obs ch
            let next :=
              if xk == .zero then (zg, zv)
              else
                let x64 := Conversion.widen (admitCsluOp defaultCsluOps xk)
                let wg64 := Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.wg idx))
                let wv64 := Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.wv idx))
                (zg.add (wg64.mul x64), zv.add (wv64.mul x64))
            CostedWith.op .sparseForward next).val =
        (Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.bg i)),
         Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.bv i))) := by
      refine foldNatRec_const_val cfg.sparseFanIn 0 _ _ fun k _ _ => ?_
      rw [CostedWith.op_val]
      simp [hObs]
    rw [hFold, hBv i, hAd0, hNW0, hVal0]
    have hG := unitAct32_props (admitCsluOp defaultCsluOps
      (Conversion.narrow (Conversion.widen (admitCsluOp defaultCsluOps (getB32 rec.params.bg i)))))
    exact csluStep32_zero_of_isZero (hCur i) hG.1 hG.2.1 hG.2.2.1 isZero32_zero
  unfold recForwardCosted foldNatCosted
  have hRec : ∀ (rem start : Nat) (acc : Array Binary32 × Array Binary32 × Array Binary32),
      (∀ j, IsZero32 (getB32 acc.2.2 j)) →
      ∀ j, IsZero32 (getB32 (foldNatRecCosted rem start acc fun (gs, vs, hs) i =>
        CostedWith.bind (recForwardUnitCosted defaultCsluOps cfg rec obs i) fun (g, v, hNext) =>
          CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNext)).val.2.2 j) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc hAcc
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hAcc
    | succ rem ih =>
      intro start acc hAcc
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      exact ih (start + 1) _ (getB32_push_pred acc.2.2 _ hAcc (hUnit start) isZero32_zero)
  exact hRec cfg.memUnits 0 _ (fun j => by unfold getB32; simp [isZero32_zero])

private theorem sparseUnit32_isZero_of_zero_p (k : UnitKind) (q : Binary32) :
    IsZero32 (sparseUnit32 k .zero q) := by
  have hqf := R2A2CapImplementation.admit32_finite q
  unfold sparseUnit32
  dsimp only
  rw [admit32_of_finite .zero zero32_finite, tanh_zero]
  cases k with
  | bilinear =>
    have hm := mul32_zero_left (Portable.tanh (admit32 q)) (tanh_finite _ hqf)
    rw [admit32_of_finite _ hm.1]
    exact hm
  | tanhGlu =>
    have hm := mul32_zero_left (Portable.sigmoid (admit32 q)) (sigmoid_finite _ hqf)
    rw [admit32_of_finite _ hm.1]
    exact hm

private theorem forwardBank_isZero_feats {w : WireInterface} (state : CsluState w)
    (obs hNext : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hValB : ∀ u, getB32 state.sparse.valB u = .zero) :
    ∀ j, IsZero32 (getB32 (forwardBankCsluCosted defaultCsluOps state obs hNext).val.1 j) := by
  have hAd0 : admitCsluOp defaultCsluOps Binary32.zero = .zero := by
    unfold admitCsluOp defaultCsluOps; decide
  have hNW0 : admitCsluOp defaultCsluOps (Conversion.narrow (Conversion.widen Binary32.zero)) =
      .zero := by
    unfold admitCsluOp defaultCsluOps; decide
  have hPool0 : ∀ u,
      IsZero32 (forwardPool0UnitCosted defaultCsluOps state.cfg state.sparse obs u).val.1 := by
    intro u
    unfold forwardPool0UnitCosted foldNatCosted
    simp only [costedBind_val, CostedWith.op_val, hValB u, hAd0]
    have hFold :
        (foldNatRecCosted (state.cfg.baseCfg.fanIn / 2) 0
          (Conversion.widen Binary32.zero,
           Conversion.widen (admitCsluOp defaultCsluOps (getB32 state.sparse.gateB u)))
          fun (ps, qs) k =>
            let obsDim := max 1 state.cfg.baseCfg.obsDim
            let halfFan := state.cfg.baseCfg.fanIn / 2
            let base := u * halfFan
            let idxP := (u * 17 + k * 5) % obsDim
            let idxQ := (u * 17 + (halfFan + k) * 5) % obsDim
            let xp := getB32 obs idxP
            let xq := getB32 obs idxQ
            let ps' :=
              if xp == .zero then ps
              else ps.add ((Conversion.widen (getB32 state.sparse.valW (base + k))).mul
                (Conversion.widen xp))
            let qs' :=
              if xq == .zero then qs
              else qs.add ((Conversion.widen (getB32 state.sparse.gateW (base + k))).mul
                (Conversion.widen xq))
            CostedWith.op .sparseForward (ps', qs')).val =
        (Conversion.widen Binary32.zero,
         Conversion.widen (admitCsluOp defaultCsluOps (getB32 state.sparse.gateB u))) := by
      refine foldNatRec_const_val (state.cfg.baseCfg.fanIn / 2) 0 _ _ fun k _ _ => ?_
      rw [CostedWith.op_val]
      simp [hObs]
    rw [hFold, hNW0]
    exact sparseUnit32_isZero_of_zero_p _ _
  have hPool1 : ∀ u,
      IsZero32 (forwardPool1UnitCosted defaultCsluOps state.cfg state.sparse state.cross
        obs hNext u).val.1 := by
    intro u
    unfold forwardPool1UnitCosted
    simp only [costedBind_val, CostedWith.op_val, hValB u, hAd0, hObs, BEq.rfl, ↓reduceIte, hNW0]
    exact sparseUnit32_isZero_of_zero_p .bilinear _
  unfold forwardBankCsluCosted foldNatCosted
  have hRec : ∀ (rem start : Nat) (acc : Array Binary32 × Array Binary32 × Array Binary32),
      (∀ j, IsZero32 (getB32 acc.1 j)) →
      ∀ j, IsZero32 (getB32 (foldNatRecCosted rem start acc fun (fs, ps, qs) u =>
        CostedWith.bind
          (CostedWith.ite (decide (u < state.cfg.baseCfg.bankSize / 2))
            (fun _ => forwardPool0UnitCosted defaultCsluOps state.cfg state.sparse obs u)
            (fun _ => forwardPool1UnitCosted defaultCsluOps state.cfg state.sparse state.cross
              obs hNext u))
          fun (f, p, q) =>
            CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q)).val.1 j) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc hAcc
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hAcc
    | succ rem ih =>
      intro start acc hAcc
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.ite_val,
        CostedWith.op_val]
      have hF :
          IsZero32 (if decide (start < state.cfg.baseCfg.bankSize / 2) = true then
            (forwardPool0UnitCosted defaultCsluOps state.cfg state.sparse obs start).val
          else
            (forwardPool1UnitCosted defaultCsluOps state.cfg state.sparse state.cross
              obs hNext start).val).1 := by
        split
        · exact hPool0 start
        · exact hPool1 start
      exact ih (start + 1) _ (getB32_push_pred acc.1 _ hAcc hF isZero32_zero)
  exact hRec state.cfg.baseCfg.bankSize 0 _ (fun j => by unfold getB32; simp [isZero32_zero])

private theorem evalQValues_isZero_inputs {w : WireInterface} (state : CsluState w)
    (obs feats hNext : Array Binary32)
    (hObs : ∀ j, IsZero32 (getB32 obs j))
    (hFeats : ∀ j, IsZero32 (getB32 feats j))
    (hHNext : ∀ j, IsZero32 (getB32 hNext j))
    (hBias : ∀ a, getB32 state.head.wBias a = .zero)
    (hWLinF : ∀ i, (getB32 state.head.wLin i).Finite)
    (hWNlF : ∀ i, (getB32 state.head.wNl i).Finite)
    (hWMemF : ∀ i, (getB32 state.memHead.wMem i).Finite) :
    ∀ idx, IsZero32 (getB32 (evalQValuesCsluCosted defaultCsluOps
      state obs feats hNext).val idx) := by
  have hAd0 : admitCsluOp defaultCsluOps Binary32.zero = .zero := by
    unfold admitCsluOp defaultCsluOps; decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  unfold evalQValuesCsluCosted foldNatCosted
  refine foldNatRec_push_pred isZero32_zero w.iface.maxActions.word.toNat 0
    (Array.mkEmpty w.iface.maxActions.word.toNat) _ ?_
    (fun i => by unfold getB32; simp [isZero32_zero])
  intro acc a
  simp only [costedBind_val, CostedWith.op_val, hBias a, hAd0, hW0]
  have hQ1 := dotWide_isZero state.head.wLin obs state.cfg.baseCfg.obsDim
    (a * state.cfg.baseCfg.obsDim) PortableTrig.zero64 isZero64_zero (fun i => hWLinF _) hObs
  have hQ2 := dotWide_isZero state.head.wNl feats state.cfg.baseCfg.bankSize
    (a * state.cfg.baseCfg.bankSize) _ hQ1 (fun i => hWNlF _) hFeats
  have hQ3 := dotWide_isZero state.memHead.wMem hNext state.cfg.memUnits
    (a * state.cfg.memUnits) _ hQ2 (fun i => hWMemF _) hHNext
  exact ⟨_, rfl, narrow_isZero64 hQ3⟩

private theorem runBankGtPool_early_noop {w : WireInterface} (state : CsluState w)
    (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (hLt : state.stepCount < state.cfg.baseCfg.maturity) (hAcc : accrual = .zero) :
    (runBankGtPoolCosted defaultCsluOps state uStart count accrual isCross).val =
      (state, .zero, none) := by
  unfold runBankGtPoolCosted
  dsimp only
  have hNotGe : ¬ state.cfg.baseCfg.maturity ≤ state.stepCount := Nat.not_le.mpr hLt
  have hAd0 : admitNonneg32 Binary32.zero = .zero := by decide
  have hZLt1 : Binary32.zero.less Binary32.one = true := by decide
  rw [ite_eq_right hNotGe, hAcc, hAd0, CostedWith.ite_val, ite_eq_left hZLt1, CostedWith.op_val]

private theorem recSlotAndCrossGtStep_not128 {w : WireInterface} (state : CsluState w)
    (hMod : state.stepCount % 128 ≠ 0) :
    let out := (recSlotAndCrossGtStepCosted defaultProposerOps state).val
    out.cfg = state.cfg ∧ out.head = state.head ∧ out.memHead = state.memHead ∧
      out.sparse = state.sparse ∧ out.mem.params = state.mem.params ∧
      out.mem.dyn = state.mem.dyn ∧ out.sigmaR = state.sigmaR ∧
      out.gtAccrualP0 = state.gtAccrualP0 ∧ out.gtAccrualP1 = state.gtAccrualP1 ∧
      out.stepCount = state.stepCount := by
  unfold recSlotAndCrossGtStepCosted
  have hDec : decide (state.stepCount % 128 = 0) = false := decide_eq_false hMod
  dsimp only
  rw [costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hDec]; decide), CostedWith.op_val]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem recUnitGtStep_early {w : WireInterface} (state : CsluState w)
    (hLt : state.stepCount < 6000) :
    let out := (recUnitGtStepCosted defaultCsluOps state).val
    out.cfg = state.cfg ∧ out.head = state.head ∧ out.memHead = state.memHead ∧
      out.sparse = state.sparse ∧ out.mem.params = state.mem.params ∧
      out.mem.dyn.hCur = state.mem.dyn.hCur ∧ out.sigmaR = state.sigmaR ∧
      out.gtAccrualP0 = state.gtAccrualP0 ∧ out.gtAccrualP1 = state.gtAccrualP1 ∧
      out.stepCount = state.stepCount := by
  have hDynHCur :
      (updateRecUnitStatsCosted state.cfg w.iface.maxActions.word.toNat state.mem
        state.memHead.wMem state.head.wNl state.cross.gateWMem).val.hCur = state.mem.dyn.hCur := by
    unfold updateRecUnitStatsCosted
    simp only [costedBind_val, CostedWith.op_val]
  unfold recUnitGtStepCosted
  have hDec : decide (6000 ≤ state.stepCount ∧ state.stepCount % 2500 = 0) = false :=
    decide_eq_false (by omega)
  dsimp only
  rw [costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hDec]; decide), CostedWith.op_val]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hDynHCur, rfl, rfl, rfl, rfl⟩

private theorem recAdvanceTraces_params_and_hCur (cfg : Acorn.Cslu.Config) (rec : RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) :
    (recAdvanceTracesCosted defaultCsluOps cfg rec obs fwdG fwdV fwdHNext).val.params =
      rec.params ∧
    (recAdvanceTracesCosted defaultCsluOps cfg rec obs fwdG fwdV fwdHNext).val.dyn.hCur =
      fwdHNext := by
  unfold recAdvanceTracesCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact ⟨trivial, trivial⟩

private theorem stepCorePostLearn_early_info {w : WireInterface} (st2 : CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hCfg : st2.cfg = Acorn.Cslu.Config.forWire w)
    (hStepLt : st2.stepCount + 1 < 128)
    (hP0 : st2.gtAccrualP0 = .zero) (hP1 : st2.gtAccrualP1 = .zero) :
    let out := (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w st2
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val.2
    out.cfg = st2.cfg ∧ out.head = st2.head ∧ out.memHead = st2.memHead ∧
      out.sparse = st2.sparse ∧ out.mem.params = st2.mem.params ∧ out.mem.dyn.hCur = fwdHNext ∧
      out.sigmaR = st2.sigmaR ∧ out.gtAccrualP0 = .zero ∧ out.gtAccrualP1 = .zero ∧
      out.stepCount = st2.stepCount + 1 ∧
      ∃ pr1, out.prev = some pr1 ∧ pr1.base.qVal = qAct := by
  unfold stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hRec := recAdvanceTraces_params_and_hCur st2.cfg st2.mem obs fwdG fwdV fwdHNext
  set rec3 := (recAdvanceTracesCosted defaultCsluOps st2.cfg st2.mem obs fwdG fwdV fwdHNext).val
  set gBcast := (pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  set prop3 := (proposerAdvanceTracesCosted defaultCsluOps st2.cfg st2.prop obs gBcast).val
  set stats3 := (updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
    st2.head.wNl feats rec3.dyn.hCur st2.stats).val
  set st3 : CsluState w :=
    { st2 with mem := rec3, prop := prop3, stats := stats3, stepCount := st2.stepCount + 1 }
  have hMat : st3.stepCount < st3.cfg.baseCfg.maturity := by
    change st2.stepCount + 1 < st2.cfg.baseCfg.maturity
    rw [hCfg]; change st2.stepCount + 1 < 400; omega
  have hGt0 := runBankGtPool_early_noop st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false
    hMat hP0
  rw [hGt0]
  dsimp only
  have hGt1 := runBankGtPool_early_noop { st3 with gtAccrualP0 := .zero }
    (st3.cfg.baseCfg.bankSize / 2) (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2)
    st3.gtAccrualP1 true hMat hP1
  rw [hGt1]
  dsimp only
  set st5 : CsluState w := { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
  have hMod : st5.stepCount % 128 ≠ 0 := by
    change (st2.stepCount + 1) % 128 ≠ 0; omega
  have hS6 := recSlotAndCrossGtStep_not128 st5 hMod
  set st6 := (recSlotAndCrossGtStepCosted defaultProposerOps st5).val
  have hLt6000 : st6.stepCount < 6000 := by
    rw [hS6.2.2.2.2.2.2.2.2.2]; change st2.stepCount + 1 < 6000; omega
  have hS7 := recUnitGtStep_early st6 hLt6000
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _, rfl, rfl⟩
  · exact hS7.1.trans hS6.1
  · exact hS7.2.1.trans hS6.2.1
  · exact hS7.2.2.1.trans hS6.2.2.1
  · exact hS7.2.2.2.1.trans hS6.2.2.2.1
  · exact hS7.2.2.2.2.1.trans (hS6.2.2.2.2.1.trans hRec.1)
  · exact hS7.2.2.2.2.2.1.trans ((congrArg RecDyn.hCur hS6.2.2.2.2.2.1).trans hRec.2)
  · exact hS7.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.1
  · exact hS7.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.1
  · exact hS7.2.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.2.1
  · exact hS7.2.2.2.2.2.2.2.2.2.trans hS6.2.2.2.2.2.2.2.2.2

private theorem td_unit_of_isZero {qAct qVal : Binary32}
    (hqA : IsZero32 qAct) (hqV : IsZero32 qVal) :
    (admit32 (Binary32.one.add ((defaultGamma.mul qAct).sub qVal))).project defaultTdClip =
      Binary32.one := by
  rcases zero_or_negZero_of_numerical_eq_zero qAct hqA.1 hqA.2 with rfl | rfl <;>
  rcases zero_or_negZero_of_numerical_eq_zero qVal hqV.1 hqV.2 with rfl | rfl <;>
  decide

private theorem computeDb_cslu_zero (w : WireInterface) :
    computeDb (r2a2OpsFor defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg Binary32.one Binary32.one .zero .zero =
      (.zero, .zero) := by
  have hBase : (Acorn.Cslu.Config.forWire w).baseCfg.lambdaV = defaultLambdaV ∧
      (Acorn.Cslu.Config.forWire w).baseCfg.oneMinusLambdaV = defaultOneMinusLambdaV ∧
      (Acorn.Cslu.Config.forWire w).baseCfg.normMin = defaultNormMin ∧
      (Acorn.Cslu.Config.forWire w).baseCfg.metaStep = defaultMetaStep ∧
      (Acorn.Cslu.Config.forWire w).baseCfg.itoKappa = defaultItoKappa := ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold computeDb maxEmaUpdate maxEmaNorm admitOp r2a2OpsFor
  dsimp only [defaultR2A2CapOps, defaultCsluOps]
  rw [hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2]
  decide

set_option maxRecDepth 8192 in
private theorem twoStepBias_eval :
    let bInit := ((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)).saturate
      defaultBetaMin (Portable.ln defaultEtaBias)
    let b0 := ((admit32 bInit).add (admit32 .zero)).saturate
      defaultBetaMin (Portable.ln defaultEtaBias)
    let a0 := stepSize32 b0
    let eff :=
      if defaultEtaBias.less a0 then admit32 (a0.mul (admit32 (defaultEtaBias.div a0))) else a0
    (Binary32.zero.add (eff.mul Binary32.one)).saturate
      defaultWeightBound.negate defaultWeightBound = twoStepBiasNewConst := by
  decide

private theorem learnFromPrevCslu_head_wBias_twoStep {w : WireInterface} (state : CsluState w)
    (pr : CsluPrevRecord w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hCfg : state.cfg = Acorn.Cslu.Config.forWire w)
    (hBeta : getB32 state.head.betaBias pr.base.action.val =
      updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias
        (Portable.ln defaultAlphaInitBias) .zero)
    (hH : getB32 state.head.hBias pr.base.action.val = .zero)
    (hV : getB32 state.head.vBias pr.base.action.val = .zero)
    (hW : getB32 state.head.wBias pr.base.action.val = .zero)
    (hQA : IsZero32 qAct) (hQV : IsZero32 pr.base.qVal) :
    (learnFromPrevCsluCosted defaultCsluOps defaultProposerOps state pr
      Binary32.one qAct).val.head.wBias =
      setB32 state.head.wBias pr.base.action.val twoStepBiasNewConst := by
  have hTd : (admitCsluOp defaultCsluOps
      (Binary32.one.add (((Acorn.Cslu.Config.forWire w).baseCfg.gamma.mul qAct).sub
        pr.base.qVal))).project defaultTdClip = Binary32.one := by
    exact td_unit_of_isZero hQA hQV
  have hBMin : (Acorn.Cslu.Config.forWire w).baseCfg.betaMin = defaultBetaMin := by
    rw [Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire]
  have hBMax : (Acorn.Cslu.Config.forWire w).baseCfg.betaMaxOf .bias =
      Portable.ln defaultEtaBias := by
    rw [Acorn.Cslu.Config.forWire]
    exact forWire_betaMaxOf_bias w
  have hBetaEq : ∀ x y,
      updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias x y =
      ((admit32 x).add (admit32 y)).saturate defaultBetaMin (Portable.ln defaultEtaBias) := by
    intro x y
    unfold updateBeta32
    rw [hBMin, hBMax]
  unfold learnFromPrevCsluCosted updateReadoutCsluCosted
  simp only [costedBind_val, CostedWith.op_val, hCfg, hTd, hBeta, hH, hV, hW,
    computeDb_cslu_zero w, hBetaEq]
  have hAd : ∀ x : Binary32, admitCsluOp defaultCsluOps x = admit32 x := fun _ => rfl
  have hWb : (Acorn.Cslu.Config.forWire w).baseCfg.weightBound = defaultWeightBound := rfl
  have hEb : (Acorn.Cslu.Config.forWire w).baseCfg.etaBias = defaultEtaBias := rfl
  simp only [hAd, hWb, hEb]
  refine congrArg (setB32 state.head.wBias pr.base.action.val) ?_
  rw [apply_ite Prod.snd]
  dsimp only
  exact twoStepBias_eval

private theorem arrayAll_getB32_finite (arr : Array Binary32)
    (hAll : ArrayAll (fun x : Binary32 => x.Finite) arr) (i : Nat) :
    (getB32 arr i).Finite := by
  unfold getB32
  split
  · rename_i hLt
    exact hAll i hLt
  · exact zero32_finite

private theorem stepCoreUpdate_none_val {w : WireInterface} (s : CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32) (hNone : s.prev = none) :
    (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w s obs fwdG fwdV fwdHNext
      feats pPre qPre act qAct rng1 rew).val =
    (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w { s with actRng := rng1 }
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val := by
  unfold stepCoreUpdateCsluCosted
  rw [costedBind_val]
  cases h : s.prev with
  | none => simp only [CostedWith.pure_val]
  | some pr => rw [hNone] at h; cases h

private theorem stepCoreUpdate_some_val {w : WireInterface} (s : CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (pr1 : CsluPrevRecord w.iface.maxActions.word.toNat) (hSome : s.prev = some pr1)
    (hRn : applyRewNorm (r2a2OpsFor defaultCsluOps s.cfg) s.cfg.baseCfg s.sigmaR rew =
      (Binary32.one, Binary32.one)) :
    (stepCoreUpdateCsluCosted defaultCsluOps defaultProposerOps w s obs fwdG fwdV fwdHNext
      feats pPre qPre act qAct rng1 rew).val =
    (stepCorePostLearnCosted defaultCsluOps defaultProposerOps w
      (learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
        { s with actRng := rng1, sigmaR := Binary32.one } pr1 Binary32.one qAct).val
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val := by
  unfold stepCoreUpdateCsluCosted
  rw [costedBind_val]
  cases h : s.prev with
  | none => rw [hSome] at h; cases h
  | some pr =>
    rw [hSome] at h
    cases Option.some.inj h
    simp only [costedBind_val, CostedWith.op_val, hRn]

private theorem initialWith_fields (ops : CsluOps) (w : WireInterface) (cfg : Acorn.Cslu.Config)
    (seed : UInt64) :
    let s0 := CsluState.initialWith ops w cfg seed
    s0.stepCount = 0 ∧
    s0.prev = none ∧
    s0.gtAccrualP0 = .zero ∧
    s0.gtAccrualP1 = .zero ∧
    s0.sigmaR = .zero ∧
    s0.mem.params.bv = Array.replicate cfg.memUnits .zero ∧
    s0.mem.dyn.hCur = Array.replicate cfg.memUnits .zero ∧
    s0.sparse.valB = Array.replicate cfg.baseCfg.bankSize .zero ∧
    s0.head.wBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    s0.head.hBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    s0.head.vBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    s0.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
      (updateBetaOp (r2a2OpsFor ops cfg) cfg.baseCfg .bias
        (Portable.ln cfg.baseCfg.alphaInitBias) .zero) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem applyRewNorm_r2a2OpsFor_default (cfg : Acorn.Cslu.Config)
    (bCfg : Acorn.R2A2Cap.Config) (sigmaR rew : Binary32) :
    applyRewNorm (r2a2OpsFor defaultCsluOps cfg) bCfg sigmaR rew =
      applyRewNorm defaultR2A2CapOps bCfg sigmaR rew := rfl

private theorem updateBetaOp_r2a2OpsFor_default (cfg : Acorn.Cslu.Config)
    (bCfg : Acorn.R2A2Cap.Config) (k : Acorn.R2A2Cap.Block) (b db : Binary32) :
    updateBetaOp (r2a2OpsFor defaultCsluOps cfg) bCfg k b db =
      updateBeta32 bCfg k b db := rfl

private theorem csluStep_twoStep_step0 (w : WireInterface) (s0 : Acorn.Cslu.WireState w)
    (p0 : PolyPercept w.iface)
    (hTok0 : p0.obs.tokens = [])
    (hMask0 : ∀ i : Fin w.iface.maxScalars, p0.obs.scalarMask.get i = false)
    (hs0Cfg : s0.cfg = Acorn.Cslu.Config.forWire w)
    (hs0Step : s0.stepCount = 0)
    (hs0Prev : s0.prev = none)
    (hs0P0 : s0.gtAccrualP0 = .zero)
    (hs0P1 : s0.gtAccrualP1 = .zero)
    (hs0Sig : s0.sigmaR = .zero)
    (hs0Bv : ∀ i, getB32 s0.mem.params.bv i = .zero)
    (hs0HCur : ∀ i, IsZero32 (getB32 s0.mem.dyn.hCur i))
    (hs0ValB : ∀ u, getB32 s0.sparse.valB u = .zero)
    (hs0WBias : ∀ a, getB32 s0.head.wBias a = .zero)
    (hs0WLinF : ∀ i, (getB32 s0.head.wLin i).Finite)
    (hs0WNlF : ∀ i, (getB32 s0.head.wNl i).Finite)
    (hs0WMemF : ∀ i, (getB32 s0.memHead.wMem i).Finite) :
    let s1 := (csluStep w s0 p0).2
    s1.cfg = Acorn.Cslu.Config.forWire w ∧ s1.head = s0.head ∧ s1.memHead = s0.memHead ∧
      s1.sparse = s0.sparse ∧ s1.mem.params = s0.mem.params ∧
      (∀ j, IsZero32 (getB32 s1.mem.dyn.hCur j)) ∧
      s1.sigmaR = .zero ∧ s1.gtAccrualP0 = .zero ∧ s1.gtAccrualP1 = .zero ∧
      s1.stepCount = 1 ∧ ∃ pr1, s1.prev = some pr1 ∧ IsZero32 pr1.base.qVal := by
  dsimp only
  rw [← csluStepCosted_val, csluStepCosted_eq, csluStepCostedWith_eq]
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  unfold stepCoreCsluCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  set obs0 := (encodeObsCosted (r2a2OpsFor defaultCsluOps s0.cfg) s0.cfg.baseCfg p0.obs).val
  have hObs0 : ∀ j, getB32 obs0 j = .zero := encodeObs_zero_of_blank s0.cfg p0.obs hTok0 hMask0
  set fwdRec0 := (recForwardCosted defaultCsluOps s0.cfg s0.mem obs0).val
  have hHNext0 : ∀ j, IsZero32 (getB32 fwdRec0.2.2 j) :=
    recForward_isZero_hNext s0.cfg s0.mem obs0 hObs0 hs0Bv hs0HCur
  set fwdB0 := (forwardBankCsluCosted defaultCsluOps s0 obs0 fwdRec0.2.2).val
  have hFeats0 : ∀ j, IsZero32 (getB32 fwdB0.1 j) :=
    forwardBank_isZero_feats s0 obs0 fwdRec0.2.2 hObs0 hs0ValB
  set qVals0 := (evalQValuesCsluCosted defaultCsluOps s0 obs0 fwdB0.1 fwdRec0.2.2).val
  have hQ0 : ∀ idx, IsZero32 (getB32 qVals0 idx) :=
    evalQValues_isZero_inputs s0 obs0 fwdB0.1 fwdRec0.2.2
      (fun j => by rw [hObs0 j]; exact isZero32_zero) hFeats0 hHNext0 hs0WBias
      hs0WLinF hs0WNlF hs0WMemF
  set sel0 := (selectActionRawCosted (r2a2OpsFor defaultCsluOps s0.cfg) s0.cfg.baseCfg
    qVals0 p0.available s0.actRng).val
  set act0 := if p0.available.allowed[sel0.1] = true then sel0.1 else p0.available.firstLegal
  rw [stepCoreUpdate_none_val s0 obs0 fwdRec0.1 fwdRec0.2.1 fwdRec0.2.2 fwdB0.1 fwdB0.2.1
    fwdB0.2.2 act0 (getB32 qVals0 act0.val) sel0.2
    (admitCsluOp defaultCsluOps p0.reward) hs0Prev]
  have hPost := stepCorePostLearn_early_info { s0 with actRng := sel0.2 } obs0 fwdRec0.1
    fwdRec0.2.1 fwdRec0.2.2 fwdB0.1 fwdB0.2.1 fwdB0.2.2 act0 (getB32 qVals0 act0.val)
    hs0Cfg (by rw [hs0Step]; decide) hs0P0 hs0P1
  rcases hPost with ⟨_, hHd, hMH, hSp, hPar, hHCur, hSig, hP0', hP1', hSc, pr1, hPr, hQVal⟩
  exact ⟨hs0Cfg, hHd, hMH, hSp, hPar, fun j => by rw [hHCur]; exact hHNext0 j,
    hSig.trans hs0Sig, hP0', hP1', hSc.trans (by rw [hs0Step]), pr1, hPr,
    by rw [hQVal]; exact hQ0 _⟩

private theorem csluStep_twoStep_step1 (w : WireInterface) (s1 : Acorn.Cslu.WireState w)
    (p1 : PolyPercept w.iface) (pr1 : CsluPrevRecord w.iface.maxActions.word.toNat)
    (hTok1 : p1.obs.tokens = [])
    (hMask1 : ∀ i : Fin w.iface.maxScalars, p1.obs.scalarMask.get i = false)
    (hRew : p1.reward = Binary32.one)
    (hs1Cfg : s1.cfg = Acorn.Cslu.Config.forWire w)
    (hs1Step : s1.stepCount = 1)
    (hs1Prev : s1.prev = some pr1)
    (hs1P0 : s1.gtAccrualP0 = .zero)
    (hs1P1 : s1.gtAccrualP1 = .zero)
    (hs1Sig : s1.sigmaR = .zero)
    (hs1Bv : ∀ i, getB32 s1.mem.params.bv i = .zero)
    (hs1HCur : ∀ i, IsZero32 (getB32 s1.mem.dyn.hCur i))
    (hs1ValB : ∀ u, getB32 s1.sparse.valB u = .zero)
    (hs1WBias : ∀ a, getB32 s1.head.wBias a = .zero)
    (hs1HBias : ∀ a, getB32 s1.head.hBias a = .zero)
    (hs1VBias : ∀ a, getB32 s1.head.vBias a = .zero)
    (hs1BetaBias : getB32 s1.head.betaBias pr1.base.action.val =
      updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias
        (Portable.ln defaultAlphaInitBias) .zero)
    (hs1WLinF : ∀ i, (getB32 s1.head.wLin i).Finite)
    (hs1WNlF : ∀ i, (getB32 s1.head.wNl i).Finite)
    (hs1WMemF : ∀ i, (getB32 s1.memHead.wMem i).Finite)
    (hpr1Q : IsZero32 pr1.base.qVal) :
    (csluStep w s1 p1).2.head.wBias =
      setB32 s1.head.wBias pr1.base.action.val twoStepBiasNewConst := by
  rw [← csluStepCosted_val, csluStepCosted_eq, csluStepCostedWith_eq]
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  unfold stepCoreCsluCosted
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
  set obs1 := (encodeObsCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg p1.obs).val
  have hObs1 : ∀ j, getB32 obs1 j = .zero := encodeObs_zero_of_blank s1.cfg p1.obs hTok1 hMask1
  set fwdRec1 := (recForwardCosted defaultCsluOps s1.cfg s1.mem obs1).val
  have hHNext1 : ∀ j, IsZero32 (getB32 fwdRec1.2.2 j) :=
    recForward_isZero_hNext s1.cfg s1.mem obs1 hObs1 hs1Bv hs1HCur
  set fwdB1 := (forwardBankCsluCosted defaultCsluOps s1 obs1 fwdRec1.2.2).val
  have hFeats1 : ∀ j, IsZero32 (getB32 fwdB1.1 j) :=
    forwardBank_isZero_feats s1 obs1 fwdRec1.2.2 hObs1 hs1ValB
  set qVals1 := (evalQValuesCsluCosted defaultCsluOps s1 obs1 fwdB1.1 fwdRec1.2.2).val
  have hQ1 : ∀ idx, IsZero32 (getB32 qVals1 idx) :=
    evalQValues_isZero_inputs s1 obs1 fwdB1.1 fwdRec1.2.2
      (fun j => by rw [hObs1 j]; exact isZero32_zero) hFeats1 hHNext1
      hs1WBias hs1WLinF hs1WNlF hs1WMemF
  set sel1 := (selectActionRawCosted (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg
    qVals1 p1.available s1.actRng).val
  set act1 := if p1.available.allowed[sel1.1] = true then sel1.1 else p1.available.firstLegal
  have hAdOne : admitCsluOp defaultCsluOps p1.reward = Binary32.one := by
    rw [hRew]; unfold admitCsluOp defaultCsluOps; decide
  have hRnOne : applyRewNorm (r2a2OpsFor defaultCsluOps s1.cfg) s1.cfg.baseCfg s1.sigmaR
      (admitCsluOp defaultCsluOps p1.reward) = (Binary32.one, Binary32.one) := by
    rw [hs1Cfg, hs1Sig, hAdOne, applyRewNorm_r2a2OpsFor_default]
    have hBaseCfg : (Acorn.Cslu.Config.forWire w).baseCfg = Acorn.R2A2Cap.Config.forWire w := rfl
    rw [hBaseCfg]
    exact (applyRewNorm_unit_from_zero w).1
  rw [stepCoreUpdate_some_val s1 obs1 fwdRec1.1 fwdRec1.2.1 fwdRec1.2.2 fwdB1.1 fwdB1.2.1
    fwdB1.2.2 act1 (getB32 qVals1 act1.val) sel1.2
    (admitCsluOp defaultCsluOps p1.reward) pr1 hs1Prev hRnOne]
  set st2 := (learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
    { s1 with actRng := sel1.2, sigmaR := Binary32.one } pr1 Binary32.one
    (getB32 qVals1 act1.val)).val
  have hSt2Info : st2.cfg = Acorn.Cslu.Config.forWire w ∧ st2.stepCount = 1 ∧
      st2.gtAccrualP0 = .zero ∧ st2.gtAccrualP1 = .zero := by
    dsimp only [st2]
    unfold learnFromPrevCsluCosted
    simp only [costedBind_val, CostedWith.op_val]
    exact ⟨hs1Cfg, hs1Step, hs1P0, hs1P1⟩
  have hPost2 := stepCorePostLearn_early_info st2 obs1 fwdRec1.1 fwdRec1.2.1 fwdRec1.2.2
    fwdB1.1 fwdB1.2.1 fwdB1.2.2 act1 (getB32 qVals1 act1.val)
    hSt2Info.1 (by rw [hSt2Info.2.1]; decide) hSt2Info.2.2.1 hSt2Info.2.2.2
  rw [hPost2.2.1]
  exact learnFromPrevCslu_head_wBias_twoStep
    { s1 with actRng := sel1.2, sigmaR := Binary32.one } pr1 (getB32 qVals1 act1.val) hs1Cfg
    hs1BetaBias (hs1HBias _) (hs1VBias _) (hs1WBias _) (hQ1 _) hpr1Q

theorem csluStep_twoStep_wBias_entry (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface)
    (hTok0 : p0.obs.tokens = [])
    (hMask0 : ∀ i : Fin w.iface.maxScalars, p0.obs.scalarMask.get i = false)
    (hTok1 : p1.obs.tokens = [])
    (hMask1 : ∀ i : Fin w.iface.maxScalars, p1.obs.scalarMask.get i = false)
    (hRew : p1.reward = Binary32.one) :
    let s0 := csluWireFactory.init w seed
    let s1 := (csluWireFactory.step w s0 p0).2
    let s2 := (csluWireFactory.step w s1 p1).2
    ∃ pa : Fin w.iface.maxActions.word.toNat,
      s1.head.wBias[pa.val]? = some .zero ∧
      s2.head.wBias[pa.val]? = some twoStepBiasNewConst := by
  intro s0 s1 s2
  have hs0Eq : s0 = CsluState.initialWith defaultCsluOps w (Acorn.Cslu.Config.forWire w) seed :=
    csluWireFactory_init_eq w seed
  have hs0Wf : Acorn.Cslu.WellFormedState w s0 := Acorn.Cslu.csluWireInit_wellFormed w seed
  have hs0Cfg : s0.cfg = Acorn.Cslu.Config.forWire w := csluWireFactory_init_cfg w seed
  have hInit := initialWith_fields defaultCsluOps w (Acorn.Cslu.Config.forWire w) seed
  rw [← hs0Eq] at hInit
  rcases hInit with ⟨hs0Step, hs0Prev, hs0P0, hs0P1, hs0Sig, hs0BvArr, hs0HCurArr, hs0ValBArr,
    hs0WBiasArr, hs0HBiasArr, hs0VBiasArr, hs0BetaBiasArr⟩
  have hs0Bv : ∀ i, getB32 s0.mem.params.bv i = .zero := fun i => by
    rw [hs0BvArr]; exact getB32_replicate_zero _ i
  have hs0HCur : ∀ i, IsZero32 (getB32 s0.mem.dyn.hCur i) := fun i => by
    rw [hs0HCurArr, getB32_replicate_zero]; exact isZero32_zero
  have hs0ValB : ∀ u, getB32 s0.sparse.valB u = .zero := fun u => by
    rw [hs0ValBArr]; exact getB32_replicate_zero _ u
  have hs0WBias : ∀ a, getB32 s0.head.wBias a = .zero := fun a => by
    rw [hs0WBiasArr]; exact getB32_replicate_zero _ a
  have hs0HBias : ∀ a, getB32 s0.head.hBias a = .zero := fun a => by
    rw [hs0HBiasArr]; exact getB32_replicate_zero _ a
  have hs0VBias : ∀ a, getB32 s0.head.vBias a = .zero := fun a => by
    rw [hs0VBiasArr]; exact getB32_replicate_zero _ a
  have hs0WLinF : ∀ i, (getB32 s0.head.wLin i).Finite :=
    arrayAll_getB32_finite _ hs0Wf.headWf.wLinFinite
  have hs0WNlF : ∀ i, (getB32 s0.head.wNl i).Finite :=
    arrayAll_getB32_finite _ hs0Wf.headWf.wNlFinite
  have hs0WMemF : ∀ i, (getB32 s0.memHead.wMem i).Finite :=
    arrayAll_getB32_finite _ hs0Wf.memHeadWf.wMemFinite
  have hAlphaBias :
      (Acorn.Cslu.Config.forWire w).baseCfg.alphaInitBias = defaultAlphaInitBias := rfl
  have hs0BetaBias : ∀ a < w.iface.maxActions.word.toNat,
      getB32 s0.head.betaBias a =
        updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias
          (Portable.ln defaultAlphaInitBias) .zero := fun a ha => by
    rw [hs0BetaBiasArr, getB32_replicate_val _ _ _ ha, hAlphaBias, updateBetaOp_r2a2OpsFor_default]
  have hs1StepEq : s1 = (csluStep w s0 p0).2 := by
    dsimp only [s1]; rw [csluWireFactory_step_eq]
  have hs2StepEq : s2 = (csluStep w s1 p1).2 := by
    dsimp only [s2]; rw [csluWireFactory_step_eq]
  have hStep0 := csluStep_twoStep_step0 w s0 p0 hTok0 hMask0 hs0Cfg hs0Step hs0Prev hs0P0 hs0P1
    hs0Sig hs0Bv hs0HCur hs0ValB hs0WBias hs0WLinF hs0WNlF hs0WMemF
  rw [← hs1StepEq] at hStep0
  rcases hStep0 with ⟨hs1Cfg, hs1Head, hs1MemHead, hs1Sparse, hs1Params, hs1HCur, hs1Sig, hs1P0,
    hs1P1, hs1Step, pr1, hs1Prev, hpr1Q⟩
  have hs2Bias : s2.head.wBias = setB32 s1.head.wBias pr1.base.action.val twoStepBiasNewConst := by
    rw [hs2StepEq]
    exact csluStep_twoStep_step1 w s1 p1 pr1 hTok1 hMask1 hRew hs1Cfg hs1Step hs1Prev hs1P0 hs1P1
      hs1Sig (fun i => by rw [hs1Params]; exact hs0Bv i) hs1HCur
      (fun u => by rw [hs1Sparse]; exact hs0ValB u)
      (fun a => by rw [hs1Head]; exact hs0WBias a)
      (fun a => by rw [hs1Head]; exact hs0HBias a)
      (fun a => by rw [hs1Head]; exact hs0VBias a)
      (by rw [hs1Head]; exact hs0BetaBias _ pr1.base.action.isLt)
      (fun i => by rw [hs1Head]; exact hs0WLinF i)
      (fun i => by rw [hs1Head]; exact hs0WNlF i)
      (fun i => by rw [hs1MemHead]; exact hs0WMemF i)
      hpr1Q
  have hSz : s1.head.wBias.size = w.iface.maxActions.word.toNat := by
    rw [hs1Head, hs0WBiasArr]; exact Array.size_replicate
  have hLt : pr1.base.action.val < s1.head.wBias.size := by rw [hSz]; exact pr1.base.action.isLt
  refine ⟨pr1.base.action, ?_, ?_⟩
  · rw [Array.getElem?_eq_getElem hLt]
    have hZ := hs0WBias pr1.base.action.val
    rw [← hs1Head] at hZ
    unfold getB32 at hZ
    simp only [hLt, ↓reduceDIte] at hZ
    exact congrArg some hZ
  · rw [hs2Bias]
    unfold setB32
    simp [hLt]

private theorem csluTwoStepBiasNewConst_ne_zero : twoStepBiasNewConst ≠ .zero := by decide

theorem csluWireFactory_twoStep_wBias_changes (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface)
    (hTok0 : p0.obs.tokens = [])
    (hMask0 : ∀ i : Fin w.iface.maxScalars, p0.obs.scalarMask.get i = false)
    (hTok1 : p1.obs.tokens = [])
    (hMask1 : ∀ i : Fin w.iface.maxScalars, p1.obs.scalarMask.get i = false)
    (hRew : p1.reward = Binary32.one) :
    let s0 := csluWireFactory.init w seed
    let s1 := (csluWireFactory.step w s0 p0).2
    let s2 := (csluWireFactory.step w s1 p1).2
    s2.head.wBias ≠ s1.head.wBias := by
  intro s0 s1 s2 hEq
  rcases csluStep_twoStep_wBias_entry w seed p0 p1 hTok0 hMask0 hTok1 hMask1 hRew with
    ⟨pa, hs1, hs2⟩
  rw [hEq] at hs2
  rw [hs1] at hs2
  exact csluTwoStepBiasNewConst_ne_zero (Option.some.inj hs2).symm

end AcornVerif.Intent.CsluImplementation
