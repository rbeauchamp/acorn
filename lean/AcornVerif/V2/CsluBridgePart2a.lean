module

public import AcornVerif.V2.CsluBridgePart1c

import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2 hiding getB32_replicate_zero

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.CurrentDivision AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

theorem getB32_push_pred_gen {P : Binary32 → Prop} (arr : Array Binary32) (v : Binary32)
    (hArr : ∀ i, P (getB32 arr i)) (hV : P v) (hZ : P .zero) (i : Nat) :
    P (getB32 (arr.push v) i) := by
  unfold getB32
  by_cases hLt : i < (arr.push v).size
  · rw [dite_eq_left hLt]
    rw [Array.size_push] at hLt
    by_cases hOld : i < arr.size
    · rw [Array.getElem_push_lt hOld]
      have hi := hArr i; unfold getB32 at hi; rwa [dite_eq_left hOld] at hi
    · have hEq : i = arr.size := by omega
      subst hEq; rw [Array.getElem_push_eq]; exact hV
  · rw [dite_eq_right hLt]; exact hZ

theorem foldNatRec_const_cslu {α : Type} (rem start : Nat) (init : α)
    (f : α → Nat → CostedWith Acorn.Cslu.CsluSite α)
    (hStep : ∀ k, start ≤ k → k < start + rem → (f init k).val = init) :
    (foldNatRecCosted rem start init f).val = init := by
  induction rem generalizing start with
  | zero => unfold foldNatRecCosted; rw [CostedWith.op_val]
  | succ rem ih =>
    unfold foldNatRecCosted
    rw [CostedWith.charge_val, costedBind_val, hStep start le_rfl (by omega)]
    exact ih (start + 1) fun k h1 h2 => hStep k (by omega) (by omega)

theorem recForward_zeroObs (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs : Array Binary32)
    (hCfgM : cfg.memUnits = 16)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hBvOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 rec.params.bv i))
    (hHCurOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 rec.dyn.hCur i)) :
    let fwd := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg rec obs).val
    (∀ i, i < 16 →
      getB32 fwd.1 i = Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)) ∧
      getB32 fwd.2.1 i = Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)) ∧
      getB32 fwd.2.2 i = Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)))
        (Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)))) ∧
    (∀ i, (getB32 fwd.2.2 i).Finite) ∧
    (∀ i, i % 2 = 1 → IsZero32 (getB32 fwd.2.2 i)) := by
  have hUnit : ∀ i,
      (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val =
      (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)),
       Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)),
       Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
         (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)))
         (Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)))) := by
    intro i
    unfold Acorn.Cslu.recForwardUnitCosted foldNatCosted
    simp only [costedBind_val, CostedWith.op_val]
    have hFold :
        (foldNatRecCosted cfg.sparseFanIn 0
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 rec.params.bg i)),
           Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 rec.params.bv i)))
          fun (zg, zv) k =>
            let idx := i * cfg.sparseFanIn + k
            let ch := getNat rec.wiring.inIdx idx
            let xk := getB32 obs ch
            let next :=
              if xk == .zero then (zg, zv)
              else
                let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
                let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                  (getB32 rec.params.wg idx))
                let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                  (getB32 rec.params.wv idx))
                (zg.add (wg64.mul x64), zv.add (wv64.mul x64))
            CostedWith.op .sparseForward next).val =
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.params.bg i)),
         Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.params.bv i))) := by
      refine foldNatRec_const_cslu cfg.sparseFanIn 0 _ _ fun k _ _ => ?_
      rw [CostedWith.op_val]; simp [hObs]
    rw [hFold]
    have hAdG : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.params.bg i)))) = admit32 (getB32 rec.params.bg i) := by
      have hF := AcornVerif.Intent.R2A2CapImplementation.admit32_finite (getB32 rec.params.bg i)
      change admit32 (Conversion.narrow (Conversion.widen (admit32 (getB32 rec.params.bg i)))) = _
      rw [Conversion.narrow_widen_finite _ hF,
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hF]
    have hAdV : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.params.bv i)))) = admit32 (getB32 rec.params.bv i) := by
      have hF := AcornVerif.Intent.R2A2CapImplementation.admit32_finite (getB32 rec.params.bv i)
      change admit32 (Conversion.narrow (Conversion.widen (admit32 (getB32 rec.params.bv i)))) = _
      rw [Conversion.narrow_widen_finite _ hF,
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hF]
    rw [hAdG, hAdV]; rfl
  have hUnitOdd : ∀ i, i % 2 = 1 →
      IsZero32 (Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)))
        (Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)))) := by
    intro i hOdd
    have hV0 : IsZero32 (Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i))) := by
      rcases isZero32_cases (isZero32_admit32 (hBvOdd i hOdd)) with h | h <;> rw [h]
      · rw [(AcornVerif.Intent.CsluImplementation.unitAct32_props .zero).2.2.2.2.2.2.1]
        exact isZero32_zero
      · exact ⟨by decide, by decide⟩
    have hH0 := hHCurOdd i hOdd
    have hG := AcornVerif.Intent.CsluImplementation.unitAct32_props
      (admit32 (getB32 rec.params.bg i))
    have hAdH := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hH0.1
    have hAdG := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hG.1
    have hAdV := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hV0.1
    unfold Acorn.Cslu.csluStep32; dsimp only
    rw [hAdH, hAdG, hAdV]
    have hOmF := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
      AcornVerif.Intent.CsluImplementation.Internal.one64_finite
      (Conversion.widen_finite _ hG.1) (by
        rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
          numerical_widen_exact _ hG.1, abs_le]
        constructor <;> linarith [hG.2.1, hG.2.2.1])).1
    have hM1 := mul64_zero_right hOmF (widen_of_isZero32 hH0)
    have hM2 := mul64_zero_right (Conversion.widen_finite _ hG.1) (widen_of_isZero32 hV0)
    have hA := add64_zero_right hM1.1 hM2 (by rw [hM1.2, abs_zero]; norm_num)
    exact narrow_of_isZero64 ⟨hA.1, hA.2.trans hM1.2⟩
  unfold Acorn.Cslu.recForwardCosted foldNatCosted
  rw [hCfgM]
  have hLoop : ∀ rem start (gs vs hs : Array Binary32), start + rem = 16 →
      gs.size = start → vs.size = start → hs.size = start →
      (∀ i, i < start →
        getB32 gs i = Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)) ∧
        getB32 vs i = Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)) ∧
        getB32 hs i = Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
          (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)))
          (Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)))) →
      let out := (foldNatRecCosted rem start (gs, vs, hs) fun (gs, vs, hs) i =>
        CostedWith.bind (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i)
          fun (g, v, hNext) =>
            CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNext)).val
      out.2.2.size = 16 ∧
      ∀ i, i < 16 →
        getB32 out.1 i = Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)) ∧
        getB32 out.2.1 i = Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i)) ∧
        getB32 out.2.2 i = Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
          (Acorn.Cslu.unitAct32 .gate (admit32 (getB32 rec.params.bg i)))
          (Acorn.Cslu.unitAct32 .value (admit32 (getB32 rec.params.bv i))) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum _ _ hHSz hPre
      have hEq : start = 16 := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hHSz, hPre⟩
    | succ rem ih =>
      intro start gs vs hs hSum hGSz hVSz hHSz hPre
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, hUnit start, CostedWith.op_val]
      refine ih (start + 1) _ _ _ (by omega)
        (by rw [Array.size_push, hGSz]) (by rw [Array.size_push, hVSz])
        (by rw [Array.size_push, hHSz]) fun i hi => ?_
      have hPushAt : ∀ (a : Array Binary32) (x : Binary32) (j : Nat), a.size = start →
          j < start + 1 → getB32 (a.push x) j = if j < start then getB32 a j else x :=
        fun a x j hASz hj => by
        unfold getB32
        have hP : j < (a.push x).size := by rw [Array.size_push, hASz]; omega
        rw [dite_eq_left hP]
        by_cases hLt : j < start
        · rw [ite_eq_left hLt, dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
        · have hEq : j = start := by omega
          subst hEq
          rw [ite_eq_right (lt_irrefl j)]
          have hEqP := Array.getElem_push_eq (xs := a) (x := x)
          simpa only [hASz] using hEqP
      rw [hPushAt gs _ i hGSz hi, hPushAt vs _ i hVSz hi, hPushAt hs _ i hHSz hi]
      by_cases hLt : i < start
      · simp only [hLt, ↓reduceIte]; exact hPre i hLt
      · have hEq : i = start := by omega
        subst hEq; simp only [lt_irrefl, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
  obtain ⟨hSz, hAt⟩ := hLoop 16 0 (Array.mkEmpty 16) (Array.mkEmpty 16) (Array.mkEmpty 16)
    rfl rfl rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨hAt, fun i => ?_, fun i hOdd => ?_⟩
  · by_cases hi : i < 16
    · rw [(hAt i hi).2.2]
      exact (AcornVerif.Intent.CsluImplementation.csluStep32_props _ _ _).1
    · unfold getB32; rw [dite_eq_right (by rw [hSz]; omega)]
      exact AcornVerif.Intent.CsluImplementation.Internal.zero32_finite
  · by_cases hi : i < 16
    · rw [(hAt i hi).2.2]; exact hUnitOdd i hOdd
    · unfold getB32; rw [dite_eq_right (by rw [hSz]; omega)]; exact isZero32_zero

theorem forwardBankCslu_zeroObs {w : WireInterface} (s : Acorn.Cslu.CsluState w)
    (obs hNext : Array Binary32)
    (hInv : CsluZeroObsInv w s)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hHNextF : ∀ i, (getB32 hNext i).Finite)
    (hHNextOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 hNext i)) :
    let fwd := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs hNext).val
    (∀ u, IsZero32 (getB32 fwd.1 u)) ∧
    (∀ u, IsZero32 (getB32 fwd.2.1 u)) ∧
    (∀ u, IsZero32 (getB32 fwd.2.2 u)) := by
  have hCfg : s.cfg = Acorn.Cslu.Config.forWire w := hInv.cfg_eq
  have hSparse0 : ∀ (k : UnitKind) (p q : Binary32), IsZero32 p → IsZero32 q →
      IsZero32 (sparseUnit32 k p q) := by
    intro k p q hp hq
    unfold sparseUnit32; dsimp only
    have hp0 := isZero32_admit32 hp; have hq0 := isZero32_admit32 hq
    have hTp : IsZero32 (Portable.tanh (admit32 p)) := by
      rcases isZero32_cases hp0 with h | h <;> rw [h]
      · rw [tanh_zero]; exact isZero32_zero
      · exact ⟨by decide, by decide⟩
    cases k with
    | bilinear => exact isZero32_admit32 (mul32_zero_left_isZero hTp (tanh_finite _ hq0.1))
    | tanhGlu => exact isZero32_admit32 (mul32_zero_left_isZero hTp (sigmoid_finite _ hq0.1))
  have hP0 : ∀ u,
      let r := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
        s.cfg s.sparse obs u).val
      IsZero32 r.1 ∧ IsZero32 r.2.1 ∧ IsZero32 r.2.2 := by
    intro u
    unfold Acorn.Cslu.forwardPool0UnitCosted foldNatCosted
    simp only [costedBind_val, CostedWith.op_val]
    have hFold :
        (foldNatRecCosted (s.cfg.baseCfg.fanIn / 2) 0
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 s.sparse.valB u)),
           Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 s.sparse.gateB u)))
          fun (ps, qs) k =>
            let obsDim := max 1 s.cfg.baseCfg.obsDim
            let halfFan := s.cfg.baseCfg.fanIn / 2
            let base := u * halfFan
            let idxP := (u * 17 + k * 5) % obsDim
            let idxQ := (u * 17 + (halfFan + k) * 5) % obsDim
            let xp := getB32 obs idxP
            let xq := getB32 obs idxQ
            let ps' :=
              if xp == .zero then ps
              else ps.add ((Conversion.widen (getB32 s.sparse.valW (base + k))).mul
                (Conversion.widen xp))
            let qs' :=
              if xq == .zero then qs
              else qs.add ((Conversion.widen (getB32 s.sparse.gateW (base + k))).mul
                (Conversion.widen xq))
            CostedWith.op .sparseForward (ps', qs')).val =
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 s.sparse.valB u)),
         Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 s.sparse.gateB u))) := by
      refine foldNatRec_const_cslu _ 0 _ _ fun k _ _ => ?_
      rw [CostedWith.op_val]; simp [hObs]
    rw [hFold]
    have hp := narrow_of_isZero64 (widen_of_isZero32 (isZero32_admit32 (hInv.valB_zero u)))
    have hq := narrow_of_isZero64 (widen_of_isZero32 (isZero32_admit32 (hInv.gateB_zero u)))
    exact ⟨hSparse0 _ _ _ hp hq, hp, hq⟩
  have hP1 : ∀ u,
      let r := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps s.cfg s.sparse s.cross
        obs hNext u).val
      IsZero32 r.1 ∧ IsZero32 r.2.1 ∧ IsZero32 r.2.2 := by
    intro u
    unfold Acorn.Cslu.forwardPool1UnitCosted
    simp only [costedBind_val, CostedWith.op_val, hObs, BEq.rfl, ↓reduceIte]
    have hp := narrow_of_isZero64 (widen_of_isZero32 (isZero32_admit32 (hInv.valB_zero u)))
    have hQDot : IsZero64 (Acorn.Cslu.dotWideCosted s.cross.gateWMem hNext s.cfg.memUnits
        ((u - s.cfg.baseCfg.bankSize / 2) * s.cfg.memUnits)
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 s.sparse.gateB u)))).val := by
      have hM : s.cfg.memUnits = 16 := by rw [hCfg]; rfl
      have hB : s.cfg.baseCfg.bankSize = 64 := by rw [hCfg]; rfl
      rw [hM, hB]
      change IsZero64 (Acorn.Cslu.dotWideCosted s.cross.gateWMem hNext 16 ((u - 32) * 16) _).val
      unfold Acorn.Cslu.dotWideCosted foldNatCosted
      have hRec : ∀ rem start (acc : Binary64), start + rem = 16 → IsZero64 acc →
          IsZero64 (foldNatRecCosted rem start acc fun acc i =>
            let wi := getB32 s.cross.gateWMem ((u - 32) * 16 + i)
            let xi := getB32 hNext i
            let next :=
              if wi == .zero || xi == .zero then acc
              else acc.add ((Conversion.widen wi).mul (Conversion.widen xi))
            CostedWith.op .readoutDot next).val := by
        intro rem; induction rem with
        | zero => intro _ _ _ hA; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hA
        | succ rem ih =>
          intro start acc hSum hA
          unfold foldNatRecCosted
          rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
          apply ih (start + 1) _ (by omega)
          split
          · exact hA
          · have hMul : IsZero64 ((Conversion.widen
                (getB32 s.cross.gateWMem ((u - 32) * 16 + start))).mul
                (Conversion.widen (getB32 hNext start))) := by
              by_cases hEv : start % 2 = 0
              · exact mul64_zero_left
                  (widen_of_isZero32 (hInv.gateWMem_even_zero (u - 32) start (by omega) hEv))
                  (Conversion.widen_finite _ (hHNextF start))
              · exact mul64_zero_right
                  (Conversion.widen_finite _ (hInv.gateWMem_finite _))
                  (widen_of_isZero32 (hHNextOdd start (by omega)))
            have hAdd := add64_zero_right hA.1 hMul (by rw [hA.2, abs_zero]; norm_num)
            exact ⟨hAdd.1, hAdd.2.trans hA.2⟩
      exact hRec 16 0 _ rfl (widen_of_isZero32 (isZero32_admit32 (hInv.gateB_zero u)))
    have hq := narrow_of_isZero64 hQDot
    exact ⟨hSparse0 .bilinear _ _ hp hq, hp, hq⟩
  unfold Acorn.Cslu.forwardBankCsluCosted foldNatCosted
  have hRec : ∀ rem start (acc : Array Binary32 × Array Binary32 × Array Binary32),
      (∀ j, IsZero32 (getB32 acc.1 j)) →
      (∀ j, IsZero32 (getB32 acc.2.1 j)) →
      (∀ j, IsZero32 (getB32 acc.2.2 j)) →
      let out := (foldNatRecCosted rem start acc fun (fs, ps, qs) u =>
        CostedWith.bind
          (CostedWith.ite (decide (u < s.cfg.baseCfg.bankSize / 2))
            (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps s.cfg s.sparse
              obs u)
            (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps s.cfg s.sparse
              s.cross obs hNext u))
          fun (f, p, q) =>
            CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q)).val
      (∀ j, IsZero32 (getB32 out.1 j)) ∧
      (∀ j, IsZero32 (getB32 out.2.1 j)) ∧
      (∀ j, IsZero32 (getB32 out.2.2 j)) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ h1 h2 h3; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨h1, h2, h3⟩
    | succ rem ih =>
      intro start acc h1 h2 h3
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.ite_val,
        CostedWith.op_val]
      have hRes :
          let r := (if decide (start < s.cfg.baseCfg.bankSize / 2) = true then
            (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps s.cfg s.sparse obs
              start).val
          else
            (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps s.cfg s.sparse s.cross
              obs hNext start).val)
          IsZero32 r.1 ∧ IsZero32 r.2.1 ∧ IsZero32 r.2.2 := by
        split
        · exact hP0 start
        · exact hP1 start
      exact ih (start + 1) _
        (getB32_push_pred_gen acc.1 _ h1 hRes.1 isZero32_zero)
        (getB32_push_pred_gen acc.2.1 _ h2 hRes.2.1 isZero32_zero)
        (getB32_push_pred_gen acc.2.2 _ h3 hRes.2.2 isZero32_zero)
  exact hRec s.cfg.baseCfg.bankSize 0 _
    (fun j => by unfold getB32; simp [isZero32_zero])
    (fun j => by unfold getB32; simp [isZero32_zero])
    (fun j => by unfold getB32; simp [isZero32_zero])

theorem evalQValuesCslu_zeroObs {w : WireInterface} (s : Acorn.Cslu.CsluState w)
    (obs feats hNext : Array Binary32)
    (hInv : CsluZeroObsInv w s)
    (hObs : ∀ j, IsZero32 (getB32 obs j))
    (hFeats : ∀ j, IsZero32 (getB32 feats j))
    (hBiasB : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 s.head.wBias a.val).Finite ∧ |numerical32 (getB32 s.head.wBias a.val)| ≤ 512)
    (a : Fin w.iface.maxActions.word.toNat) :
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats hNext).val
    let q0 := Conversion.widen (admit32 (getB32 s.head.wBias a.val))
    let q2 := (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
      (a.val * s.cfg.baseCfg.bankSize)
      (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim
        (a.val * s.cfg.baseCfg.obsDim) q0).val).val
    getB32 qVals a.val = admit32 (Conversion.narrow
      (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits
        (a.val * s.cfg.memUnits) q2).val) ∧
    q2.Finite ∧ numerical64 q2 = numerical32 (getB32 s.head.wBias a.val) := by
  have hQValAt : ∀ rem start (acc : Array Binary32),
      start + rem = w.iface.maxActions.word.toNat → acc.size = start →
      (∀ k : Fin w.iface.maxActions.word.toNat, k.val < start →
        getB32 acc k.val = admit32 (Conversion.narrow
          (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits (k.val * s.cfg.memUnits)
            (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
              (k.val * s.cfg.baseCfg.bankSize)
              (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim
                (k.val * s.cfg.baseCfg.obsDim)
                (Conversion.widen (admit32 (getB32 s.head.wBias k.val)))).val).val).val)) →
      getB32 (foldNatRecCosted rem start acc fun out k =>
        let q0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 s.head.wBias k))
        CostedWith.bind (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim
            (k * s.cfg.baseCfg.obsDim) q0)
          fun q1 =>
            CostedWith.bind (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
                (k * s.cfg.baseCfg.bankSize) q1)
              fun q2 =>
                CostedWith.bind (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits
                    (k * s.cfg.memUnits) q2)
                  fun q3 =>
                    CostedWith.op .readoutDot (out.push
                      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                        (Conversion.narrow q3)))).val
        a.val = admit32 (Conversion.narrow
          (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits (a.val * s.cfg.memUnits)
            (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
              (a.val * s.cfg.baseCfg.bankSize)
              (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim
                (a.val * s.cfg.baseCfg.obsDim)
                (Conversion.widen (admit32 (getB32 s.head.wBias a.val)))).val).val).val) := by
    intro rem; induction rem with
    | zero =>
      intro start acc hSum _ hPre
      unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact hPre a (by have := a.isLt; omega)
    | succ rem ih =>
      intro start acc hSum hSz hPre
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val]
      simp only [costedBind_val, CostedWith.op_val]
      set v := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        (Acorn.Cslu.dotWideCosted s.memHead.wMem hNext s.cfg.memUnits (start * s.cfg.memUnits)
          (Acorn.Cslu.dotWideCosted s.head.wNl feats s.cfg.baseCfg.bankSize
            (start * s.cfg.baseCfg.bankSize)
            (Acorn.Cslu.dotWideCosted s.head.wLin obs s.cfg.baseCfg.obsDim
              (start * s.cfg.baseCfg.obsDim)
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 s.head.wBias start)))).val).val).val)
      refine ih (start + 1) (acc.push v) (by omega) (by rw [Array.size_push, hSz]) fun k hk => ?_
      unfold getB32
      have hP : k.val < (acc.push v).size := by rw [Array.size_push, hSz]; omega
      rw [dite_eq_left hP]
      by_cases hLt : k.val < start
      · rw [Array.getElem_push_lt (by omega)]
        have hp := hPre k hLt; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
      · have hEq : k.val = start := by omega
        have hEqP := Array.getElem_push_eq (xs := acc) (x := v)
        rw [show (acc.push v)[k.val]'hP = v by subst hEq; simpa only [hSz] using hEqP]
        rw [hEq]; rfl
  have hB := hBiasB a
  have hAdB : admit32 (getB32 s.head.wBias a.val) = getB32 s.head.wBias a.val :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hB.1
  have hQ0F : (Conversion.widen (admit32 (getB32 s.head.wBias a.val))).Finite := by
    rw [hAdB]; exact Conversion.widen_finite _ hB.1
  have hQ0V : numerical64 (Conversion.widen (admit32 (getB32 s.head.wBias a.val))) =
      numerical32 (getB32 s.head.wBias a.val) := by
    rw [hAdB]; exact numerical_widen_exact _ hB.1
  have hQ1 := dotWide_preserves_of_zero_xs s.head.wLin obs s.cfg.baseCfg.obsDim
    (a.val * s.cfg.baseCfg.obsDim) _ hQ0F (by rw [hQ0V]; exact hB.2)
    (fun i _ => (hInv.wLin_zero _).1) (fun i _ => hObs i)
  have hQ2 := dotWide_preserves_of_zero_xs s.head.wNl feats s.cfg.baseCfg.bankSize
    (a.val * s.cfg.baseCfg.bankSize) _ hQ1.1 (by rw [hQ1.2, hQ0V]; exact hB.2)
    (fun i _ => hInv.wNl_finite _) (fun i _ => hFeats i)
  refine ⟨?_, hQ2.1, hQ2.2.trans (hQ1.2.trans hQ0V)⟩
  unfold Acorn.Cslu.evalQValuesCsluCosted foldNatCosted
  exact hQValAt w.iface.maxActions.word.toNat 0 _ (Nat.zero_add _) rfl
    (fun _ h => absurd h (Nat.not_lt_zero _))

theorem updateWeightSlice_isZero_preserves (ops : R2A2CapOps)
    (hAd : ops.admitWord = admitWord32) (hSt : ops.stepSize = stepSize32)
    (td scale : Binary32) (count base : Nat)
    (xs ws betas hs : Array Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 256)
    (hScF : scale.Finite) (hScLo : 0 ≤ numerical32 scale) (hScHi : numerical32 scale ≤ 1)
    (hBetas : ∀ i, i < count → (stepSize32 (getB32 betas (base + i))).Finite ∧
      0 ≤ numerical32 (stepSize32 (getB32 betas (base + i))) ∧
      numerical32 (stepSize32 (getB32 betas (base + i))) ≤ 1)
    (hWsF : ∀ idx, (getB32 ws idx).Finite ∧ |numerical32 (getB32 ws idx)| ≤ 512)
    (hXs : ∀ i, i < count → IsZero32 (getB32 xs i)) :
    let out := (updateWeightSliceCosted ops defaultWeightBound.negate defaultWeightBound
      td scale count base xs ws betas hs).val.1
    out.size = ws.size ∧
    (∀ idx, (getB32 out idx).Finite ∧
      numerical32 (getB32 out idx) = numerical32 (getB32 ws idx)) := by
  have hStep : ∀ (wOld x b : Binary32),
      wOld.Finite → |numerical32 wOld| ≤ 512 →
      IsZero32 x → (stepSize32 b).Finite → 0 ≤ numerical32 (stepSize32 b) →
      numerical32 (stepSize32 b) ≤ 1 →
      let ai := admitOp ops ((stepSizeOp ops b).mul scale)
      let stp := (ai.mul td).mul x
      let wNew := (wOld.add stp).saturate defaultWeightBound.negate defaultWeightBound
      wNew.Finite ∧ numerical32 wNew = numerical32 wOld := by
    intro wOld x b hwF hwB hx hbF hb0 hb1; dsimp only
    have hM := binary32_rounded_mul (stepSize32 b) scale hbF hScF (by
      rw [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hScLo]; nlinarith)
    have hAdEq : admitOp ops ((stepSizeOp ops b).mul scale) = (stepSize32 b).mul scale := by
      unfold admitOp stepSizeOp; rw [hAd, hSt]
      exact AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hM.1
    rw [hAdEq]
    have hAiB : |numerical32 ((stepSize32 b).mul scale)| ≤ 2 := by
      have hRel := binary32_mul_relative (stepSize32 b) scale hbF hScF hM.1
      have hE := abs_le.mp hRel
      have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
      have hProd : |numerical32 (stepSize32 b) * numerical32 scale| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hScLo]; nlinarith
      rw [abs_le]; constructor <;> linarith [abs_le.mp hProd]
    have hAiTd := (binary32_rounded_mul _ td hM.1 hTdF (by
      rw [abs_mul]; nlinarith [hAiB, hTdB, abs_nonneg (numerical32 td)])).1
    have hStp0 := mul32_zero_right_isZero hAiTd hx
    have hAdd := b32_add_signedZero_num wOld _ hwF (hwB.trans (by norm_num))
      (isZero32_cases hStp0)
    have hSat := saturate_weightBound_id _ hAdd.1 (by rw [hAdd.2]; exact hwB)
    rw [hSat]; exact hAdd
  unfold updateWeightSliceCosted foldNatCosted
  have hRec : ∀ rem start (wArr hArr : Array Binary32), start + rem = count →
      wArr.size = ws.size →
      (∀ idx, (getB32 wArr idx).Finite ∧
        numerical32 (getB32 wArr idx) = numerical32 (getB32 ws idx)) →
      let out := (foldNatRecCosted rem start (wArr, hArr) fun (wArr, hArr) i =>
        let idx := base + i
        let xi := getB32 xs i
        let ai := admitOp ops ((stepSizeOp ops (getB32 betas idx)).mul scale)
        let step := (ai.mul td).mul xi
        let wNew := ((getB32 wArr idx).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        let decay := clampNonnegOp ops (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 hArr idx).mul decay).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        CostedWith.op .weightUpdate (setB32 wArr idx wNew, setB32 hArr idx hNew)).val.1
      out.size = ws.size ∧
      (∀ idx, (getB32 out idx).Finite ∧
        numerical32 (getB32 out idx) = numerical32 (getB32 ws idx)) := by
    intro rem; induction rem with
    | zero =>
      intro _ wArr _ _ hSz hW; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hW⟩
    | succ rem ih =>
      intro start wArr hArr hSum hSz hW
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hCur := hW (base + start)
      have hWsCur := hWsF (base + start)
      have hB := hBetas start (by omega)
      have hS := hStep (getB32 wArr (base + start)) (getB32 xs start)
        (getB32 betas (base + start)) hCur.1 (by rw [hCur.2]; exact hWsCur.2)
        (hXs start (by omega)) hB.1 hB.2.1 hB.2.2
      refine ih (start + 1) _ _ (by omega) (setB32_size_eq wArr _ _ ▸ hSz) fun idx => ?_
      by_cases hE : idx = base + start
      · subst hE
        by_cases hLt : base + start < wArr.size
        · rw [getB32_setB32_eq wArr _ _ hLt]; exact ⟨hS.1, hS.2.trans hCur.2⟩
        · unfold setB32; rw [dite_eq_right hLt]; exact hW _
      · rw [getB32_setB32_ne wArr _ idx _ hE]; exact hW idx
  exact hRec count 0 ws hs (Nat.zero_add count) rfl (fun idx => ⟨(hWsF idx).1, rfl⟩)

theorem updateWeightSlice_odd_preserves (ops : R2A2CapOps)
    (hAd : ops.admitWord = admitWord32) (hSt : ops.stepSize = stepSize32)
    (td scale : Binary32) (base : Nat)
    (xs ws betas hs : Array Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 256)
    (hScF : scale.Finite) (hScLo : 0 ≤ numerical32 scale) (hScHi : numerical32 scale ≤ 1)
    (hBetas : ∀ i, i < 16 → (stepSize32 (getB32 betas (base + i))).Finite ∧
      0 ≤ numerical32 (stepSize32 (getB32 betas (base + i))) ∧
      numerical32 (stepSize32 (getB32 betas (base + i))) ≤ 1)
    (hXsOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 xs i))
    (hBaseMod : base % 16 = 0)
    (hWsF : ∀ idx, (getB32 ws idx).Finite ∧ |numerical32 (getB32 ws idx)| ≤ 512)
    (hWsOdd : ∀ a i, i < 16 → i % 2 = 1 → IsZero32 (getB32 ws (a * 16 + i))) :
    let out := (updateWeightSliceCosted ops defaultWeightBound.negate defaultWeightBound
      td scale 16 base xs ws betas hs).val.1
    out.size = ws.size ∧
    (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) ∧
    (∀ a i, i < 16 → i % 2 = 1 → IsZero32 (getB32 out (a * 16 + i))) := by
  have hSatB : ∀ x : Binary32,
      let y := x.saturate defaultWeightBound.negate defaultWeightBound
      y.Finite ∧ |numerical32 y| ≤ 512 := fun x => by
    have hNegF : defaultWeightBound.negate.Finite := by decide
    have hPosF : defaultWeightBound.Finite := by decide
    have hNegV : numerical32 defaultWeightBound.negate = -512 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
    have hPosV := AcornVerif.Intent.R2A2CapImplementation.Internal.defaultWeightBound_val
    have hS := AcornVerif.Intent.R2A2CapImplementation.Internal.saturate32_exact
      defaultWeightBound.negate defaultWeightBound x hNegF hPosF (by rw [hNegV, hPosV]; norm_num)
    exact ⟨hS.1, abs_le.mpr ⟨by linarith [hS.2.1, hNegV], by linarith [hS.2.2.1, hPosV]⟩⟩
  have hRec : ∀ rem start (wArr hArr : Array Binary32), start + rem = 16 →
      wArr.size = ws.size →
      (∀ idx, (getB32 wArr idx).Finite ∧ |numerical32 (getB32 wArr idx)| ≤ 512) →
      (∀ a i, i < 16 → i % 2 = 1 → IsZero32 (getB32 wArr (a * 16 + i))) →
      let out := (foldNatRecCosted rem start (wArr, hArr) fun (wArr, hArr) i =>
        let idx := base + i
        let xi := getB32 xs i
        let ai := admitOp ops ((stepSizeOp ops (getB32 betas idx)).mul scale)
        let step := (ai.mul td).mul xi
        let wNew := ((getB32 wArr idx).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        let decay := clampNonnegOp ops (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 hArr idx).mul decay).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        CostedWith.op .weightUpdate (setB32 wArr idx wNew, setB32 hArr idx hNew)).val.1
      out.size = ws.size ∧
      (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) ∧
      (∀ a i, i < 16 → i % 2 = 1 → IsZero32 (getB32 out (a * 16 + i))) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ _ hSz hF hO; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hF, hO⟩
    | succ rem ih =>
      intro start wArr hArr hSum hSz hF hO
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      refine ih (start + 1) _ _ (by omega) (setB32_size_eq wArr _ _ ▸ hSz)
        (fun idx => by
          by_cases hE : idx = base + start
          · subst hE
            by_cases hLt : base + start < wArr.size
            · rw [getB32_setB32_eq wArr _ _ hLt]; exact hSatB _
            · unfold setB32; rw [dite_eq_right hLt]; exact hF _
          · rw [getB32_setB32_ne wArr _ idx _ hE]; exact hF idx)
        fun a i hi hOdd => ?_
      by_cases hE : a * 16 + i = base + start
      · have hStOdd : start % 2 = 1 := by omega
        have hCur0 : IsZero32 (getB32 wArr (base + start)) := hE ▸ hO a i hi hOdd
        have hB := hBetas start (by omega)
        have hM := binary32_rounded_mul (stepSize32 (getB32 betas (base + start))) scale
          hB.1 hScF (by rw [abs_mul, abs_of_nonneg hB.2.1, abs_of_nonneg hScLo]; nlinarith)
        have hAdEq : admitOp ops ((stepSizeOp ops (getB32 betas (base + start))).mul scale) =
            (stepSize32 (getB32 betas (base + start))).mul scale := by
          unfold admitOp stepSizeOp; rw [hAd, hSt]
          exact AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hM.1
        have hAiB : |numerical32 ((stepSize32 (getB32 betas (base + start))).mul scale)| ≤ 2 := by
          have hRel := binary32_mul_relative (stepSize32 (getB32 betas (base + start)))
            scale hB.1 hScF hM.1
          have hE' := abs_le.mp hRel
          have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
          have hProd : |numerical32 (stepSize32 (getB32 betas (base + start))) *
              numerical32 scale| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hB.2.1, abs_of_nonneg hScLo]; nlinarith
          rw [abs_le]; constructor <;> linarith [abs_le.mp hProd]
        have hAiTd := (binary32_rounded_mul _ td hM.1 hTdF (by
          rw [abs_mul]; nlinarith [hAiB, hTdB, abs_nonneg (numerical32 td)])).1
        have hStp0 := mul32_zero_right_isZero hAiTd (hXsOdd start (by omega) hStOdd)
        rw [hE]
        by_cases hLt : base + start < wArr.size
        · rw [getB32_setB32_eq wArr _ _ hLt, hAdEq]
          have hA0 := add32_zero_isZero hCur0 hStp0
          have hS0 := saturate_weightBound_id _ hA0.1 (by rw [hA0.2, abs_zero]; norm_num)
          rw [hS0]; exact hA0
        · unfold setB32; rw [dite_eq_right hLt]; exact hCur0
      · rw [getB32_setB32_ne wArr _ _ _ hE]; exact hO a i hi hOdd
  unfold updateWeightSliceCosted foldNatCosted
  exact hRec 16 0 ws hs rfl rfl hWsF hWsOdd

theorem updateBlockBetas_props (w : WireInterface) (cfg : Acorn.Cslu.Config)
    (hCfg : cfg = Acorn.Cslu.Config.forWire w) (block : Block)
    (hBlock : block = .linear ∨ block = .nonlinear) (count base : Nat)
    (td : Binary32) (xs betas hs vs : Array Binary32) (hSz : base + count ≤ betas.size) :
    let out := (updateBlockBetasCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg)
      cfg.baseCfg block count base td xs betas hs vs).val
    out.2.1.size = betas.size ∧
    out.2.2.1.Finite ∧ 0 ≤ numerical32 out.2.2.1 ∧ numerical32 out.2.2.1 ≤ 1 ∧
    ∀ i, i < count → (stepSize32 (getB32 out.1 (base + i))).Finite ∧
      0 ≤ numerical32 (stepSize32 (getB32 out.1 (base + i))) ∧
      numerical32 (stepSize32 (getB32 out.1 (base + i))) ≤ 1 := by
  subst hCfg
  have hEtaF : ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).Finite ∧
      0 < numerical32 ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block) ∧
      numerical32 ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block) ≤ 1 / 4 := by
    have hV := AcornVerif.Intent.R2A2CapImplementation.Internal.defaultEtaLin_val
    rcases hBlock with rfl | rfl
    · rw [show ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf .linear) = defaultEtaLin from rfl]
      exact ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩
    · rw [show ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf .nonlinear) = defaultEtaLin from rfl]
      exact ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩
  have hLoop : ∀ rem start (bArr : Array Binary32) (eff : Binary32) (vArr : Array Binary32),
      start + rem = count → bArr.size = betas.size → eff.Finite →
      (∀ i, i < start → (stepSize32 (getB32 bArr (base + i))).Finite ∧
        0 ≤ numerical32 (stepSize32 (getB32 bArr (base + i))) ∧
        numerical32 (stepSize32 (getB32 bArr (base + i))) ≤ 1) →
      let out := (foldNatRecCosted rem start (bArr, eff, vArr) fun (bArr, acc, vArr) i =>
        let idx := base + i
        let xi := getB32 xs i
        let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        let (vNew, dB) := computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
          (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp rOps (Acorn.Cslu.Config.forWire w).baseCfg block
          (getB32 bArr idx) dB
        let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
      out.1.size = betas.size ∧ out.2.1.Finite ∧
      ∀ i, i < count → (stepSize32 (getB32 out.1 (base + i))).Finite ∧
        0 ≤ numerical32 (stepSize32 (getB32 out.1 (base + i))) ∧
        numerical32 (stepSize32 (getB32 out.1 (base + i))) ≤ 1 := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hBSz hEF hB
      have hEq : start = count := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hBSz, hEF, hB⟩
    | succ rem ih =>
      intro start bArr eff vArr hSum hBSz hEF hB
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hUB := AcornVerif.Intent.R2A2CapImplementation.updateBeta32_and_stepSize32_bounds
        w block (getB32 bArr (base + start))
        (computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          (Acorn.Cslu.Config.forWire w).baseCfg td (getB32 xs start)
          (getB32 hs (base + start)) (getB32 vArr (base + start))).2
      refine ih (start + 1) _ _ _ (by omega) (setB32_size_eq bArr _ _ ▸ hBSz)
        (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _) fun i hi => ?_
      by_cases hE : i = start
      · subst hE; rw [getB32_setB32_eq bArr (base + i) _ (by omega)]
        have hEtaEq : (Acorn.Cslu.Config.forWire w).baseCfg.etaOf block =
            (Config.forWire w).etaOf block := rfl
        have hHi : numerical32 ((Config.forWire w).etaOf block) ≤ 1 / 4 := hEtaEq ▸ hEtaF.2.2
        exact ⟨hUB.2.2.2.1, le_of_lt hUB.2.2.2.2.1, hUB.2.2.2.2.2.trans (by linarith)⟩
      · rw [getB32_setB32_ne bArr (base + start) (base + i) _ (by omega)]; exact hB i (by omega)
  have hLoop2Sz : ∀ rem start (bArr : Array Binary32) (dDecay : Binary32),
      bArr.size = betas.size →
      (foldNatRecCosted rem start bArr fun bArr i =>
        let idx := base + i
        let next :=
          if abs32 (getB32 xs i) != .zero then
            setB32 bArr idx (updateBetaOp
              (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
              (Acorn.Cslu.Config.forWire w).baseCfg block (getB32 bArr idx) dDecay)
          else bArr
        CostedWith.op .metaBeta next).val.size = betas.size := by
    intro rem; induction rem with
    | zero => intro _ _ _ h; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact h
    | succ rem ih =>
      intro start bArr dDecay h
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      apply ih (start + 1); split
      · exact (setB32_size_eq bArr _ _).trans h
      · exact h
  unfold updateBlockBetasCosted foldNatCosted
  simp only [costedBind_val, CostedWith.ite_val]
  set res := (foldNatRecCosted count 0 (betas, (Binary32.zero : Binary32), vs)
    fun (bArr, acc, vArr) i =>
      let idx := base + i
      let xi := getB32 xs i
      let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
      let (vNew, dB) := computeDb rOps (Acorn.Cslu.Config.forWire w).baseCfg td xi
        (getB32 hs idx) (getB32 vArr idx)
      let bNew := updateBetaOp rOps (Acorn.Cslu.Config.forWire w).baseCfg block
        (getB32 bArr idx) dB
      let term := admitOp rOps ((stepSizeOp rOps bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta
        (setB32 bArr idx bNew, admitOp rOps (acc.add term), setB32 vArr idx vNew)).val
  obtain ⟨hSz1, hEffF, hBetas'⟩ := hLoop count 0 betas .zero vs (Nat.zero_add count) rfl
    (by decide) (fun _ h => absurd h (Nat.not_lt_zero _))
  by_cases hLt : ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).less res.2.1 = true
  · rw [ite_eq_left hLt, CostedWith.op_val]
    have hEtaLtEff : numerical32 ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block) <
        numerical32 res.2.1 := by
      have hL := hLt
      rw [numerical32_less _ _ hEtaF.1 hEffF] at hL
      exact of_decide_eq_true hL
    have hDivF : (((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).div res.2.1).Finite := by
      have hBnd : |numerical32 ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block) /
          numerical32 res.2.1| ≤ 1 := by
        rw [abs_of_pos (div_pos hEtaF.2.1 (by linarith)), div_le_one (by linarith)]
        exact le_of_lt hEtaLtEff
      exact b32_div_finite_of_unit _ _ hEtaF.1 hEffF (ne_of_gt (by linarith)) hBnd
    have hDivR := binary32_div_roundNearestEven _ _ hEtaF.1 hEffF (ne_of_gt (by linarith)) hDivF
    have hAdEq : admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w))
        (((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).div res.2.1) =
        ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).div res.2.1 :=
      AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hDivF
    rw [hAdEq]
    have hLo : (0 : ℚ) ≤ numerical32 (((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).div
        res.2.1) := by
      apply (Rat.cast_le (K := ℝ)).mp; rw [hDivR, Rat.cast_zero]
      have hZ := roundNearestEven_exact32 .zero (by decide)
      rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, Rat.cast_zero] at hZ
      rw [← hZ]; exact roundNearestEven_mono Format.binary32 (by
        have h1 : (0 : ℝ) < numerical32 ((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block) :=
          Rat.cast_pos.mpr hEtaF.2.1
        have h2 : (0 : ℝ) < numerical32 res.2.1 := Rat.cast_pos.mpr (by linarith)
        exact le_of_lt (div_pos h1 h2))
    have hHi : numerical32 (((Acorn.Cslu.Config.forWire w).baseCfg.etaOf block).div res.2.1) ≤
        1 := by
      apply (Rat.cast_le (K := ℝ)).mp; rw [hDivR, Rat.cast_one]
      have h1 := roundNearestEven_exact32 Binary32.one (by decide)
      rw [AcornVerif.Intent.CsluImplementation.Internal.one32_val, Rat.cast_one] at h1
      rw [← h1]; exact roundNearestEven_mono Format.binary32 (by
        have h2 : (0 : ℝ) < numerical32 res.2.1 := Rat.cast_pos.mpr (by linarith)
        rw [div_le_one h2]; exact Rat.cast_le.mpr (le_of_lt hEtaLtEff))
    exact ⟨hLoop2Sz count 0 res.1 _ hSz1, hDivF, hLo, hHi, hBetas'⟩
  · rw [ite_eq_right hLt, CostedWith.op_val]
    exact ⟨hSz1, AcornVerif.Intent.CsluImplementation.Internal.one32_finite,
      by rw [AcornVerif.Intent.CsluImplementation.Internal.one32_val]; norm_num,
      by rw [AcornVerif.Intent.CsluImplementation.Internal.one32_val], hBetas'⟩

theorem bankUnitSteps_zero_of_vZero (w : WireInterface)
    (td wOut pPre qPre spLr vSpOld : Binary32) (isBil : Bool)
    (hTdF : td.Finite) (hSpLr : spLr.Finite) (hv0 : IsZero32 vSpOld)
    (hCase : IsZero32 wOut ∨ (isBil = true ∧ IsZero32 pPre ∧ IsZero32 qPre)) :
    let res := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
      td wOut pPre qPre spLr vSpOld isBil
    IsZero32 res.1 ∧ IsZero32 res.2.1 ∧ IsZero32 res.2.2 := by
  unfold Acorn.Cslu.bankUnitSteps; dsimp only
  have hGpGq : ∀ (gP gQ : Binary32), IsZero32 gP → IsZero32 gQ →
      let ap := abs32 gP
      let aq := abs32 gQ
      let gMag := if ap.less aq then aq else ap
      let vSp' := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
        (Acorn.Cslu.Config.forWire w) vSpOld gMag)
      let denom := (Conversion.widen vSp').add
        (Conversion.widen (Acorn.Cslu.admitNonneg32 (Acorn.Cslu.Config.forWire w).epsSlot))
      let rp := (Conversion.narrow ((Conversion.widen gP).div denom)).saturate
        Binary32.one.negate Binary32.one
      let rq := (Conversion.narrow ((Conversion.widen gQ).div denom)).saturate
        Binary32.one.negate Binary32.one
      IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (spLr.mul rp)) ∧
      IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (spLr.mul rq)) ∧
      IsZero32 vSp' := by
    intro gP gQ hgp hgq; dsimp only
    rw [abs32_of_isZero32 hgp, abs32_of_isZero32 hgq]
    have hVSp' : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
        (Acorn.Cslu.Config.forWire w) vSpOld
        (if Binary32.zero.less .zero = true then .zero else .zero)) = .zero := by
      change Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
        (Acorn.Cslu.Config.forWire w) vSpOld
        (if Binary32.zero.less .zero = true then .zero else .zero)) = .zero
      have hLv : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
      have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
      unfold Acorn.Cslu.slotScaleUpdate32; dsimp only; rw [hLv, hEps]
      rcases isZero32_cases hv0 with rfl | rfl <;> decide
    have hEps : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.Config.forWire w).epsSlot =
        Acorn.Cslu.defaultEpsSlot := by
      change Acorn.Cslu.admitNonneg32 Acorn.Cslu.defaultEpsSlot = Acorn.Cslu.defaultEpsSlot; decide
    rw [hVSp', hEps]
    have hRat0 : ∀ (g : Binary32), IsZero32 g →
        IsZero32 ((Conversion.narrow ((Conversion.widen g).div
          ((Conversion.widen Binary32.zero).add
            (Conversion.widen Acorn.Cslu.defaultEpsSlot)))).saturate
          Binary32.one.negate Binary32.one) := fun g hg => by
      rcases isZero32_cases hg with rfl | rfl <;> exact ⟨by decide, by decide⟩
    exact ⟨isZero32_admit32 (mul32_zero_right_isZero hSpLr (hRat0 gP hgp)),
      isZero32_admit32 (mul32_zero_right_isZero hSpLr (hRat0 gQ hgq)), isZero32_zero⟩
  rcases hCase with hW0 | ⟨rfl, hP, hQ⟩
  · have hBase0 := isZero32_admit32 (mul32_zero_right_isZero hTdF hW0)
    cases isBil <;>
    exact hGpGq _ _
      (isZero32_admit32 (mul32_zero_left_isZero
        (mul32_zero_left_isZero hBase0 (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
        (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _)))
      (isZero32_admit32 (mul32_zero_left_isZero
        (mul32_zero_left_isZero hBase0 (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
        (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _)))
  · have hBaseF := AcornVerif.Intent.R2A2CapImplementation.admit32_finite (td.mul wOut)
    have hTp : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Portable.tanh pPre)) := by
      rcases isZero32_cases hP with rfl | rfl
      · rw [tanh_zero]; exact isZero32_zero
      · exact ⟨by decide, by decide⟩
    have hTq : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Portable.tanh qPre)) := by
      rcases isZero32_cases hQ with rfl | rfl
      · rw [tanh_zero]; exact isZero32_zero
      · exact ⟨by decide, by decide⟩
    exact hGpGq _ _
      (isZero32_admit32 (mul32_zero_left_isZero (mul32_zero_right_isZero hBaseF hTq)
        (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _)))
      (isZero32_admit32 (mul32_zero_left_isZero (mul32_zero_right_isZero hBaseF hTp)
        (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _)))

theorem computeJPrev_odd_zero {w : WireInterface} (cfg : Acorn.Cslu.Config)
    (hCfg : cfg = Acorn.Cslu.Config.forWire w)
    (wMem oldWNl gateWMem prevP prevQ : Array Binary32) (pa : Nat)
    (hWNlF : ∀ i, (getB32 oldWNl i).Finite)
    (hWMemOdd : ∀ a i, i < 16 → i % 2 = 1 → IsZero32 (getB32 wMem (a * 16 + i)))
    (hGateF : ∀ i, (getB32 gateWMem i).Finite)
    (hPrevP : ∀ u, IsZero32 (getB32 prevP u)) :
    let jp := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps cfg
      wMem oldWNl gateWMem prevP prevQ pa).val
    ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jp i) := by
  subst hCfg
  unfold Acorn.Cslu.computeJPrevCosted foldNatCosted
  simp only [costedBind_val]
  have hCfgB : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  generalize (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = bankSz at hCfgB ⊢
  generalize (Acorn.Cslu.Config.forWire w).memUnits = memU at hCfgM ⊢
  subst hCfgB; subst hCfgM
  have hInit : ∀ rem start (acc : Array Binary64), start + rem = 16 → acc.size = start →
      (∀ i, i < start → i % 2 = 1 → ∃ h : i < acc.size, IsZero64 (acc[i]'h)) →
      let out := (foldNatRecCosted rem start acc fun acc i =>
        CostedWith.op .read (acc.push (Conversion.widen (getB32 wMem (pa * 16 + i))))).val
      out.size = 16 ∧
      ∀ i, i < 16 → i % 2 = 1 → ∃ h : i < out.size, IsZero64 (out[i]'h) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum hSz hO
      have hEq : start = 16 := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hO⟩
    | succ rem ih =>
      intro start acc hSum hSz hO
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      set v := Conversion.widen (getB32 wMem (pa * 16 + start))
      refine ih (start + 1) (acc.push v) (by omega) (by rw [Array.size_push, hSz])
        fun i hi hOdd => ?_
      have hP : i < (acc.push v).size := by rw [Array.size_push, hSz]; omega
      refine ⟨hP, ?_⟩
      by_cases hLt : i < start
      · rw [Array.getElem_push_lt (by omega)]; obtain ⟨_, hZ⟩ := hO i hLt hOdd; exact hZ
      · have hEq : i = start := by omega
        subst hEq
        have hEqP := Array.getElem_push_eq (xs := acc) (x := v)
        rw [show (acc.push v)[i]'hP = v by simpa only [hSz] using hEqP]
        exact widen_of_isZero32 (hWMemOdd pa i (by omega) hOdd)
  obtain ⟨hJInitSz, hJInitOdd⟩ := hInit 16 0 (Array.mkEmpty 16) rfl rfl
    (fun _ h => absurd h (Nat.not_lt_zero _))
  set jInit := (foldNatRecCosted 16 0 (Array.mkEmpty 16) fun acc i =>
    CostedWith.op .read (acc.push (Conversion.widen (getB32 wMem (pa * 16 + i))))).val
  have hPool1 : ∀ rem start (jArr : Array Binary64), jArr.size = 16 →
      (∀ i, i < 16 → i % 2 = 1 → ∃ h : i < jArr.size, IsZero64 (jArr[i]'h)) →
      let out := (foldNatRecCosted rem start jArr fun jArr pu =>
        let u := 32 + pu
        let wOut := getB32 oldWNl (pa * 64 + u)
        CostedWith.ite (wOut == .zero)
          (fun _ => CostedWith.op .scalarOp jArr)
          (fun _ =>
            let tp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Portable.tanh (getB32 prevP u))
            let tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Portable.tanh (getB32 prevQ u))
            let dtq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Binary32.one.sub (tq.mul tq))
            let dQdq := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              ((wOut.mul tp).mul dtq))
            foldNatRecCosted 16 0 jArr fun arr i =>
              let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
              let gw := Conversion.widen (getB32 gateWMem (pu * 16 + i))
              let nxt := cur.add (dQdq.mul gw)
              let arr' := if hI : i < arr.size then arr.set i nxt hI else arr
              CostedWith.op .sparseBackprop arr')).val
      out.size = 16 ∧
      ∀ i, i < 16 → i % 2 = 1 → ∃ h : i < out.size, IsZero64 (out[i]'h) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ hSz hO; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hO⟩
    | succ rem ih =>
      intro start jArr hSz hO
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ih (start + 1) jArr hSz hO
      · have hTp : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (Portable.tanh (getB32 prevP (32 + start)))) := by
          rcases isZero32_cases (hPrevP (32 + start)) with h | h <;> rw [h]
          · rw [tanh_zero]; exact isZero32_zero
          · exact ⟨by decide, by decide⟩
        set tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevQ (32 + start)))
        have hDtqF := AcornVerif.Intent.R2A2CapImplementation.admit32_finite
          (Binary32.one.sub (tq.mul tq))
        let dQdqVal : Binary64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (((getB32 oldWNl (pa * 64 + (32 + start))).mul
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Portable.tanh (getB32 prevP (32 + start))))).mul
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Binary32.one.sub (tq.mul tq)))))
        have hDQ0 : IsZero64 dQdqVal :=
          widen_of_isZero32 (isZero32_admit32
            (mul32_zero_left_isZero (mul32_zero_right_isZero (hWNlF _) hTp) hDtqF))
        have hInner : ∀ (dQdq : Binary64), IsZero64 dQdq →
            ∀ r1 s1 (arr : Array Binary64), arr.size = 16 →
            (∀ i, i < 16 → i % 2 = 1 → ∃ h : i < arr.size, IsZero64 (arr[i]'h)) →
            let out := (foldNatRecCosted r1 s1 arr fun arr i =>
              let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
              let gw := Conversion.widen (getB32 gateWMem (start * 16 + i))
              let nxt := cur.add (dQdq.mul gw)
              let arr' := if hI : i < arr.size then arr.set i nxt hI else arr
              CostedWith.op .sparseBackprop arr').val
            out.size = 16 ∧
            ∀ i, i < 16 → i % 2 = 1 → ∃ h : i < out.size, IsZero64 (out[i]'h) := by
          intro dQdq hDQ r1; induction r1 with
          | zero =>
            intro _ _ hS hIO; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hS, hIO⟩
          | succ r1 ih1 =>
            intro s1 arr hS hIO
            unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
            by_cases hLt : s1 < arr.size
            · simp only [hLt, ↓reduceDIte]
              let nxt := (arr[s1]'hLt).add
                (dQdq.mul (Conversion.widen (getB32 gateWMem (start * 16 + s1))))
              refine ih1 (s1 + 1) (arr.set s1 nxt hLt) (by rw [Array.size_set, hS])
                fun i hi hOdd => ?_
              have hiS : i < (arr.set s1 nxt hLt).size := by rw [Array.size_set, hS]; exact hi
              refine ⟨hiS, ?_⟩
              by_cases hIE : i = s1
              · subst hIE; rw [Array.getElem_set_self]
                obtain ⟨_, hZ⟩ := hIO i hi hOdd
                have hM := mul64_zero_left hDQ (Conversion.widen_finite _ (hGateF (start * 16 + i)))
                have hA := add64_zero_right hZ.1 hM (by rw [hZ.2, abs_zero]; norm_num)
                exact ⟨hA.1, hA.2.trans hZ.2⟩
              · rw [Array.getElem_set_ne hLt (by omega) (Ne.symm hIE)]
                obtain ⟨_, hZ⟩ := hIO i hi hOdd; exact hZ
            · rw [dite_eq_right hLt]; exact ih1 (s1 + 1) arr hS hIO
        obtain ⟨hSz', hO'⟩ := hInner dQdqVal hDQ0 16 0 jArr hSz hO
        exact ih (start + 1) _ hSz' hO'
  obtain ⟨_, hJ64Odd⟩ := hPool1 32 0 jInit hJInitSz hJInitOdd
  set j64 := (foldNatRecCosted 32 0 jInit fun jArr pu =>
    let u := 32 + pu
    let wOut := getB32 oldWNl (pa * 64 + u)
    CostedWith.ite (wOut == .zero)
      (fun _ => CostedWith.op .scalarOp jArr)
      (fun _ =>
        let tp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevP u))
        let tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevQ u))
        let dtq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Binary32.one.sub (tq.mul tq))
        let dQdq := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((wOut.mul tp).mul dtq))
        foldNatRecCosted 16 0 jArr fun arr i =>
          let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
          let gw := Conversion.widen (getB32 gateWMem (pu * 16 + i))
          let nxt := cur.add (dQdq.mul gw)
          let arr' := if hI : i < arr.size then arr.set i nxt hI else arr
          CostedWith.op .sparseBackprop arr')).val
  have hOut : ∀ rem start (out : Array Binary32), start + rem = 16 → out.size = start →
      (∀ i, i < start → i % 2 = 1 → IsZero32 (getB32 out i)) →
      ∀ i, i < 16 → i % 2 = 1 →
        IsZero32 (getB32 (foldNatRecCosted rem start out fun out i =>
          let v := if hI : i < j64.size then j64[i]'hI else PortableTrig.zero64
          CostedWith.op .sparseBackprop
            (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Conversion.narrow v)))).val i) := by
    intro rem; induction rem with
    | zero =>
      intro start out hSum _ hO i hi hOdd
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hO i (by omega) hOdd
    | succ rem ih =>
      intro start out hSum hSz hO i hi hOdd
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      set vPush := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (if hI : start < j64.size then j64[start]'hI else PortableTrig.zero64))
      refine ih (start + 1) (out.push vPush) (by omega) (by rw [Array.size_push, hSz])
        (fun k hk hKOdd => ?_) i hi hOdd
      unfold getB32
      have hP : k < (out.push vPush).size := by rw [Array.size_push, hSz]; omega
      rw [dite_eq_left hP]
      by_cases hKLt : k < start
      · rw [Array.getElem_push_lt (by omega)]
        have hk' := hO k hKLt hKOdd; unfold getB32 at hk'; rwa [dite_eq_left (by omega)] at hk'
      · have hEq : k = start := by omega
        subst hEq
        have hEqP := Array.getElem_push_eq (xs := out) (x := vPush)
        rw [show (out.push vPush)[k]'hP = vPush by simpa only [hSz] using hEqP]
        obtain ⟨hK, hKZ⟩ := hJ64Odd k (by omega) hKOdd
        dsimp only [vPush]; rw [dite_eq_left hK]; exact narrow_of_isZero64 hKZ
  exact hOut 16 0 (Array.mkEmpty 16) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))

end AcornVerif.V2.CsluBridge
