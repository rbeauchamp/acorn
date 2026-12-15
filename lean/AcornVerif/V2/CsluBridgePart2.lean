module

public import AcornVerif.V2.CsluBridgePart1b
public import AcornVerif.Intent.CsluImplScale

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

private theorem getB32_push_pred_gen {P : Binary32 → Prop} (arr : Array Binary32) (v : Binary32)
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

private theorem foldNatRec_const_cslu {α : Type} (rem start : Nat) (init : α)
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

theorem recLearnBiasVec_props (w : WireInterface) (td : Binary32)
    (jPrev es vs : Array Binary32)
    (hJPrevOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    (hVsOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 vs i))
    (hVsSz : vs.size = 16) (dq0 : Binary64) :
    let out := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) td jPrev es vs dq0).val
    out.1.size = 16 ∧
    (∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
    (∀ i, i < 16 → IsZero32 (getB32 es i) → IsZero32 (getB32 vs i) →
      IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
    (∀ i, i < 16 → (getB32 out.2.1 i).Finite ∧
      |numerical32 (getB32 out.2.1 i)| ≤ 501 / 10000) := by
  have hArB : numerical32 Acorn.Cslu.defaultAlphaRec ≤ 501 / 10000 := by
    rw [AcornVerif.Intent.CsluImplementation.Internal.defaultAlphaRec_val]; norm_num
  have hStepB : ∀ (ji eVal vOld : Binary32),
      let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td ji eVal vOld
      r.2.1.Finite ∧ |numerical32 r.2.1| ≤ 501 / 10000 := by
    intro ji eVal vOld; unfold Acorn.Cslu.slotStepUpdate; dsimp only
    split
    · exact ⟨AcornVerif.Intent.CsluImplementation.Internal.zero32_finite,
        by rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩
    · set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ji)).mul
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps eVal))))
      set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
          (Conversion.widen ph)))
      set vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
        (Acorn.Cslu.Config.forWire w) vOld (abs32 gp))
      have hS := AcornVerif.Intent.CsluImplementation.slotNormStep32_props w gp vNew
      change (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew).Finite ∧
        |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew)| ≤
          501 / 10000
      exact ⟨hS.1, abs_le.mpr ⟨by linarith [hS.2.1, hArB], by linarith [hS.2.2.1, hArB]⟩⟩
  unfold Acorn.Cslu.recLearnBiasVecCosted foldNatCosted
  dsimp only [Acorn.Cslu.Config.forWire, Acorn.Cslu.csluMemUnits]
  have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
      start + rem = 16 → vArr.size = 16 → rsArr.size = start →
      (∀ i, start ≤ i → getB32 vArr i = getB32 vs i) →
      (∀ i, i < start → i % 2 = 1 → IsZero32 (getB32 vArr i) ∧ IsZero32 (getB32 rsArr i)) →
      (∀ i, i < start → IsZero32 (getB32 es i) → IsZero32 (getB32 vs i) →
        IsZero32 (getB32 vArr i) ∧ IsZero32 (getB32 rsArr i)) →
      (∀ i, i < start → (getB32 rsArr i).Finite ∧ |numerical32 (getB32 rsArr i)| ≤ 501 / 10000) →
      let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) i =>
        let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td (getB32 jPrev i) (getB32 es i) (getB32 vArr i)
        CostedWith.op .sparseBackprop (setB32 vArr i vNew, rsArr.push stp, dq.add dqi)).val
      out.1.size = 16 ∧
      (∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
      (∀ i, i < 16 → IsZero32 (getB32 es i) → IsZero32 (getB32 vs i) →
        IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
      (∀ i, i < 16 → (getB32 out.2.1 i).Finite ∧
        |numerical32 (getB32 out.2.1 i)| ≤ 501 / 10000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hVSz _ _ hOdd hEz hB
      have hEq : start = 16 := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hVSz, hOdd, hEz, hB⟩
    | succ rem ih =>
      intro start vArr rsArr dq hSum hVSz hRSz hTail hOdd hEz hB
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hCurV : getB32 vArr start = getB32 vs start := hTail start le_rfl
      set stpCur := (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td (getB32 jPrev start) (getB32 es start)
        (getB32 vArr start)).2.1
      refine ih (start + 1) _ (rsArr.push stpCur) _ (by omega) (setB32_size_eq vArr _ _ ▸ hVSz)
        (by rw [Array.size_push, hRSz])
        (fun i hi => by rw [getB32_setB32_ne vArr start i _ (by omega)]; exact hTail i (by omega))
        (fun i hi hIOdd => ?_) (fun i hi hEs0 hVs0 => ?_) (fun i hi => ?_)
      · by_cases hE : i = start
        · subst hE; rw [getB32_setB32_eq vArr i _ (by omega)]
          have hP : getB32 (rsArr.push stpCur) i = stpCur := by
            unfold getB32; rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega)]
            have hEqP := Array.getElem_push_eq (xs := rsArr) (x := stpCur)
            simpa only [hRSz] using hEqP
          rw [hP]; dsimp only [stpCur]; rw [hCurV]
          exact slotStepUpdate_zero_of_isZero w td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
            (Or.inl (hJPrevOdd i hStLt hIOdd)) (hVsOdd i hStLt hIOdd)
        · rw [getB32_setB32_ne vArr start i _ hE]
          have hP : getB32 (rsArr.push stpCur) i = getB32 rsArr i := by
            unfold getB32
            rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega),
              dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
          rw [hP]; exact hOdd i (by omega) hIOdd
      · by_cases hE : i = start
        · subst hE; rw [getB32_setB32_eq vArr i _ (by omega)]
          have hP : getB32 (rsArr.push stpCur) i = stpCur := by
            unfold getB32; rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega)]
            have hEqP := Array.getElem_push_eq (xs := rsArr) (x := stpCur)
            simpa only [hRSz] using hEqP
          rw [hP]; dsimp only [stpCur]; rw [hCurV]
          exact slotStepUpdate_zero_of_isZero w td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
            (Or.inr hEs0) hVs0
        · rw [getB32_setB32_ne vArr start i _ hE]
          have hP : getB32 (rsArr.push stpCur) i = getB32 rsArr i := by
            unfold getB32
            rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega),
              dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
          rw [hP]; exact hEz i (by omega) hEs0 hVs0
      · by_cases hE : i = start
        · subst hE
          have hP : getB32 (rsArr.push stpCur) i = stpCur := by
            unfold getB32; rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega)]
            have hEqP := Array.getElem_push_eq (xs := rsArr) (x := stpCur)
            simpa only [hRSz] using hEqP
          rw [hP]; exact hStepB _ _ _
        · have hP : getB32 (rsArr.push stpCur) i = getB32 rsArr i := by
            unfold getB32
            rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega),
              dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
          rw [hP]; exact hB i (by omega)
  exact hRec 16 0 vs (Array.mkEmpty 16) dq0 rfl hVsSz rfl (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))

theorem recLearnMat_zero (w : WireInterface) (td : Binary32)
    (jPrev es vs : Array Binary32)
    (hEs : ∀ idx, IsZero32 (getB32 es idx))
    (hVs : ∀ idx, IsZero32 (getB32 vs idx))
    (hVsSz : vs.size = 256) (dq0 : Binary64) :
    let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) td jPrev es vs dq0).val
    out.1.size = 256 ∧
    (∀ idx, IsZero32 (getB32 out.1 idx)) ∧
    (∀ idx, IsZero32 (getB32 out.2.1 idx)) := by
  have hGen : ∀ (cfg : Acorn.Cslu.Config), cfg = Acorn.Cslu.Config.forWire w →
      let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        cfg td jPrev es vs dq0).val
      out.1.size = 256 ∧
      (∀ idx, IsZero32 (getB32 out.1 idx)) ∧
      (∀ idx, IsZero32 (getB32 out.2.1 idx)) := by
    intro cfg hCfg
    have hNW : cfg.memUnits * cfg.sparseFanIn = 256 := by rw [hCfg]; rfl
    unfold Acorn.Cslu.recLearnMatCosted foldNatCosted
    have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
        start + rem = 256 → vArr.size = 256 → rsArr.size = start →
        (∀ idx, IsZero32 (getB32 vArr idx)) →
        (∀ idx, IsZero32 (getB32 rsArr idx)) →
        let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) idx =>
          let ji := getB32 jPrev (idx / cfg.sparseFanIn)
          let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
            cfg td ji (getB32 es idx) (getB32 vArr idx)
          CostedWith.op .sparseBackprop (setB32 vArr idx vNew, rsArr.push stp, dq.add dqi)).val
        out.1.size = 256 ∧ (∀ idx, IsZero32 (getB32 out.1 idx)) ∧
          (∀ idx, IsZero32 (getB32 out.2.1 idx)) := by
      intro rem; induction rem with
      | zero =>
        intro _ _ _ _ _ hVSz _ hV hR; unfold foldNatRecCosted; rw [CostedWith.op_val]
        exact ⟨hVSz, hV, hR⟩
      | succ rem ih =>
        intro start vArr rsArr dq hSum hVSz hRSz hV hR
        unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
        have hZ := slotStepUpdate_zero_of_isZero w td (getB32 jPrev (start / cfg.sparseFanIn))
          (getB32 es start) (getB32 vArr start) (Or.inr (hEs start)) (hV start)
        rw [← hCfg] at hZ
        refine ih (start + 1) _ _ _ (by omega) (setB32_size_eq vArr _ _ ▸ hVSz)
          (by rw [Array.size_push, hRSz]) (fun idx => ?_)
          (getB32_push_pred_gen rsArr _ hR hZ.2 isZero32_zero)
        by_cases hE : idx = start
        · subst hE; rw [getB32_setB32_eq vArr idx _ (by omega)]; exact hZ.1
        · rw [getB32_setB32_ne vArr start idx _ hE]; exact hV idx
    exact hRec (cfg.memUnits * cfg.sparseFanIn) 0 vs
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn)) dq0 (by omega) hVsSz rfl hVs
      (fun idx => by unfold getB32; simp [isZero32_zero])
  exact hGen (Acorn.Cslu.Config.forWire w) rfl

theorem l2ProjectMatrix_zero (maxNorm : Binary32)
    (hMaxPos : maxNorm = Acorn.Cslu.defaultGateL2Max ∨ maxNorm = Acorn.Cslu.defaultValL2Max)
    (ws : Array Binary32) (hWs : ∀ idx, IsZero32 (getB32 ws idx)) :
    (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16 maxNorm ws).val = ws := by
  have hRow : ∀ base,
      (Acorn.Cslu.l2ProjectRowCosted Acorn.Cslu.defaultCsluOps 16 base maxNorm ws).val = ws := by
    intro base
    unfold Acorn.Cslu.l2ProjectRowCosted foldNatCosted
    simp only [costedBind_val, CostedWith.ite_val]
    set sq64 := (foldNatRecCosted 16 0 PortableTrig.zero64 fun sq k =>
      let w64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 ws (base + k)))
      CostedWith.op .sparseBackprop (sq.add (w64.mul w64))).val
    have hSq : IsZero64 sq64 := by
      have hRec : ∀ rem start (s : Binary64), IsZero64 s →
          IsZero64 (foldNatRecCosted rem start s fun sq k =>
            let w64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 ws (base + k)))
            CostedWith.op .sparseBackprop (sq.add (w64.mul w64))).val := by
        intro rem; induction rem with
        | zero => intro _ _ h; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact h
        | succ rem ih =>
          intro start s h
          unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
          apply ih (start + 1)
          have hW0 := widen_of_isZero32 (isZero32_admit32 (hWs (base + start)))
          have hM := mul64_zero_left hW0 hW0.1
          have hA := add64_zero_right h.1 hM (by rw [h.2, abs_zero]; norm_num)
          exact ⟨hA.1, hA.2.trans h.2⟩
      exact hRec 16 0 PortableTrig.zero64 isZero64_zero
    have hNar0 : IsZero32 (Acorn.Cslu.admitNonneg32 (Conversion.narrow sq64)) := by
      have hN := narrow_of_isZero64 hSq
      have hF := (narrow_finite_err_of_le sq64 hSq.1 0 1 (by decide) (by decide) (by norm_num)
        (by rw [hSq.2, abs_zero]; norm_num)).1
      rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hF] at hN
      exact isZero32_admitNonneg32 hN
    have hNrm : Acorn.Cslu.admitNonneg32 (Portable.sqrt (Acorn.Cslu.admitNonneg32
        (Conversion.narrow sq64))) = .zero := by
      rcases isZero32_cases hNar0 with h | h <;> rw [h] <;> decide
    rw [hNrm]
    have hCond : (maxNorm.less .zero && defaultNormMin.less .zero) = false := by
      rcases hMaxPos with rfl | rfl <;> decide
    rw [ite_eq_right (by rw [hCond]; exact Bool.false_ne_true), CostedWith.op_val]
  unfold Acorn.Cslu.l2ProjectMatrixCosted foldNatCosted
  exact foldNatRec_const_cslu 16 0 ws _ fun k _ _ => hRow (k * 16)

theorem recAdvanceTraces_zeroObs (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hCfgM : cfg.memUnits = 16) (hCfgF : cfg.sparseFanIn = 16)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hGUnit : ∀ i, i < 16 → (getB32 fwdG i).Finite ∧
      0 ≤ numerical32 (getB32 fwdG i) ∧ numerical32 (getB32 fwdG i) ≤ 1)
    (hEWg : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hEWv : ∀ idx, IsZero32 (getB32 rec.traces.eWv idx)) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps cfg rec
      obs fwdG fwdV fwdHNext).val
    out.params = rec.params ∧
    out.traces.vBg = rec.traces.vBg ∧
    out.traces.vBv = rec.traces.vBv ∧
    out.traces.vWg = rec.traces.vWg ∧
    out.traces.vWv = rec.traces.vWv ∧
    out.dyn.hCur = fwdHNext ∧
    (∀ idx, IsZero32 (getB32 out.traces.eWg idx)) ∧
    (∀ idx, IsZero32 (getB32 out.traces.eWv idx)) ∧
    ((∀ i, i < 16 → IsZero32 (getB32 fwdV i) ∧ IsZero32 (getB32 rec.dyn.hCur i) ∧
        IsZero32 (getB32 rec.traces.eBg i)) →
      ∀ i, i < 16 → IsZero32 (getB32 out.traces.eBg i)) := by
  have hRtrl0 : ∀ (ePrev g dLoc : Binary32), IsZero32 ePrev → IsZero32 dLoc →
      g.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
      IsZero32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc) := by
    intro ePrev g dLoc he hd hgF hg0 hg1
    unfold Acorn.Cslu.rtrlTrace32; dsimp only
    rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite g hgF]
    have hOmF := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g)
      AcornVerif.Intent.CsluImplementation.Internal.one64_finite (Conversion.widen_finite g hgF) (by
        rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
          numerical_widen_exact g hgF, abs_le]
        constructor <;> linarith)).1
    have hM := mul64_zero_right hOmF (widen_of_isZero32 (isZero32_admit32 he))
    have hA := add64_zero_right hM.1 (widen_of_isZero32 (isZero32_admit32 hd))
      (by rw [hM.2, abs_zero]; norm_num)
    exact narrow_of_isZero64 ⟨hA.1, hA.2.trans hM.2⟩
  have hUnitTr : ∀ (i : Nat) (g dg dv : Binary32) (eWg eWv : Array Binary32),
      g.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
      (∀ idx, IsZero32 (getB32 eWg idx)) → (∀ idx, IsZero32 (getB32 eWv idx)) →
      let out := (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps 16 i g dg dv
        rec.wiring.inIdx obs eWg eWv).val
      (∀ idx, IsZero32 (getB32 out.1 idx)) ∧ (∀ idx, IsZero32 (getB32 out.2 idx)) := by
    intro i g dg dv eWg eWv hgF hg0 hg1 hEg hEv
    unfold Acorn.Cslu.recAdvanceUnitTracesCosted foldNatCosted
    have hRec : ∀ rem start (eg ev : Array Binary32),
        (∀ idx, IsZero32 (getB32 eg idx)) → (∀ idx, IsZero32 (getB32 ev idx)) →
        let out := (foldNatRecCosted rem start (eg, ev) fun (eg, ev) k =>
          let idx := i * 16 + k
          let xk64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dg)).mul xk64))
          let locV := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dv)).mul xk64))
          CostedWith.op .sparseBackprop
            (setB32 eg idx (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eg idx) g locG),
             setB32 ev idx (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 ev idx) g locV))).val
        (∀ idx, IsZero32 (getB32 out.1 idx)) ∧ (∀ idx, IsZero32 (getB32 out.2 idx)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ h1 h2; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨h1, h2⟩
      | succ rem ih =>
        intro start eg ev h1 h2
        unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
        have hXk0 : IsZero64 (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 obs (getNat rec.wiring.inIdx (i * 16 + start))))) := by
          rw [hObs]; exact widen_of_isZero32 (isZero32_admit32 isZero32_zero)
        have hLocG : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dg)).mul _))) :=
          narrow_of_isZero64 (mul64_zero_right
            (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
            hXk0)
        have hLocV : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dv)).mul _))) :=
          narrow_of_isZero64 (mul64_zero_right
            (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
            hXk0)
        have hSet0 : ∀ (arr : Array Binary32) (idx : Nat) (v : Binary32),
            (∀ k, IsZero32 (getB32 arr k)) → IsZero32 v →
            ∀ k, IsZero32 (getB32 (setB32 arr idx v) k) := fun arr idx v hA hv k => by
          by_cases hE : k = idx
          · subst hE
            by_cases hLt : k < arr.size
            · rw [getB32_setB32_eq arr k v hLt]; exact hv
            · unfold setB32; rw [dite_eq_right hLt]; exact hA k
          · rw [getB32_setB32_ne arr idx k v hE]; exact hA k
        exact ih (start + 1) _ _
          (hSet0 eg _ _ h1 (hRtrl0 _ _ _ (h1 _) hLocG hgF hg0 hg1))
          (hSet0 ev _ _ h2 (hRtrl0 _ _ _ (h2 _) hLocV hgF hg0 hg1))
    exact hRec 16 0 eWg eWv hEg hEv
  unfold Acorn.Cslu.recAdvanceTracesCosted foldNatCosted
  simp only [costedBind_val, CostedWith.op_val, hCfgM, hCfgF]
  have hMain : ∀ rem start (eBg eBv eWg eWv : Array Binary32), start + rem = 16 →
      (∀ idx, IsZero32 (getB32 eWg idx)) → (∀ idx, IsZero32 (getB32 eWv idx)) →
      ((∀ i, i < 16 → IsZero32 (getB32 fwdV i) ∧ IsZero32 (getB32 rec.dyn.hCur i) ∧
          IsZero32 (getB32 rec.traces.eBg i)) → ∀ i, i < 16 → IsZero32 (getB32 eBg i)) →
      let out := (foldNatRecCosted rem start (eBg, eBv, eWg, eWv) fun (eBg, eBv, eWg, eWv) i =>
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps g)
        let v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
        let h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        let eBg' := setB32 eBg i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBg i) g dg)
        let eBv' := setB32 eBv i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBv i) g dv)
        CostedWith.bind (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps
            16 i g dg dv rec.wiring.inIdx obs eWg eWv)
          fun (eWg', eWv') => CostedWith.op .sparseBackprop (eBg', eBv', eWg', eWv')).val
      (∀ idx, IsZero32 (getB32 out.2.2.1 idx)) ∧
      (∀ idx, IsZero32 (getB32 out.2.2.2 idx)) ∧
      ((∀ i, i < 16 → IsZero32 (getB32 fwdV i) ∧ IsZero32 (getB32 rec.dyn.hCur i) ∧
          IsZero32 (getB32 rec.traces.eBg i)) → ∀ i, i < 16 → IsZero32 (getB32 out.1 i)) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ _ _ _ h1 h2 hB; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨h1, h2, hB⟩
    | succ rem ih =>
      intro start eBg eBv eWg eWv hSum h1 h2 hB
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      have hG := hGUnit start (by omega)
      set g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 fwdG start))
      set v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 fwdV start))
      set h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 rec.dyn.hCur start))
      set a64 := PortableTrig.one64.sub g64
      set dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      set dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      have hU := hUnitTr start (getB32 fwdG start) dg dv eWg eWv hG.1 hG.2.1 hG.2.2 h1 h2
      refine ih (start + 1) _ _ _ _ (by omega) hU.1 hU.2 fun hAll i hi => ?_
      have hV0 := (hAll start (by omega)).1
      have hH0 := (hAll start (by omega)).2.1
      have hV64 : IsZero64 v64 := widen_of_isZero32 (isZero32_admit32 hV0)
      have hH64 : IsZero64 h64 := widen_of_isZero32 (isZero32_admit32 hH0)
      have hSubF := (binary64_sub_finite_error v64 h64 hV64.1 hH64.1
        (by rw [hV64.2, hH64.2, sub_self, abs_zero]; norm_num)).1
      have hSubR := binary64_sub_roundNearestEven v64 h64 hV64.1 hH64.1 hSubF
      rw [hV64.2, hH64.2, Rat.cast_zero, sub_self, roundNearestEven_zero] at hSubR
      have hSub0 : IsZero64 (v64.sub h64) := ⟨hSubF, Rat.cast_eq_zero.mp hSubR⟩
      have hAdG : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 fwdG start) =
          getB32 fwdG start := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hG.1
      have hG64F : g64.Finite := by
        dsimp only [g64]; rw [hAdG]; exact Conversion.widen_finite _ hG.1
      have hOmF : a64.Finite := by
        dsimp only [a64, g64]; rw [hAdG]
        exact (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
          AcornVerif.Intent.CsluImplementation.Internal.one64_finite
          (Conversion.widen_finite _ hG.1) (by
            rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
              numerical_widen_exact _ hG.1, abs_le]
            constructor <;> linarith [hG.2.1, hG.2.2])).1
      have hDg0 : IsZero32 dg :=
        narrow_of_isZero64 (mul64_zero_left (mul64_zero_left hSub0 hG64F) hOmF)
      have hTr0 := hRtrl0 _ _ _ (hB hAll start (by omega)) hDg0 hG.1 hG.2.1 hG.2.2
      by_cases hE : i = start
      · subst hE
        by_cases hLt : i < eBg.size
        · rw [getB32_setB32_eq eBg i _ hLt]; exact hTr0
        · unfold setB32; rw [dite_eq_right hLt]; exact hB hAll i hi
      · rw [getB32_setB32_ne eBg start i _ hE]; exact hB hAll i hi
  have hM := hMain 16 0 rec.traces.eBg rec.traces.eBv rec.traces.eWg rec.traces.eWv rfl hEWg hEWv
    (fun hAll i hi => (hAll i hi).2.2)
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hM.1, hM.2.1, hM.2.2⟩

theorem updatePool1Backprop_zeroObs (w : WireInterface)
    (curSp : SparseParams) (curCr : Acorn.Cslu.CrossExtra) (prevObs prevH : Array Binary32)
    (u : Nat) (stepP stepQ vSp' : Binary32)
    (h1 : ∀ k, IsZero32 (getB32 curSp.valB k))
    (h2 : ∀ k, IsZero32 (getB32 curSp.gateB k))
    (h3 : ∀ k, IsZero32 (getB32 curSp.vSp k))
    (h4 : ∀ i, (getB32 curCr.gateWMem i).Finite)
    (h5 : ∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 curCr.gateWMem (pu * 16 + i)))
    (hPrHF : ∀ i, (getB32 prevH i).Finite)
    (hStepQ : IsZero32 stepQ) (hVSp : IsZero32 vSp') :
    let out := (Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) curSp curCr prevObs prevH u stepP stepQ vSp').val
    (∀ k, IsZero32 (getB32 out.1.valB k)) ∧
    (∀ k, IsZero32 (getB32 out.1.gateB k)) ∧
    (∀ k, IsZero32 (getB32 out.1.vSp k)) ∧
    (∀ i, (getB32 out.2.gateWMem i).Finite) ∧
    (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 out.2.gateWMem (pu * 16 + i))) := by
  have hSet0 : ∀ (arr : Array Binary32) (idx : Nat) (v : Binary32),
      (∀ k, IsZero32 (getB32 arr k)) → IsZero32 v →
      ∀ k, IsZero32 (getB32 (setB32 arr idx v) k) := fun arr idx v hA hv k => by
    by_cases hE : k = idx
    · subst hE; by_cases hLt : k < arr.size
      · rw [getB32_setB32_eq arr k v hLt]; exact hv
      · unfold setB32; rw [dite_eq_right hLt]; exact hA k
    · rw [getB32_setB32_ne arr idx k v hE]; exact hA k
  unfold Acorn.Cslu.updatePool1BackpropCosted foldNatCosted
  dsimp only
  have hBank64 : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  have hMem16 : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  rw [hBank64, hMem16, show (64 / 2 : Nat) = 32 from rfl]
  simp only [costedBind_val, CostedWith.op_val]
  have hGwLoop : ∀ r1 s1 (gwArr : Array Binary32), s1 + r1 = 16 →
      (∀ i, (getB32 gwArr i).Finite) →
      (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 gwArr (pu * 16 + i))) →
      let out := (foldNatRecCosted r1 s1 gwArr fun gwArr i =>
        let idx := (u - 32) * 16 + i
        let wNew := Acorn.Cslu.defaultCsluOps.clampParam (Acorn.Cslu.Config.forWire w)
          .weight ((getB32 gwArr idx).add (stepQ.mul (getB32 prevH i)))
        CostedWith.op .sparseBackprop (setB32 gwArr idx wNew)).val
      (∀ i, (getB32 out i).Finite) ∧
      (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 out (pu * 16 + i))) := by
    intro r1; induction r1 with
    | zero =>
      intro _ _ _ hF hE; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hF, hE⟩
    | succ r1 ih1 =>
      intro s1 gwArr hS1 hF hE
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      refine ih1 (s1 + 1) _ (by omega)
        (fun i => by
          by_cases hEq : i = (u - 32) * 16 + s1
          · subst hEq; by_cases hLt : (u - 32) * 16 + s1 < gwArr.size
            · rw [getB32_setB32_eq gwArr _ _ hLt]
              exact (AcornVerif.Intent.CsluImplementation.clampParam32_exact w .weight _).1
            · unfold setB32; rw [dite_eq_right hLt]; exact hF _
          · rw [getB32_setB32_ne gwArr _ i _ hEq]; exact hF i)
        fun pu i hi hEv => by
          by_cases hEq : pu * 16 + i = (u - 32) * 16 + s1
          · have hZ := hE pu i hi hEv; rw [hEq] at hZ; rw [hEq]
            by_cases hLt : (u - 32) * 16 + s1 < gwArr.size
            · rw [getB32_setB32_eq gwArr _ _ hLt]
              exact clampParam32_isZero w .weight
                (add32_zero_isZero hZ (mul32_zero_left_isZero hStepQ (hPrHF s1)))
            · unfold setB32; rw [dite_eq_right hLt]; exact hZ
          · rw [getB32_setB32_ne gwArr _ _ _ hEq]; exact hE pu i hi hEv
  have hGw := hGwLoop 16 0 curCr.gateWMem rfl h4 h5
  exact ⟨h1,
    hSet0 _ _ _ h2 (clampParam32_isZero w .weight (add32_zero_isZero (h2 u) hStepQ)),
    hSet0 _ _ _ h3 hVSp, hGw.1, hGw.2⟩


private theorem initBalancedCol_bound_gen (mat : Array Binary32)
    (stride col actCount : Nat) (scale : Binary32)
    (hActPos : 1 ≤ actCount) (hActLe : actCount ≤ 4096)
    (hColLt : col < stride) (hMatSz : mat.size = actCount * stride)
    (hScF : scale.Finite) (hSc0 : 0 ≤ numerical32 scale) (hSc1 : numerical32 scale ≤ 1)
    (hMat : ∀ idx, (getB32 mat idx).Finite ∧ |numerical32 (getB32 mat idx)| ≤ 512)
    (rng : Rng.Xoshiro256) :
    let res := (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps mat stride col actCount
      scale rng).1
    res.size = actCount * stride ∧
    (∀ idx, (getB32 res idx).Finite ∧ |numerical32 (getB32 res idx)| ≤ 512) := by
  have hLoop1 : ∀ rem start (arr : Array Binary32) (s : Binary64) (r : Rng.Xoshiro256),
      start + rem = actCount → arr.size = actCount * stride → s.Finite →
      |numerical64 s| ≤ (start : ℚ) * (101 / 100) →
      (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 512) →
      (∀ a, a < start → (getB32 arr (a * stride + col)).Finite ∧
        |numerical32 (getB32 arr (a * stride + col))| ≤ 1001 / 1000) →
      let out := foldNatRec rem start (arr, s, r) fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r
        (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)
      out.1.size = actCount * stride ∧ out.2.1.Finite ∧
      |numerical64 out.2.1| ≤ (actCount : ℚ) * (101 / 100) ∧
      (∀ idx, (getB32 out.1 idx).Finite ∧ |numerical32 (getB32 out.1 idx)| ≤ 512) ∧
      (∀ a, a < actCount → (getB32 out.1 (a * stride + col)).Finite ∧
        |numerical32 (getB32 out.1 (a * stride + col))| ≤ 1001 / 1000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hSz hSF hSB hAll hCol
      have hEq : start = actCount := by omega
      subst hEq
      exact ⟨hSz, hSF, hSB, hAll, hCol⟩
    | succ rem ih =>
      intro start arr s r hSum hSz hSF hSB hAll hCol
      unfold foldNatRec; dsimp only
      have hv := unifWeight_default_bound scale hScF hSc0 hSc1 r
      set v := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r).1
      set r1 := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r).2
      have hvB : |numerical32 v| ≤ 1001 / 1000 := hv.2.trans (by linarith)
      have hWVF := Conversion.widen_finite v hv.1
      have hWVV := numerical_widen_exact v hv.1
      have hStLe : (start : ℚ) ≤ 4096 := by exact_mod_cast (by omega : start ≤ 4096)
      have hAddAbs : |numerical64 s + numerical64 (Conversion.widen v)| ≤ 65536 := by
        rw [hWVV]
        have hT := abs_add_le (numerical64 s) (numerical32 v)
        linarith
      have hAdd := binary64_add_finite_error s (Conversion.widen v) hSF hWVF hAddAbs
      have hAddB : |numerical64 (s.add (Conversion.widen v))| ≤
          ((start + 1 : Nat) : ℚ) * (101 / 100) := by
        have hE := abs_le.mp hAdd.2; have hS := abs_le.mp hSB; have hV := abs_le.mp hvB
        rw [hWVV] at hE; push_cast; rw [abs_le]; constructor <;> linarith
      have hIdxLt : start * stride + col < arr.size := by
        rw [hSz]
        have h1 : (start + 1) * stride ≤ actCount * stride :=
          Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      refine ih (start + 1) _ _ r1 (by omega) (setB32_size_eq arr _ v ▸ hSz) hAdd.1 hAddB
        (fun idx => by
          by_cases hE : idx = start * stride + col
          · subst hE; rw [getB32_setB32_eq arr _ v hIdxLt]; exact ⟨hv.1, hvB.trans (by norm_num)⟩
          · rw [getB32_setB32_ne arr _ idx v hE]; exact hAll idx)
        fun a ha => by
          by_cases hE : a = start
          · subst hE; rw [getB32_setB32_eq arr _ v hIdxLt]; exact ⟨hv.1, hvB⟩
          · have hNe : a * stride + col ≠ start * stride + col := fun h => by
              have hM : a * stride = start * stride := by omega
              exact hE (Nat.eq_of_mul_eq_mul_right (by omega : 0 < stride) hM)
            rw [getB32_setB32_ne arr _ _ v hNe]; exact hCol a (by omega)
  unfold Acorn.Cslu.initBalancedCol foldNat; dsimp only
  obtain ⟨hSz1, hSumF, hSumB, hAll1, hCol1⟩ := hLoop1 actCount 0 mat PortableTrig.zero64 rng
    (Nat.zero_add actCount) hMatSz AcornVerif.Intent.CsluImplementation.Internal.zero64_finite
    (by rw [AcornVerif.Intent.CsluImplementation.Internal.zero64_val, abs_zero]; norm_num)
    hMat (fun _ h => absurd h (Nat.not_lt_zero _))
  set p1 := foldNatRec actCount 0 (mat, PortableTrig.zero64, rng) fun (arr, s, r) a =>
    let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r
    (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)
  have hMax1 : max 1 actCount = actCount := Nat.max_eq_right hActPos
  have hDenLt : (max 1 actCount).toUInt64.toNat < 2 ^ 53 := by
    rw [hMax1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hDenNat : (max 1 actCount).toUInt64.toNat = actCount := by
    rw [hMax1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDenF : (Binary64.ofUInt64 (max 1 actCount).toUInt64).Finite := by
    have hW := ofUInt64_word_bound (max 1 actCount).toUInt64 hDenLt
    unfold Binary64.Finite Binary64.magnitude
    have hAnd : ((Binary64.ofUInt64 (max 1 actCount).toUInt64).bits &&&
        0x7fffffffffffffff).toNat ≤
        (Binary64.ofUInt64 (max 1 actCount).toUInt64).bits.toNat := by
      rw [UInt64.toNat_and]; exact Nat.and_le_left
    omega
  have hDenV : numerical64 (Binary64.ofUInt64 (max 1 actCount).toUInt64) = (actCount : ℚ) := by
    rw [numerical64_ofUInt64 _ hDenLt, hDenNat]
  have hActPosQ : (0 : ℚ) < (actCount : ℚ) := by exact_mod_cast (by omega : 0 < actCount)
  have hDivAbs : |numerical64 p1.2.1 /
      numerical64 (Binary64.ofUInt64 (max 1 actCount).toUInt64)| ≤ 101 / 100 := by
    rw [hDenV, abs_div, abs_of_pos hActPosQ, div_le_iff₀ hActPosQ]; linarith [hSumB]
  have hMean := binary64_div_finite_error p1.2.1 (Binary64.ofUInt64 (max 1 actCount).toUInt64)
    hSumF hDenF (by rw [hDenV]; exact ne_of_gt hActPosQ) (hDivAbs.trans (by norm_num))
  set mean64 := p1.2.1.div (Binary64.ofUInt64 (max 1 actCount).toUInt64)
  have hMeanB : |numerical64 mean64| ≤ 2 := by
    have hE := abs_le.mp hMean.2; have hD := abs_le.mp hDivAbs
    rw [abs_le]; constructor <;> linarith
  have hLoop2 : ∀ rem start (arr : Array Binary32), start + rem = actCount →
      arr.size = actCount * stride →
      (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 512) →
      (∀ a, start ≤ a → a < actCount → (getB32 arr (a * stride + col)).Finite ∧
        |numerical32 (getB32 arr (a * stride + col))| ≤ 1001 / 1000) →
      let out := foldNatRec rem start arr fun arr a =>
        let idx := a * stride + col
        let v := Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub mean64)
        setB32 arr idx (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
      out.size = actCount * stride ∧
      (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) := by
    intro rem; induction rem with
    | zero => intro _ _ _ hSz hAll _; exact ⟨hSz, hAll⟩
    | succ rem ih =>
      intro start arr hSum hSz hAll hRem
      unfold foldNatRec; dsimp only
      have hCur := hRem start le_rfl (by omega)
      have hWF := Conversion.widen_finite _ hCur.1
      have hWV := numerical_widen_exact _ hCur.1
      have hSubAbs : |numerical64 (Conversion.widen (getB32 arr (start * stride + col))) -
          numerical64 mean64| ≤ 4 := by
        rw [hWV]
        have := abs_sub (numerical32 (getB32 arr (start * stride + col))) (numerical64 mean64)
        linarith [hCur.2, hMeanB]
      have hSub := binary64_sub_finite_error _ mean64 hWF hMean.1 (hSubAbs.trans (by norm_num))
      have hSubB : |numerical64 ((Conversion.widen (getB32 arr (start * stride + col))).sub
          mean64)| ≤ 5 := by
        have hE := abs_le.mp hSub.2; have hA := abs_le.mp hSubAbs
        rw [abs_le]; constructor <;> linarith
      have hNar := narrow_finite_err_of_le _ hSub.1 3 1 (by decide) (by decide) (by norm_num)
        (hSubB.trans (by norm_num))
      have hAdEq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64)) =
          Conversion.narrow ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64) :=
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1
      rw [hAdEq]
      set vNew := Conversion.narrow
        ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64)
      have hvNewB : |numerical32 vNew| ≤ 512 := by
        have hNE := abs_le.mp hNar.2
        have hSR := abs_le.mp hSubB
        rw [abs_le]; constructor <;> linarith [hNE.1, hNE.2, hSR.1, hSR.2]
      have hIdxLt : start * stride + col < arr.size := by
        rw [hSz]
        have h1 : (start + 1) * stride ≤ actCount * stride :=
          Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      refine ih (start + 1) _ (by omega) (setB32_size_eq arr _ vNew ▸ hSz)
        (fun idx => by
          by_cases hE : idx = start * stride + col
          · subst hE; rw [getB32_setB32_eq arr _ vNew hIdxLt]; exact ⟨hNar.1, hvNewB⟩
          · rw [getB32_setB32_ne arr _ idx vNew hE]; exact hAll idx)
        fun a ha1 ha2 => by
          have hNe : a * stride + col ≠ start * stride + col := fun h => by
            have hM : a * stride = start * stride := by omega
            have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < stride) hM; omega
          rw [getB32_setB32_ne arr _ _ vNew hNe]; exact hRem a (by omega) ha2
  exact hLoop2 actCount 0 p1.1 (Nat.zero_add actCount) hSz1 hAll1 (fun a _ ha => hCol1 a ha)

private theorem agentState_init_zero_fields (ops : R2A2CapOps) (w : WireInterface)
    (cfg : Config) (seed : UInt64) :
    let st := AgentState.initialWith ops w cfg seed
    st.sparse.valB = Array.replicate cfg.bankSize .zero ∧
    st.sparse.gateB = Array.replicate cfg.bankSize .zero ∧
    st.sparse.vSp = Array.replicate cfg.bankSize .zero ∧
    st.head.wLin = Array.replicate (w.iface.maxActions.word.toNat * cfg.obsDim) .zero ∧
    st.head.wNl = Array.replicate (w.iface.maxActions.word.toNat * cfg.bankSize) .zero ∧
    st.head.wBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    st.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
      (updateBetaOp ops cfg .bias (Portable.ln cfg.alphaInitBias) .zero) ∧
    st.head.hBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    st.head.vBias = Array.replicate w.iface.maxActions.word.toNat .zero := by
  unfold AgentState.initialWith; dsimp only
  generalize initRandomWeights ops (cfg.bankSize * (cfg.fanIn / 2))
    (Rng.Xoshiro256.seed seed) = p1
  rcases p1 with ⟨vw, r1⟩
  generalize initRandomWeights ops (cfg.bankSize * (cfg.fanIn / 2)) r1 = p2
  rcases p2 with ⟨gw, r2⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initPool1WNl_other_fields (ops : Acorn.Cslu.CsluOps) (hd : ReadoutParams)
    (cfg : Acorn.Cslu.Config) (actCount : Nat) (gtRng : Rng.Xoshiro256) :
    let h := (Acorn.Cslu.initPool1WNl ops hd cfg actCount gtRng).1
    h.wLin = hd.wLin ∧ h.wBias = hd.wBias ∧ h.betaBias = hd.betaBias ∧
    h.hBias = hd.hBias ∧ h.vBias = hd.vBias := by
  unfold Acorn.Cslu.initPool1WNl; dsimp only
  generalize foldNat (cfg.baseCfg.bankSize / 2) (hd.wNl, gtRng) (fun x pu =>
    Acorn.Cslu.initBalancedCol ops x.1 cfg.baseCfg.bankSize (cfg.baseCfg.bankSize / 2 + pu)
      actCount Acorn.Cslu.defaultWnlScale x.2) = p
  rcases p with ⟨wNl', r1⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem csluInit_raw_fields (ops : Acorn.Cslu.CsluOps) (w : WireInterface)
    (cfg : Acorn.Cslu.Config) (seed : UInt64) :
    let s := Acorn.Cslu.CsluState.initialWith ops w cfg seed
    let baseSt := AgentState.initialWith (Acorn.Cslu.r2a2OpsFor ops cfg) w cfg.baseCfg
      (seed ^^^ 0xbf58476d1ce4e5b9)
    s.cfg = cfg ∧ s.stepCount = 0 ∧
    s.actRng = Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) ∧
    s.sigmaR = .zero ∧ s.prev = none ∧ s.gtAccrualP0 = .zero ∧ s.gtAccrualP1 = .zero ∧
    s.sparse.valB = baseSt.sparse.valB ∧ s.sparse.gateB = baseSt.sparse.gateB ∧
    s.sparse.vSp = baseSt.sparse.vSp ∧
    s.head.wLin = baseSt.head.wLin ∧ s.head.wBias = baseSt.head.wBias ∧
    s.head.betaBias = baseSt.head.betaBias ∧
    s.head.hBias = baseSt.head.hBias ∧ s.head.vBias = baseSt.head.vBias ∧
    s.mem = Acorn.Cslu.initRecState cfg ∧
    s.cross = (Acorn.Cslu.initCrossExtra ops cfg baseSt.rng).1 ∧
    (∃ r1 : Rng.Xoshiro256,
      s.head = (Acorn.Cslu.initPool1WNl ops baseSt.head cfg w.iface.maxActions.word.toNat r1).1) ∧
    (∃ r2 : Rng.Xoshiro256,
      s.memHead = (Acorn.Cslu.initMemReadout ops cfg w.iface.maxActions.word.toNat r2).1) := by
  unfold Acorn.Cslu.CsluState.initialWith Acorn.Cslu.initPool1ValW; dsimp only
  generalize hCrE : Acorn.Cslu.initCrossExtra ops cfg _ = pCr
  rcases pCr with ⟨cr, r1⟩
  have hP1 := initPool1WNl_other_fields ops
    (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor ops cfg) w cfg.baseCfg
      (seed ^^^ 0xbf58476d1ce4e5b9)).head cfg w.iface.maxActions.word.toNat r1
  generalize hP1E : Acorn.Cslu.initPool1WNl ops
    (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor ops cfg) w cfg.baseCfg
      (seed ^^^ 0xbf58476d1ce4e5b9)).head cfg w.iface.maxActions.word.toNat r1 = pHd
  rw [hP1E] at hP1
  rcases pHd with ⟨hd1, r2⟩
  generalize hMhE : Acorn.Cslu.initMemReadout ops cfg w.iface.maxActions.word.toNat r2 = pMh
  rcases pMh with ⟨mh, r3⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1, hP1.2.2.2.2, rfl,
    rfl, ⟨r1, by rw [hP1E]⟩, ⟨r2, by rw [hMhE]⟩⟩

theorem csluInit_rec_eSizes (w : WireInterface) (seed : UInt64) :
    (Acorn.Cslu.csluWireFactory.init w seed).mem.traces.eBg.size = 16 ∧
    (Acorn.Cslu.csluWireFactory.init w seed).mem.traces.eBv.size = 16 := by
  rw [Acorn.Cslu.csluWireFactory_init_eq]
  have hMem := (csluInit_raw_fields Acorn.Cslu.defaultCsluOps w
    (Acorn.Cslu.Config.forWire w) seed).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  change (Acorn.Cslu.CsluState.initialWith Acorn.Cslu.defaultCsluOps w
    (Acorn.Cslu.Config.forWire w) seed).mem.traces.eBg.size = 16 ∧
    (Acorn.Cslu.CsluState.initialWith Acorn.Cslu.defaultCsluOps w
      (Acorn.Cslu.Config.forWire w) seed).mem.traces.eBv.size = 16
  rw [hMem]; unfold Acorn.Cslu.initRecState; dsimp only; rw [hM]
  exact ⟨Array.size_replicate, Array.size_replicate⟩

private theorem updateBetaOp_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (blk : Block) (b db : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg blk b db =
      updateBetaOp defaultR2A2CapOps bcfg blk b db := rfl

theorem applyRewNorm_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (sigmaR rew : Binary32) :
    applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg sigmaR rew =
      applyRewNorm defaultR2A2CapOps bcfg sigmaR rew := rfl

theorem computeDb_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (td x hOld vOld : Binary32) :
    computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg td x hOld vOld =
      computeDb defaultR2A2CapOps bcfg td x hOld vOld := rfl

theorem admitCsluOp_default_eq (x : Binary32) :
    Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps x = admit32 x := rfl

theorem csluForWire_baseCfg (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg = Config.forWire w := rfl

theorem csluInit_fields (w : WireInterface) (seed : UInt64) :
    let s0 := Acorn.Cslu.csluWireFactory.init w seed
    s0.cfg = Acorn.Cslu.Config.forWire w ∧
    s0.stepCount = 0 ∧
    s0.actRng = Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) ∧
    s0.sigmaR = .zero ∧
    s0.prev = none ∧
    s0.gtAccrualP0 = .zero ∧
    s0.gtAccrualP1 = .zero ∧
    (∀ a, getB32 s0.head.wBias a = .zero) ∧
    (∀ a, getB32 s0.head.hBias a = .zero) ∧
    (∀ a, getB32 s0.head.vBias a = .zero) ∧
    (∀ a, a < w.iface.maxActions.word.toNat →
      getB32 s0.head.betaBias a = r2a2BetaBiasInitConst) ∧
    (∀ i, getB32 s0.mem.params.bv i = .zero) ∧
    (∀ i, i < 16 → getB32 s0.mem.params.bg i = Acorn.Cslu.initBgForUnit i) ∧
    (∀ i, getB32 s0.mem.dyn.hCur i = .zero) ∧
    (∀ i, getB32 s0.mem.traces.eBg i = .zero) ∧
    (∀ i, getB32 s0.mem.traces.vBg i = .zero) ∧
    (∀ idx, (getB32 s0.memHead.wMem idx).Finite ∧
      |numerical32 (getB32 s0.memHead.wMem idx)| ≤ 18 / 100) ∧
    CsluZeroObsInv w s0 := by
  dsimp only
  have hWf := Acorn.Cslu.csluWireInit_wellFormed w seed
  rw [Acorn.Cslu.csluWireFactory_init_eq] at hWf ⊢
  set s0 := Acorn.Cslu.CsluState.initial w (Acorn.Cslu.Config.forWire w) seed
  have hArrFin : ∀ (arr : Array Binary32),
      ArrayAll (fun x : Binary32 => x.Finite) arr →
      ∀ i, (getB32 arr i).Finite := fun arr hAll i => by
    unfold getB32; split
    · exact hAll i ‹_›
    · exact AcornVerif.Intent.CsluImplementation.Internal.zero32_finite
  have hActPos : 1 ≤ w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  have hCfgB : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  have hCfgO : (Acorn.Cslu.Config.forWire w).baseCfg.obsDim = 64 := rfl
  have hCfgK : (Acorn.Cslu.Config.forWire w).sparseFanIn = 16 := rfl
  have hRaw := csluInit_raw_fields Acorn.Cslu.defaultCsluOps w (Acorn.Cslu.Config.forWire w) seed
  have hBase := agentState_init_zero_fields
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)) w
    (Acorn.Cslu.Config.forWire w).baseCfg (seed ^^^ 0xbf58476d1ce4e5b9)
  have hS0Mem : s0.mem = Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w) :=
    hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBgAt : ∀ i, i < 16 →
      getB32 (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.bg i =
        Acorn.Cslu.initBgForUnit i := by
    unfold Acorn.Cslu.initRecState foldNat
    rw [hCfgM]
    have hLoop : ∀ rem start (acc : Array Binary32), start + rem = 16 → acc.size = start →
        (∀ j, j < start → getB32 acc j = Acorn.Cslu.initBgForUnit j) →
        ∀ i, i < 16 → getB32 (foldNatRec rem start acc fun a u =>
          a.push (Acorn.Cslu.initBgForUnit u)) i = Acorn.Cslu.initBgForUnit i := by
      intro rem; induction rem with
      | zero => intro start _ hSum _ hPre i hi; exact hPre i (by omega)
      | succ rem ih =>
        intro start acc hSum hSz hPre i hi
        unfold foldNatRec; dsimp only
        refine ih (start + 1) (acc.push (Acorn.Cslu.initBgForUnit start)) (by omega)
          (by rw [Array.size_push, hSz]) (fun j hj => ?_) i hi
        by_cases hJ : j < start
        · unfold getB32
          have hP : j < (acc.push (Acorn.Cslu.initBgForUnit start)).size := by
            rw [Array.size_push, hSz]; omega
          rw [dite_eq_left hP, Array.getElem_push_lt (by omega)]
          have hp := hPre j hJ; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
        · have hEq : j = start := by omega
          rw [hEq]; unfold getB32
          have hP : start < (acc.push (Acorn.Cslu.initBgForUnit start)).size := by
            rw [Array.size_push, hSz]; omega
          rw [dite_eq_left hP]
          have hEqP := Array.getElem_push_eq (xs := acc) (x := Acorn.Cslu.initBgForUnit start)
          simpa only [hSz] using hEqP
    exact hLoop 16 0 (Array.mkEmpty 16) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  have hGateEven : ∀ pu i, i < 16 → i % 2 = 0 →
      getB32 s0.cross.gateWMem (pu * 16 + i) = .zero := by
    have hCE : ∀ (rng : Rng.Xoshiro256) (pu i : Nat), i < 16 → i % 2 = 0 →
        getB32 (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) rng).1.gateWMem (pu * 16 + i) = .zero := by
      intro rng
      unfold Acorn.Cslu.initCrossExtra foldNat
      dsimp only
      rw [hCfgM, hCfgB]
      have hLoop : ∀ rem start (acc : Array Binary32) (r : Rng.Xoshiro256),
          acc.size = start →
          (∀ idx, idx % 16 % 2 = 0 → getB32 acc idx = .zero) →
          ∀ idx, idx % 16 % 2 = 0 →
            getB32 (foldNatRec rem start (acc, r) fun (a, r) idx =>
              if idx % 16 % 2 == 1 then
                let (wt, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps
                  Acorn.Cslu.defaultGwScale r
                (a.push wt, r1)
              else (a.push .zero, r)).1 idx = .zero := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ hA idx hIdx; exact hA idx hIdx
        | succ rem ih =>
          intro start acc r hSz hA idx hIdx
          unfold foldNatRec; dsimp only
          by_cases hOdd : (start % 16 % 2 == 1) = true
          · rw [ite_eq_left hOdd]
            set wt := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps
              Acorn.Cslu.defaultGwScale r).1
            refine ih (start + 1) (acc.push wt) _ (by rw [Array.size_push, hSz])
              (fun k hk => ?_) idx hIdx
            have hKNe : k ≠ start := fun hE => by
              subst hE; rw [hk] at hOdd; exact Bool.noConfusion hOdd
            unfold getB32
            by_cases hKLt : k < acc.size
            · have hP : k < (acc.push wt).size := by rw [Array.size_push]; omega
              rw [dite_eq_left hP, Array.getElem_push_lt hKLt]
              have hk' := hA k hk; unfold getB32 at hk'; rwa [dite_eq_left hKLt] at hk'
            · have hNP : ¬ k < (acc.push wt).size := by rw [Array.size_push, hSz]; omega
              rw [dite_eq_right hNP]
          · rw [ite_eq_right hOdd]
            refine ih (start + 1) _ _ (by rw [Array.size_push, hSz]) (fun k hk => ?_) idx hIdx
            unfold getB32
            by_cases hKLt : k < acc.size
            · have hP : k < (acc.push .zero).size := by rw [Array.size_push]; omega
              rw [dite_eq_left hP, Array.getElem_push_lt hKLt]
              have hk' := hA k hk; unfold getB32 at hk'; rwa [dite_eq_left hKLt] at hk'
            · by_cases hKE : k = acc.size
              · subst hKE
                have hP : acc.size < (acc.push .zero).size := by rw [Array.size_push]; omega
                rw [dite_eq_left hP, Array.getElem_push_eq]
              · have hNP : ¬ k < (acc.push .zero).size := by rw [Array.size_push]; omega
                rw [dite_eq_right hNP]
      intro pu i hi hEven
      have hMod : (pu * 16 + i) % 16 % 2 = 0 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]; exact hEven
      exact hLoop (64 / 2 * 16) 0 (Array.mkEmpty (64 / 2 * 16)) rng rfl
        (fun idx _ => by unfold getB32; simp) (pu * 16 + i) hMod
    have hCr : s0.cross = (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) _).1 :=
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro pu i hi hEven
    rw [hCr]; exact hCE _ pu i hi hEven
  have hWMemProps : (∀ idx, (getB32 s0.memHead.wMem idx).Finite ∧
      |numerical32 (getB32 s0.memHead.wMem idx)| ≤ 18 / 100) ∧
      (∀ a i, i < 16 → i % 2 = 1 → getB32 s0.memHead.wMem (a * 16 + i) = .zero) := by
    have hMR : ∀ (rng : Rng.Xoshiro256),
        let wm := (Acorn.Cslu.initMemReadout Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat rng).1.wMem
        (∀ idx, (getB32 wm idx).Finite ∧ |numerical32 (getB32 wm idx)| ≤ 18 / 100) ∧
        (∀ a i, i < 16 → i % 2 = 1 → getB32 wm (a * 16 + i) = .zero) := by
      intro rng
      unfold Acorn.Cslu.initMemReadout foldNat
      rw [hCfgM]
      have hLoop : ∀ rem start (arr : Array Binary32) (r : Rng.Xoshiro256),
          start + rem = 16 → arr.size = w.iface.maxActions.word.toNat * 16 →
          (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 18 / 100) →
          (∀ a i, i < 16 → i % 2 = 1 → getB32 arr (a * 16 + i) = .zero) →
          let out := (foldNatRec rem start (arr, r) fun (arr, r) i =>
            if i % 2 == 0 then
              Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 16 i
                w.iface.maxActions.word.toNat Acorn.Cslu.defaultWmScale r
            else (arr, r)).1
          (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 18 / 100) ∧
          (∀ a i, i < 16 → i % 2 = 1 → getB32 out (a * 16 + i) = .zero) := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ _ hB hO; exact ⟨hB, hO⟩
        | succ rem ih =>
          intro start arr r hSum hSz hB hO
          unfold foldNatRec; dsimp only
          by_cases hEv : (start % 2 == 0) = true
          · rw [ite_eq_left hEv]
            have hCol := initBalancedCol_bound_aux arr 16 start w.iface.maxActions.word.toNat
              hActPos hActLe (by omega) hSz hB r
            refine ih (start + 1) _ _ (by omega) hCol.1 hCol.2.1 fun a i hi hOdd => ?_
            have hNe : i ≠ start := fun hE => by
              rw [hE] at hOdd; rw [hOdd] at hEv; exact Bool.noConfusion hEv
            exact (hCol.2.2 a i hi hNe).trans (hO a i hi hOdd)
          · rw [ite_eq_right hEv]
            exact ih (start + 1) arr r (by omega) hSz hB hO
      exact hLoop 16 0 (Array.replicate (w.iface.maxActions.word.toNat * 16) .zero) rng rfl
        Array.size_replicate
        (fun idx => by
          rw [getB32_replicate_zero]
          exact ⟨by decide, by
            rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩)
        (fun a i _ _ => getB32_replicate_zero _ _)
    obtain ⟨r2, hMh⟩ := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hMh' : s0.memHead = (Acorn.Cslu.initMemReadout Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat r2).1 := hMh
    rw [hMh']; exact hMR r2
  have hWNlProps : (∀ a u, u < 32 → getB32 s0.head.wNl (a * 64 + u) = .zero) ∧
      (∀ idx, (getB32 s0.head.wNl idx).Finite ∧ |numerical32 (getB32 s0.head.wNl idx)| ≤ 512) := by
    have hWnlSc : Acorn.Cslu.defaultWnlScale.Finite ∧
        0 ≤ numerical32 Acorn.Cslu.defaultWnlScale ∧
        numerical32 Acorn.Cslu.defaultWnlScale ≤ 1 := by
      have hV : numerical32 Acorn.Cslu.defaultWnlScale = 16608596 / 268435456 := by
        change (1 : ℚ) * 16608596 * (2 : ℚ) ^ (-28 : Int) = 16608596 / 268435456; norm_num
      exact ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩
    have hP1 : ∀ (hd : ReadoutParams) (rng : Rng.Xoshiro256),
        hd.wNl.size = w.iface.maxActions.word.toNat * 64 →
        (∀ a u, u < 32 → getB32 hd.wNl (a * 64 + u) = .zero) →
        (∀ idx, (getB32 hd.wNl idx).Finite ∧ |numerical32 (getB32 hd.wNl idx)| ≤ 512) →
        let out := (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps hd
          (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat rng).1.wNl
        (∀ a u, u < 32 → getB32 out (a * 64 + u) = .zero) ∧
        (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) := by
      intro hd rng hSz0 hZ hB0
      unfold Acorn.Cslu.initPool1WNl foldNat
      dsimp only
      rw [hCfgB, show (64 / 2 : Nat) = 32 from rfl]
      have hLoop : ∀ rem start (arr : Array Binary32) (r : Rng.Xoshiro256),
          start + rem = 32 → arr.size = w.iface.maxActions.word.toNat * 64 →
          (∀ a u, u < 32 → getB32 arr (a * 64 + u) = .zero) →
          (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 512) →
          let out := (foldNatRec rem start (arr, r) fun (arr, r) pu =>
            Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 64 (32 + pu)
              w.iface.maxActions.word.toNat Acorn.Cslu.defaultWnlScale r).1
          (∀ a u, u < 32 → getB32 out (a * 64 + u) = .zero) ∧
          (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ _ hA hB; exact ⟨hA, hB⟩
        | succ rem ih =>
          intro start arr r hSum hSz hA hB
          unfold foldNatRec; dsimp only
          have hG := initBalancedCol_bound_gen arr 64 (32 + start) w.iface.maxActions.word.toNat
            Acorn.Cslu.defaultWnlScale hActPos hActLe (by omega) hSz
            hWnlSc.1 hWnlSc.2.1 hWnlSc.2.2 hB r
          refine ih (start + 1) _ _ (by omega) hG.1 (fun a u hu => ?_) hG.2
          have hColKeep : ∀ (m : Array Binary32) (col : Nat) (hC : 32 ≤ col) (hCLt : col < 64)
              (hCEq : getB32 m (a * 64 + u) = .zero) (rr : Rng.Xoshiro256),
              getB32 (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps m 64 col
                w.iface.maxActions.word.toNat Acorn.Cslu.defaultWnlScale rr).1
                (a * 64 + u) = .zero := by
            intro m col hC hCLt hCEq rr
            unfold Acorn.Cslu.initBalancedCol foldNat; dsimp only
            have hL1 : ∀ n1 s1 (ar : Array Binary32) (s64 : Binary64) (r1 : Rng.Xoshiro256),
                getB32 ar (a * 64 + u) = .zero →
                getB32 (foldNatRec n1 s1 (ar, s64, r1) fun (ar, s64, r1) k =>
                  let (v, r2) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps
                    Acorn.Cslu.defaultWnlScale r1
                  (setB32 ar (k * 64 + col) v, s64.add (Conversion.widen v), r2)).1
                  (a * 64 + u) = .zero := by
              intro n1; induction n1 with
              | zero => intro _ _ _ _ h; exact h
              | succ n1 ih1 =>
                intro s1 ar s64 r1 h; unfold foldNatRec; dsimp only
                apply ih1 (s1 + 1)
                have hNe : a * 64 + u ≠ s1 * 64 + col := by omega
                rw [getB32_setB32_ne _ _ _ _ hNe]; exact h
            have hL2 : ∀ n2 s2 (ar : Array Binary32) (m64 : Binary64),
                getB32 ar (a * 64 + u) = .zero →
                getB32 (foldNatRec n2 s2 ar fun ar k =>
                  let idx := k * 64 + col
                  setB32 ar idx (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                    (Conversion.narrow ((Conversion.widen (getB32 ar idx)).sub m64))))
                  (a * 64 + u) = .zero := by
              intro n2; induction n2 with
              | zero => intro _ _ _ h; exact h
              | succ n2 ih2 =>
                intro s2 ar m64 h; unfold foldNatRec; dsimp only
                apply ih2 (s2 + 1)
                have hNe : a * 64 + u ≠ s2 * 64 + col := by omega
                rw [getB32_setB32_ne _ _ _ _ hNe]; exact h
            exact hL2 _ 0 _ _ (hL1 _ 0 m _ rr hCEq)
          exact hColKeep arr (32 + start) (by omega) (by omega) (hA a u hu) r
      exact hLoop 32 0 hd.wNl rng rfl hSz0 hZ hB0
    obtain ⟨r1, hHd⟩ := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hHd' : s0.head = (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps
        (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w)) w (Acorn.Cslu.Config.forWire w).baseCfg
          (seed ^^^ 0xbf58476d1ce4e5b9)).head (Acorn.Cslu.Config.forWire w)
        w.iface.maxActions.word.toNat r1).1 := hHd
    have hWNl0 : (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w)) w (Acorn.Cslu.Config.forWire w).baseCfg
        (seed ^^^ 0xbf58476d1ce4e5b9)).head.wNl =
        Array.replicate (w.iface.maxActions.word.toNat * 64) .zero :=
      hBase.2.2.2.2.1.trans (by rw [hCfgB])
    rw [hHd']
    exact hP1 _ r1 (by rw [hWNl0, Array.size_replicate])
      (fun a u _ => by rw [hWNl0]; exact getB32_replicate_zero _ _)
      (fun idx => by
        rw [hWNl0, getB32_replicate_zero]
        exact ⟨by decide, by
          rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩)
  have hBetaBias : ∀ a, a < w.iface.maxActions.word.toNat →
      getB32 s0.head.betaBias a = r2a2BetaBiasInitConst := fun a ha => by
    have hHeadBb : s0.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
        (updateBetaOp
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          (Acorn.Cslu.Config.forWire w).baseCfg .bias
          (Portable.ln (Acorn.Cslu.Config.forWire w).baseCfg.alphaInitBias) .zero) :=
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.2.1
    rw [hHeadBb, getB32_replicate_lt _ a _ ha, updateBetaOp_r2a2OpsFor_eq, csluForWire_baseCfg]
    exact r2a2_updateBeta_biasInit_zero w
  have hS0ZeroFields :
      s0.sparse.valB = Array.replicate 64 .zero ∧
      s0.sparse.gateB = Array.replicate 64 .zero ∧
      s0.sparse.vSp = Array.replicate 64 .zero ∧
      s0.head.wLin = Array.replicate (w.iface.maxActions.word.toNat * 64) .zero ∧
      s0.head.wBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
      s0.head.hBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
      s0.head.vBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
      s0.mem.params.bv = Array.replicate 16 .zero ∧
      s0.mem.dyn.hCur = Array.replicate 16 .zero ∧
      s0.mem.traces.eBg = Array.replicate 16 .zero ∧
      s0.mem.traces.vBg = Array.replicate 16 .zero ∧
      s0.mem.traces.vBv = Array.replicate 16 .zero ∧
      s0.mem.traces.vWg = Array.replicate (16 * 16) .zero ∧
      s0.mem.traces.vWv = Array.replicate (16 * 16) .zero ∧
      s0.mem.traces.eWg = Array.replicate (16 * 16) .zero ∧
      s0.mem.traces.eWv = Array.replicate (16 * 16) .zero ∧
      s0.mem.params.wg = Array.replicate (16 * 16) .zero ∧
      s0.mem.params.wv = Array.replicate (16 * 16) .zero := by
    have hRecZero :
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.bv =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).dyn.hCur =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.eBg =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vBg =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vBv =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vWg =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vWv =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.eWg =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.eWv =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.wg =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.wv =
          Array.replicate (16 * 16) .zero := by
      unfold Acorn.Cslu.initRecState; dsimp only
      rw [hCfgM, hCfgK]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hRaw.2.2.2.2.2.2.2.1.trans (hBase.1.trans (by rw [hCfgB])),
      hRaw.2.2.2.2.2.2.2.2.1.trans (hBase.2.1.trans (by rw [hCfgB])),
      hRaw.2.2.2.2.2.2.2.2.2.1.trans (hBase.2.2.1.trans (by rw [hCfgB])),
      hRaw.2.2.2.2.2.2.2.2.2.2.1.trans (hBase.2.2.2.1.trans (by rw [hCfgO])),
      hRaw.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.1,
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.2.2.1,
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.2.2.2,
      by rw [hS0Mem]; exact hRecZero.1,
      by rw [hS0Mem]; exact hRecZero.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.2.2.2⟩
  have hInv : CsluZeroObsInv w s0 :=
    { cfg_eq := hRaw.1
      gtP0_zero := hRaw.2.2.2.2.2.1
      gtP1_zero := hRaw.2.2.2.2.2.2.1
      valB_zero := fun u => by
        rw [hS0ZeroFields.1, getB32_replicate_zero]; exact isZero32_zero
      gateB_zero := fun u => by
        rw [hS0ZeroFields.2.1, getB32_replicate_zero]; exact isZero32_zero
      vSp_zero := fun u => by
        rw [hS0ZeroFields.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      wLin_zero := fun i => by
        rw [hS0ZeroFields.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      wNl_pool0_zero := fun a u hu => by rw [hWNlProps.1 a u hu]; exact isZero32_zero
      wNl_finite := fun i => (hWNlProps.2 i).1
      wNl_bound := fun i => (hWNlProps.2 i).2
      wBias_size := hWf.headWf.wBiasSize
      betaBias_size := hWf.headWf.betaBiasSize
      hBias_size := hWf.headWf.hBiasSize
      vBias_size := hWf.headWf.vBiasSize
      betaLin_size := hWf.headWf.betaLinSize
      betaNl_size := hWf.headWf.betaNlSize
      betaMem_size := hWf.memHeadWf.betaMemSize
      wMem_size := hWf.memHeadWf.wMemSize
      wMem_finite := fun i => (hWMemProps.1 i).1
      wMem_bound := fun i => (hWMemProps.1 i).2.trans (by norm_num)
      gateWMem_finite := hArrFin _ hWf.crossWf.gateWMemFinite
      gateWMem_even_zero := fun pu i hi hEv => by rw [hGateEven pu i hi hEv]; exact isZero32_zero
      wMem_odd_zero := fun a i hi hOdd => by rw [hWMemProps.2 a i hi hOdd]; exact isZero32_zero
      bv_size := hWf.recWf.bvSize
      bg_size := hWf.recWf.bgSize
      wg_size := hWf.recWf.wgSize
      wv_size := hWf.recWf.wvSize
      vBg_size := hWf.recWf.vBgSize
      vBv_size := hWf.recWf.vBvSize
      vWg_size := hWf.recWf.vWgSize
      vWv_size := hWf.recWf.vWvSize
      bv_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      hCur_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      hCur_finite := fun i => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]
        exact AcornVerif.Intent.CsluImplementation.Internal.zero32_finite
      vBg_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      vBv_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      vWg_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      vWv_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      eWg_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      eWv_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]
        exact isZero32_zero
      wg_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]
        exact isZero32_zero
      wv_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, getB32_replicate_zero]
        exact isZero32_zero
      prev_inv := fun _ h => by
        have hNone : s0.prev = none := hRaw.2.2.2.2.1
        rw [hNone] at h; cases h }
  exact ⟨hRaw.1, hRaw.2.1, hRaw.2.2.1, hRaw.2.2.2.1, hRaw.2.2.2.2.1,
    hRaw.2.2.2.2.2.1, hRaw.2.2.2.2.2.2.1,
    fun a => by rw [hS0ZeroFields.2.2.2.2.1]; exact getB32_replicate_zero _ a,
    fun a => by rw [hS0ZeroFields.2.2.2.2.2.1]; exact getB32_replicate_zero _ a,
    fun a => by rw [hS0ZeroFields.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ a,
    hBetaBias,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    fun i hi => by rw [hS0Mem]; exact hBgAt i hi,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    hWMemProps.1,
    hInv⟩

end AcornVerif.V2.CsluBridge
