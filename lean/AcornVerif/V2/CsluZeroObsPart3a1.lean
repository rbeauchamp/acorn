module

public import AcornVerif.V2.CsluZeroObsPart1a1

@[expose] public section

namespace AcornVerif.V2.CsluZeroObs

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded forWire_betaMax_eq_ln_eta
  abs32_finite_and_val maxEmaNorm_props maxEmaUpdate_props)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact ulp32_le_m24 ulp32_le_m23
  defaultBetaMin_val defaultEtaBias_val etaBias_ln_spec etaLin_ln_spec
  forWire_betaMin forWire_betaMaxLin forWire_betaMaxBias forWire_betaMaxOf_bias
  forWire_betaMaxOf_linear forWire_etaOf_bias)
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge

theorem computeJPrev_zeroObs_exact (w : WireInterface)
    (wMem oldWNl gateWMem prevP prevQ : Array Binary32) (pa : Nat)
    (hWMemF : ∀ idx, (getB32 wMem idx).Finite)
    (hWMemB : ∀ idx, |numerical32 (getB32 wMem idx)| ≤ 512)
    (hWNlF : ∀ i, (getB32 oldWNl i).Finite)
    (hGateF : ∀ i, (getB32 gateWMem i).Finite)
    (hPrevP : ∀ u, IsZero32 (getB32 prevP u)) :
    let jp := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) wMem oldWNl gateWMem prevP prevQ pa).val
    ∀ i, i < 16 →
      (getB32 jp i).Finite ∧
      numerical32 (getB32 jp i) = numerical32 (getB32 wMem (pa * 16 + i)) := by
  unfold Acorn.Cslu.computeJPrevCosted foldNatCosted
  simp only [costedBind_val]
  have hCfgB : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  generalize (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = bankSz at hCfgB ⊢
  generalize (Acorn.Cslu.Config.forWire w).memUnits = memU at hCfgM ⊢
  subst hCfgB; subst hCfgM
  have hInit : ∀ rem start (acc : Array Binary64), start + rem = 16 → acc.size = start →
      (∀ i, i < start → ∃ h : i < acc.size, (acc[i]'h).Finite ∧
        numerical64 (acc[i]'h) = numerical32 (getB32 wMem (pa * 16 + i))) →
      let out := (foldNatRecCosted rem start acc fun acc i =>
        CostedWith.op .read (acc.push (Conversion.widen (getB32 wMem (pa * 16 + i))))).val
      out.size = 16 ∧
      ∀ i, i < 16 → ∃ h : i < out.size, (out[i]'h).Finite ∧
        numerical64 (out[i]'h) = numerical32 (getB32 wMem (pa * 16 + i)) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum hSz hPre; unfold foldNatRecCosted; rw [CostedWith.op_val]
      have hE : start = 16 := by omega
      subst hE; exact ⟨hSz, hPre⟩
    | succ rem ih =>
      intro start acc hSum hSz hPre
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      set v := Conversion.widen (getB32 wMem (pa * 16 + start))
      refine ih (start + 1) (acc.push v) (by omega) (by rw [Array.size_push, hSz]) fun i hi => ?_
      have hP : i < (acc.push v).size := by rw [Array.size_push, hSz]; omega
      refine ⟨hP, ?_⟩
      by_cases hLt : i < start
      · rw [Array.getElem_push_lt (by omega)]; exact (hPre i hLt).2
      · have hEq : i = start := by omega
        subst hEq
        have hEqP := Array.getElem_push_eq (xs := acc) (x := v)
        rw [show (acc.push v)[i]'hP = v by simpa only [hSz] using hEqP]
        exact ⟨Conversion.widen_finite _ (hWMemF _), numerical_widen_exact _ (hWMemF _)⟩
  obtain ⟨hJInitSz, hJInitP⟩ := hInit 16 0 (Array.mkEmpty 16) rfl rfl
    (fun _ h => absurd h (Nat.not_lt_zero _))
  set jInit := (foldNatRecCosted 16 0 (Array.mkEmpty 16) fun acc i =>
    CostedWith.op .read (acc.push (Conversion.widen (getB32 wMem (pa * 16 + i))))).val
  have hPool1 : ∀ rem start (jArr : Array Binary64), jArr.size = 16 →
      (∀ i, i < 16 → ∃ h : i < jArr.size, (jArr[i]'h).Finite ∧
        numerical64 (jArr[i]'h) = numerical32 (getB32 wMem (pa * 16 + i))) →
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
      ∀ i, i < 16 → ∃ h : i < out.size, (out[i]'h).Finite ∧
        numerical64 (out[i]'h) = numerical32 (getB32 wMem (pa * 16 + i)) := by
    intro rem; induction rem with
    | zero => intro _ _ hSz hP; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hP⟩
    | succ rem ih =>
      intro start jArr hSz hP
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ih (start + 1) jArr hSz hP
      · have hTp : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (Portable.tanh (getB32 prevP (32 + start)))) := by
          rcases isZero32_cases (hPrevP (32 + start)) with h | h <;> rw [h]
          · rw [tanh_zero]; exact isZero32_zero
          · exact ⟨by decide, by decide⟩
        set tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevQ (32 + start)))
        let dQdqVal : Binary64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (((getB32 oldWNl (pa * 64 + (32 + start))).mul
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Portable.tanh (getB32 prevP (32 + start))))).mul
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Binary32.one.sub (tq.mul tq)))))
        have hDQ0 : IsZero64 dQdqVal :=
          widen_of_isZero32 (isZero32_admit32
            (mul32_zero_left_isZero (mul32_zero_right_isZero (hWNlF _) hTp) (admit32_finite _)))
        have hInner : ∀ (dQdq : Binary64), IsZero64 dQdq →
            ∀ r1 s1 (arr : Array Binary64), arr.size = 16 →
            (∀ i, i < 16 → ∃ h : i < arr.size, (arr[i]'h).Finite ∧
              numerical64 (arr[i]'h) = numerical32 (getB32 wMem (pa * 16 + i))) →
            let out := (foldNatRecCosted r1 s1 arr fun arr i =>
              let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
              let gw := Conversion.widen (getB32 gateWMem (start * 16 + i))
              let nxt := cur.add (dQdq.mul gw)
              let arr' := if hI : i < arr.size then arr.set i nxt hI else arr
              CostedWith.op .sparseBackprop arr').val
            out.size = 16 ∧
            ∀ i, i < 16 → ∃ h : i < out.size, (out[i]'h).Finite ∧
              numerical64 (out[i]'h) = numerical32 (getB32 wMem (pa * 16 + i)) := by
          intro dQdq hDQ r1; induction r1 with
          | zero =>
            intro _ _ hS hIP; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hS, hIP⟩
          | succ r1 ih1 =>
            intro s1 arr hS hIP
            unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
            by_cases hLt : s1 < arr.size
            · simp only [hLt, ↓reduceDIte]
              let nxt := (arr[s1]'hLt).add
                (dQdq.mul (Conversion.widen (getB32 gateWMem (start * 16 + s1))))
              refine ih1 (s1 + 1) (arr.set s1 nxt hLt) (by rw [Array.size_set, hS]) fun i hi => ?_
              have hiS : i < (arr.set s1 nxt hLt).size := by rw [Array.size_set, hS]; exact hi
              refine ⟨hiS, ?_⟩
              by_cases hIE : i = s1
              · subst hIE; rw [Array.getElem_set_self]
                obtain ⟨_, hCF, hCV⟩ := hIP i hi
                have hM := mul64_zero_left hDQ (Conversion.widen_finite _ (hGateF (start * 16 + i)))
                have hA := add64_zero_right hCF hM (by
                  rw [hCV]; exact (hWMemB _).trans (by norm_num))
                exact ⟨hA.1, hA.2.trans hCV⟩
              · rw [Array.getElem_set_ne hLt (by omega) (Ne.symm hIE)]
                exact (hIP i hi).2
            · rw [dite_eq_right hLt]; exact ih1 (s1 + 1) arr hS hIP
        obtain ⟨hSz', hP'⟩ := hInner dQdqVal hDQ0 16 0 jArr hSz hP
        exact ih (start + 1) _ hSz' hP'
  obtain ⟨_, hJ64P⟩ := hPool1 32 0 jInit hJInitSz hJInitP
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
      (∀ i, i < start → (getB32 out i).Finite ∧
        numerical32 (getB32 out i) = numerical32 (getB32 wMem (pa * 16 + i))) →
      ∀ i, i < 16 →
        let r := getB32 (foldNatRecCosted rem start out fun out i =>
          let v := if hI : i < j64.size then j64[i]'hI else PortableTrig.zero64
          CostedWith.op .sparseBackprop
            (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Conversion.narrow v)))).val i
        r.Finite ∧ numerical32 r = numerical32 (getB32 wMem (pa * 16 + i)) := by
    intro rem; induction rem with
    | zero => intro start _ hSum _ hP i hi; unfold foldNatRecCosted; rw [CostedWith.op_val]
              exact hP i (by omega)
    | succ rem ih =>
      intro start out hSum hSz hP i hi
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      set vPush := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (if hI : start < j64.size then j64[start]'hI else PortableTrig.zero64))
      refine ih (start + 1) (out.push vPush) (by omega) (by rw [Array.size_push, hSz])
        (fun k hk => ?_) i hi
      unfold getB32
      have hP2 : k < (out.push vPush).size := by rw [Array.size_push, hSz]; omega
      rw [dite_eq_left hP2]
      by_cases hKLt : k < start
      · rw [Array.getElem_push_lt (by omega)]
        have hk' := hP k hKLt; unfold getB32 at hk'; rwa [dite_eq_left (by omega)] at hk'
      · have hEq : k = start := by omega
        subst hEq
        have hEqP := Array.getElem_push_eq (xs := out) (x := vPush)
        rw [show (out.push vPush)[k]'hP2 = vPush by simpa only [hSz] using hEqP]
        obtain ⟨hK, hKF, hKV⟩ := hJ64P k (by omega)
        dsimp only [vPush]; rw [dite_eq_left hK]
        have hN := narrow_eq_of_val hKF (hWMemF _) (hWMemB _) hKV
        rw [admitCsluOp_default, admit32_of_finite _ hN.1]; exact hN
  exact hOut 16 0 (Array.mkEmpty 16) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))


end AcornVerif.V2.CsluZeroObs
