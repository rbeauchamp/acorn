module

public import AcornVerif.V2.CsluZeroObsPart1a
public import AcornVerif.Intent.CsluImplScale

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


theorem recLearnBiasVec_detail (w : WireInterface) (td : Binary32)
    (jPrev es vs : Array Binary32) (hVsSz : vs.size = 16) (dq0 : Binary64)
    (hDq0F : dq0.Finite) {M : ℚ} (hM0 : 0 ≤ M) (hDq0B : |numerical64 dq0| ≤ M)
    (hJPOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    {J E : ℚ} (hJ0 : 0 ≤ J) (hE0 : 0 ≤ E) (hJLe : J ≤ 1) (hELe : E ≤ 4)
    (hJPB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ J)
    (hEB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 es i).Finite ∧ |numerical32 (getB32 es i)| ≤ E)
    (hMBnd : M + 8 * (J * E * (502 / 10000) + 1 / 100000) ≤ 10) :
    let out := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) td jPrev es vs dq0).val
    out.1.size = 16 ∧
    out.2.2.Finite ∧
    |numerical64 out.2.2| ≤ M + 8 * (J * E * (502 / 10000) + 1 / 100000) ∧
    (∀ i, i < 16 →
      let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
      getB32 out.1 i = r.1 ∧ getB32 out.2.1 i = r.2.1 ∧
      (getB32 out.2.1 i).Finite ∧ |numerical32 (getB32 out.2.1 i)| ≤ 501 / 10000) := by
  have hArB : numerical32 Acorn.Cslu.defaultAlphaRec ≤ 501 / 10000 := by
    rw [defaultAlphaRec_val]; norm_num
  have hStepB : ∀ (ji eVal vOld : Binary32),
      let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td ji eVal vOld
      r.2.1.Finite ∧ |numerical32 r.2.1| ≤ 501 / 10000 := by
    intro ji eVal vOld; unfold Acorn.Cslu.slotStepUpdate; dsimp only
    split
    · exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩
    · have hOps1 : Acorn.Cslu.defaultCsluOps.slotNormStep = Acorn.Cslu.slotNormStep32 := rfl
      have hOps2 : Acorn.Cslu.defaultCsluOps.slotScaleUpdate = Acorn.Cslu.slotScaleUpdate32 := rfl
      rw [hOps1, hOps2]
      set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ji)).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps eVal))))))))
      set vNew := admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) vOld
        (abs32 gp))
      have hS := slotNormStep32_props w gp vNew
      refine ⟨hS.1, abs_le.mpr ⟨?_, ?_⟩⟩
      · linarith only [hS.2.1, hArB]
      · linarith only [hS.2.2.1, hArB]
  have hStepDqEven : ∀ (i : Nat), i < 16 → i % 2 = 0 →
      let dqi := (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td (getB32 jPrev i) (getB32 es i) (getB32 vs i)).2.2
      dqi.Finite ∧ |numerical64 dqi| ≤ J * E * (502 / 10000) + 1 / 200000 := by
    intro i hi hEv
    dsimp only; unfold Acorn.Cslu.slotStepUpdate; dsimp only
    split
    · exact ⟨zero64_finite, by rw [zero64_val, abs_zero]; positivity⟩
    · have hJF := (hJPB i hi hEv).1; have hJB := (hJPB i hi hEv).2
      have hEF := (hEB i hi hEv).1; have hEB2 := (hEB i hi hEv).2
      have hAdJ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 jPrev i) =
          getB32 jPrev i := admit32_of_finite _ hJF
      have hAdE : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 es i) =
          getB32 es i := admit32_of_finite _ hEF
      rw [hAdJ, hAdE]
      have hM64 := binary64_mul_finite_error (Conversion.widen (getB32 jPrev i))
        (Conversion.widen (getB32 es i)) (Conversion.widen_finite _ hJF)
        (Conversion.widen_finite _ hEF) (by
          rw [numerical_widen_exact _ hJF, numerical_widen_exact _ hEF, abs_mul]
          have hP : |numerical32 (getB32 jPrev i)| * |numerical32 (getB32 es i)| ≤ J * E :=
            mul_le_mul hJB hEB2 (abs_nonneg _) hJ0
          linarith)
      set ph64 := (Conversion.widen (getB32 jPrev i)).mul (Conversion.widen (getB32 es i))
      have hPh64B : |numerical64 ph64| ≤ J * E + 1 / 1000000 := by
        have h1 := abs_le.mp hM64.2
        rw [numerical_widen_exact _ hJF, numerical_widen_exact _ hEF] at h1
        have hP : |numerical32 (getB32 jPrev i) * numerical32 (getB32 es i)| ≤ J * E := by
          rw [abs_mul]; exact mul_le_mul hJB hEB2 (abs_nonneg _) hJ0
        have hP' := abs_le.mp hP
        rw [abs_le]; constructor <;> linarith
      have hNar := narrow_finite_and_error ph64 hM64.1 (B := 5) (by norm_num) (by
        have h1 : |numerical64 ph64| ≤ 5 := hPh64B.trans (by nlinarith)
        exact_mod_cast h1)
      have hUlp : ulp Format.binary32 (numerical64 ph64 : ℝ) ≤ (2 : ℝ) ^ (-20 : Int) := by
        have h1 : |numerical64 ph64| ≤ 8 := hPh64B.trans (by nlinarith)
        have h1R := cast_abs_le_real h1
        norm_num at h1R
        exact ulp32_le_of_abs_le_zpow (k := 3) (by norm_num) (by norm_num; exact h1R)
      norm_num at hUlp
      set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow ph64)
      have hPhEq : ph = Conversion.narrow ph64 := admit32_of_finite _ hNar.1
      have hPhB : |numerical32 ph| ≤ J * E + 1 / 100000 := by
        rw [hPhEq]
        apply (Rat.cast_le (K := ℝ)).mp; push_cast
        have h1 := abs_le.mp hNar.2
        have h2 := abs_le.mp (cast_abs_le_real hPh64B); push_cast at h2
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, hUlp, h2.1, h2.2]
      have hPhF : ph.Finite := by rw [hPhEq]; exact hNar.1
      have hOps1 : Acorn.Cslu.defaultCsluOps.slotNormStep = Acorn.Cslu.slotNormStep32 := rfl
      have hOps2 : Acorn.Cslu.defaultCsluOps.slotScaleUpdate =
          Acorn.Cslu.slotScaleUpdate32 := rfl
      rw [hOps1, hOps2]
      set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
          (Conversion.widen ph)))
      set vNew := admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
        (getB32 vs i) (abs32 gp))
      set stp := Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew
      have hStpP := slotNormStep32_props w gp vNew
      have hStpF : stp.Finite := hStpP.1
      have hStpB : |numerical32 stp| ≤ 501 / 10000 :=
        abs_le.mpr ⟨by linarith [hStpP.2.1, hArB], by linarith [hStpP.2.2.1, hArB]⟩
      have hAdStp : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps stp = stp :=
        admit32_of_finite _ hStpF
      rw [hAdStp]
      have hDq := binary64_mul_finite_error (Conversion.widen ph) (Conversion.widen stp)
        (Conversion.widen_finite _ hPhF) (Conversion.widen_finite _ hStpF) (by
          rw [numerical_widen_exact _ hPhF, numerical_widen_exact _ hStpF, abs_mul]
          have hPhLe5 : |numerical32 ph| ≤ 5 := by nlinarith only [hPhB, hJ0, hE0, hJLe, hELe]
          nlinarith only [hPhLe5, hStpB, abs_nonneg (numerical32 ph),
            abs_nonneg (numerical32 stp)])
      refine ⟨hDq.1, ?_⟩
      have h1 := abs_le.mp hDq.2
      rw [numerical_widen_exact _ hPhF, numerical_widen_exact _ hStpF] at h1
      have hP : |numerical32 ph * numerical32 stp| ≤ (J * E + 1 / 100000) * (501 / 10000) := by
        rw [abs_mul]; exact mul_le_mul hPhB hStpB (abs_nonneg _) (by positivity)
      have hP' := abs_le.mp hP
      rw [abs_le]; constructor <;> linarith
  have hStepDqOdd' : ∀ (i : Nat), i < 16 → i % 2 = 1 →
      let dqi := (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td (getB32 jPrev i) (getB32 es i) (getB32 vs i)).2.2
      IsZero64 dqi := by
    intro i hi hO
    dsimp only; unfold Acorn.Cslu.slotStepUpdate; dsimp only
    have hPh0 : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 jPrev i))).mul
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 es i)))))) :=
      narrow_of_isZero64 (mul64_zero_left
        (widen_of_isZero32 (isZero32_admit32 (hJPOdd i hi hO)))
        (Conversion.widen_finite _ (admit32_finite _)))
    split
    · exact isZero64_zero
    · exact mul64_zero_left (widen_of_isZero32 hPh0)
        (Conversion.widen_finite _ (admit32_finite _))
  unfold Acorn.Cslu.recLearnBiasVecCosted foldNatCosted
  dsimp only [Acorn.Cslu.Config.forWire, Acorn.Cslu.csluMemUnits]
  have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
      start + rem = 16 → vArr.size = 16 → rsArr.size = start →
      (∀ i, start ≤ i → getB32 vArr i = getB32 vs i) →
      dq.Finite → |numerical64 dq| ≤
        M + (((start + 1) / 2 : Nat) : ℚ) * (J * E * (502 / 10000) + 1 / 100000) →
      (∀ i, i < start →
        let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
          td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
        getB32 vArr i = r.1 ∧ getB32 rsArr i = r.2.1 ∧
        (getB32 rsArr i).Finite ∧ |numerical32 (getB32 rsArr i)| ≤ 501 / 10000) →
      let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) i =>
        let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td (getB32 jPrev i) (getB32 es i) (getB32 vArr i)
        CostedWith.op .sparseBackprop (setB32 vArr i vNew, rsArr.push stp, dq.add dqi)).val
      out.1.size = 16 ∧ out.2.2.Finite ∧
      |numerical64 out.2.2| ≤ M + 8 * (J * E * (502 / 10000) + 1 / 100000) ∧
      (∀ i, i < 16 →
        let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
          td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
        getB32 out.1 i = r.1 ∧ getB32 out.2.1 i = r.2.1 ∧
        (getB32 out.2.1 i).Finite ∧ |numerical32 (getB32 out.2.1 i)| ≤ 501 / 10000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hVSz _ _ hDqF hDqB hPre
      have hE : start = 16 := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]
      have h16 : (((16 + 1) / 2 : Nat) : ℚ) = 8 := by norm_num
      rw [h16] at hDqB
      exact ⟨hVSz, hDqF, hDqB, hPre⟩
    | succ rem ih =>
      intro start vArr rsArr dq hSum hVSz hRSz hTail hDqF hDqB hPre
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hCurV : getB32 vArr start = getB32 vs start := hTail start le_rfl
      set r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td (getB32 jPrev start) (getB32 es start) (getB32 vArr start)
      have hREq : r = Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td (getB32 jPrev start) (getB32 es start)
          (getB32 vs start) := by dsimp only [r]; rw [hCurV]
      have hDqLe10 : |numerical64 dq| ≤ 10 := by
        have hCnt : ((start + 1) / 2 : Nat) ≤ 8 := by omega
        have hCntQ : (((start + 1) / 2 : Nat) : ℚ) ≤ 8 := Nat.cast_le.mpr hCnt
        have hNonneg : (0 : ℚ) ≤ J * E * (502 / 10000) + 1 / 100000 := by positivity
        nlinarith [hDqB, hCntQ, hNonneg, hMBnd]
      have hNextDq : (dq.add r.2.2).Finite ∧
          |numerical64 (dq.add r.2.2)| ≤
            M + (((start + 1 + 1) / 2 : Nat) : ℚ) * (J * E * (502 / 10000) + 1 / 100000) := by
        by_cases hEv : start % 2 = 0
        · have hDqi := hStepDqEven start hStLt hEv
          rw [← hREq] at hDqi
          have hA := binary64_add_finite_error dq r.2.2 hDqF hDqi.1 (by
            have := abs_le.mp hDqLe10; have := abs_le.mp hDqi.2
            have hD : J * E * (502 / 10000) + 1 / 200000 ≤ 1 := by nlinarith
            rw [abs_le]; constructor <;> linarith)
          refine ⟨hA.1, ?_⟩
          have hStepCnt : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 + 1 := by omega
          rw [hStepCnt, Nat.cast_add, Nat.cast_one]
          have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hDqB; have h3 := abs_le.mp hDqi.2
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
        · have hOdd : start % 2 = 1 := by omega
          have hZ := hStepDqOdd' start hStLt hOdd
          rw [← hREq] at hZ
          have hA := add64_zero_right hDqF hZ (hDqLe10.trans (by norm_num))
          have hStepCnt : ((start + 1 + 1) / 2 : Nat) = (start + 1) / 2 := by omega
          rw [hStepCnt]
          exact ⟨hA.1, by rw [hA.2]; exact hDqB⟩
      refine ih (start + 1) (setB32 vArr start r.1) (rsArr.push r.2.1) (dq.add r.2.2) (by omega)
        (setB32_size_eq vArr _ _ ▸ hVSz) (by rw [Array.size_push, hRSz])
        (fun i hi => by rw [getB32_setB32_ne vArr start i _ (by omega)]; exact hTail i (by omega))
        hNextDq.1 hNextDq.2 (fun i hi => ?_)
      by_cases hLt : i < start
      · rw [getB32_setB32_ne vArr start i _ (by omega)]
        have hP : i < (rsArr.push r.2.1).size := by rw [Array.size_push, hRSz]; omega
        have hG : getB32 (rsArr.push r.2.1) i = getB32 rsArr i := by
          unfold getB32
          rw [dite_eq_left hP, dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
        rw [hG]; exact hPre i hLt
      · have hEq : i = start := by omega
        subst hEq
        rw [getB32_setB32_eq vArr i _ (by omega)]
        have hP : i < (rsArr.push r.2.1).size := by rw [Array.size_push, hRSz]; omega
        have hG : getB32 (rsArr.push r.2.1) i = r.2.1 := by
          unfold getB32; rw [dite_eq_left hP]
          have hEqP := Array.getElem_push_eq (xs := rsArr) (x := r.2.1)
          simpa only [hRSz] using hEqP
        rw [hG, hREq]
        exact ⟨rfl, rfl, hStepB _ _ _⟩
  have h0 : (((0 + 1) / 2 : Nat) : ℚ) = 0 := by norm_num
  exact hRec 16 0 vs (Array.mkEmpty 16) dq0 rfl hVsSz rfl (fun _ _ => rfl) hDq0F
    (by simpa [h0] using hDq0B) (fun _ h => absurd h (Nat.not_lt_zero _))

theorem recLearnMat_zero_dq (w : WireInterface) (td : Binary32)
    (jPrev es vs : Array Binary32)
    (hEs : ∀ idx, IsZero32 (getB32 es idx))
    (dq0 : Binary64) (hDq0F : dq0.Finite) (hDq0B : |numerical64 dq0| ≤ 10) :
    let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) td jPrev es vs dq0).val
    out.2.2.Finite ∧ numerical64 out.2.2 = numerical64 dq0 := by
  have hGen : ∀ (cfg : Acorn.Cslu.Config),
      let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        cfg td jPrev es vs dq0).val
      out.2.2.Finite ∧ numerical64 out.2.2 = numerical64 dq0 := by
    intro cfg
    unfold Acorn.Cslu.recLearnMatCosted foldNatCosted
    have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
        dq.Finite → numerical64 dq = numerical64 dq0 →
        let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) idx =>
          let ji := getB32 jPrev (idx / cfg.sparseFanIn)
          let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
            cfg td ji (getB32 es idx) (getB32 vArr idx)
          CostedWith.op .sparseBackprop (setB32 vArr idx vNew, rsArr.push stp, dq.add dqi)).val
        out.2.2.Finite ∧ numerical64 out.2.2 = numerical64 dq0 := by
      intro rem; induction rem with
      | zero =>
        intro _ _ _ _ hF hEq; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hF, hEq⟩
      | succ rem ih =>
        intro start vArr rsArr dq hF hEq
        unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
        have hDqiZ : IsZero64 (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
            cfg td (getB32 jPrev (start / cfg.sparseFanIn)) (getB32 es start)
            (getB32 vArr start)).2.2 := by
          unfold Acorn.Cslu.slotStepUpdate; dsimp only
          have hPh0 : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
              ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 jPrev (start / cfg.sparseFanIn)))).mul
                (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                  (getB32 es start)))))) :=
            narrow_of_isZero64 (mul64_zero_right
              (Conversion.widen_finite _ (admit32_finite _))
              (widen_of_isZero32 (isZero32_admit32 (hEs start))))
          split
          · exact isZero64_zero
          · exact mul64_zero_left (widen_of_isZero32 hPh0)
              (Conversion.widen_finite _ (admit32_finite _))
        have hAdd := add64_zero_right hF hDqiZ (by rw [hEq]; exact hDq0B.trans (by norm_num))
        exact ih (start + 1) _ _ _ hAdd.1 (hAdd.2.trans hEq)
    exact hRec (cfg.memUnits * cfg.sparseFanIn) 0 vs
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn)) dq0 hDq0F rfl
  exact hGen (Acorn.Cslu.Config.forWire w)

theorem recLearnCore_sc_eq_one (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32)
    (hVBgSz : rec.traces.vBg.size = 16) (hVBvSz : rec.traces.vBv.size = 16)
    (_hVWgSz : rec.traces.vWg.size = 256) (_hVWvSz : rec.traces.vWv.size = 256)
    (hEWgZ : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hEWvZ : ∀ idx, IsZero32 (getB32 rec.traces.eWv idx))
    (_hVWgZ : ∀ idx, IsZero32 (getB32 rec.traces.vWg idx))
    (_hVWvZ : ∀ idx, IsZero32 (getB32 rec.traces.vWv idx))
    (hJPOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    (hJPB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 10)
    (hEBgB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.eBg i).Finite ∧ |numerical32 (getB32 rec.traces.eBg i)| ≤ 1 / 10)
    (hEBvB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 rec.traces.eBv i).Finite ∧ |numerical32 (getB32 rec.traces.eBv i)| ≤ 2)
    (hTdF : td.Finite) (hTdLo : 9 / 10 ≤ |numerical32 td|) (_hTdHi : |numerical32 td| ≤ 10) :
    let cfg := Acorn.Cslu.Config.forWire w
    let bgRes := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val
    let bvRes := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eBv rec.traces.vBv bgRes.2.2).val
    let wgRes := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eWg rec.traces.vWg bvRes.2.2).val
    let wvRes := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
      rec.traces.eWv rec.traces.vWv wgRes.2.2).val
    let eff := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      (wvRes.2.2.div (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))
    Acorn.Cslu.capScale32 eff cfg.etaRec = Binary32.one := by
  dsimp only
  have hBg := recLearnBiasVec_detail w td jPrev rec.traces.eBg rec.traces.vBg hVBgSz
    PortableTrig.zero64 zero64_finite (M := 0) le_rfl (by rw [zero64_val, abs_zero])
    hJPOdd (J := 1 / 10) (E := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hJPB hEBgB (by norm_num)
  set bgRes := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val
  have hBv := recLearnBiasVec_detail w td jPrev rec.traces.eBv rec.traces.vBv hVBvSz
    bgRes.2.2 hBg.2.1 (M := 5 / 1000) (by norm_num)
    (hBg.2.2.1.trans (by norm_num)) hJPOdd (J := 1 / 10) (E := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJPB hEBvB (by norm_num)
  set bvRes := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBv rec.traces.vBv bgRes.2.2).val
  have hBvDqB : |numerical64 bvRes.2.2| ≤ 86 / 1000 := hBv.2.2.1.trans (by norm_num)
  have hWg := recLearnMat_zero_dq w td jPrev rec.traces.eWg rec.traces.vWg hEWgZ
    bvRes.2.2 hBv.2.1 (hBvDqB.trans (by norm_num))
  set wgRes := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eWg rec.traces.vWg bvRes.2.2).val
  have hWv := recLearnMat_zero_dq w td jPrev rec.traces.eWv rec.traces.vWv hEWvZ
    wgRes.2.2 hWg.1 (by rw [hWg.2]; exact hBvDqB.trans (by norm_num))
  set wvRes := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
    (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eWv rec.traces.vWv wgRes.2.2).val
  have hDq4B : |numerical64 wvRes.2.2| ≤ 86 / 1000 := by
    rw [hWv.2, hWg.2]; exact hBvDqB
  have hAdTd : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td = td := admit32_of_finite td hTdF
  rw [hAdTd]
  have hTd64F := Conversion.widen_finite td hTdF
  have hTd64V := numerical_widen_exact td hTdF
  have hTdNe0 : numerical64 (Conversion.widen td) ≠ 0 := by
    rw [hTd64V]; intro h0; rw [h0, abs_zero] at hTdLo; norm_num at hTdLo
  have hDiv := binary64_div_finite_error wvRes.2.2 (Conversion.widen td) hWv.1 hTd64F hTdNe0 (by
    rw [abs_div, hTd64V, div_le_iff₀ (by linarith)]; nlinarith)
  have hDivB : |numerical64 (wvRes.2.2.div (Conversion.widen td))| ≤ 96 / 1000 := by
    have hE := abs_le.mp hDiv.2; rw [hTd64V] at hE
    have hQ : |numerical64 wvRes.2.2 / numerical32 td| ≤ 86 / 900 := by
      rw [abs_div, div_le_iff₀ (by linarith)]; nlinarith
    have hQ' := abs_le.mp hQ
    rw [abs_le]; constructor <;> linarith
  have hNar := narrow_finite_and_error _ hDiv.1 (B := 1) (by norm_num) (by
    have h1 : |numerical64 (wvRes.2.2.div (Conversion.widen td))| ≤ 1 := hDivB.trans (by norm_num)
    exact_mod_cast h1)
  have hUlp : ulp Format.binary32 (numerical64 (wvRes.2.2.div (Conversion.widen td)) : ℝ) ≤
      (2 : ℝ) ^ (-23 : Int) := ulp32_le_m23 (by
    have h1 : |numerical64 (wvRes.2.2.div (Conversion.widen td))| ≤ 1 := hDivB.trans (by norm_num)
    simpa using cast_abs_le_real h1)
  have hEffLe :
      numerical32 (Conversion.narrow (wvRes.2.2.div (Conversion.widen td))) ≤ 97 / 1000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := (abs_le.mp hNar.2).2; have h2 := (abs_le.mp (cast_abs_le_real hDivB)).2
    push_cast at h2; norm_num at hUlp
    linarith [hUlp]
  unfold Acorn.Cslu.capScale32; dsimp only
  rw [admitCsluOp_default, admit32_of_finite _ hNar.1, admit32_of_finite _ hNar.1]
  have hEtaEq : (Acorn.Cslu.Config.forWire w).etaRec = Acorn.Cslu.defaultEtaRec := rfl
  rw [hEtaEq, admit32_of_finite Acorn.Cslu.defaultEtaRec (by decide)]
  have hNotLt : Acorn.Cslu.defaultEtaRec.less
      (Conversion.narrow (wvRes.2.2.div (Conversion.widen td))) = false := by
    rw [numerical32_less _ _ (by decide) hNar.1, defaultEtaRec_val, decide_eq_false_iff_not]
    linarith
  rw [hNotLt]; rfl

end AcornVerif.V2.CsluZeroObs
