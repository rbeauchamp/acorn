module

public import AcornVerif.V2.CsluBridgePart1b

import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung

theorem applyParamSlice_step_bound (w : WireInterface) (k : Acorn.Cslu.ParamKind)
    (sc : Binary32) (count : Nat) (th rs : Array Binary32) (maxR maxTh : ℚ)
    (hScF : sc.Finite) (hScLo : 0 ≤ numerical32 sc) (hScHi : numerical32 sc ≤ 1)
    (hMaxR : 0 ≤ maxR) (hMaxRLe : maxR ≤ 1)
    (_hMaxTh : 0 ≤ maxTh) (hMaxThLe : maxTh ≤ 3)
    (hRs : ∀ i, i < count → (getB32 rs i).Finite ∧ |numerical32 (getB32 rs i)| ≤ maxR)
    (hTh : ∀ i, i < count → (getB32 th i).Finite ∧ |numerical32 (getB32 th i)| ≤ maxTh)
    (hThSz : count ≤ th.size) :
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) k sc count th rs).val
    out.size = th.size ∧
    (∀ i, i < count → (getB32 out i).Finite ∧
      |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤ maxR + 1 / 100000 ∧
      (IsZero32 (getB32 rs i) → numerical32 (getB32 out i) = numerical32 (getB32 th i)) ∧
      (IsZero32 (getB32 rs i) → IsZero32 (getB32 th i) → IsZero32 (getB32 out i))) ∧
    (∀ i, count ≤ i → getB32 out i = getB32 th i) := by
  have hAdSc : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc = sc :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite sc hScF
  have hSc64F := Conversion.widen_finite sc hScF
  have hSc64V := numerical_widen_exact sc hScF
  have hLo : numerical32 ((Acorn.Cslu.Config.forWire w).paramLo32 k) ≤ -4 := by
    cases k with
    | gateBias =>
      change numerical32 Acorn.Cslu.defaultBgMin ≤ -4
      rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBgMin_val]; norm_num
    | valBias =>
      change numerical32 Acorn.Cslu.defaultBvBound.negate ≤ -4
      have hN : numerical32 Acorn.Cslu.defaultBvBound.negate = -4 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
      rw [hN]
    | weight =>
      change numerical32 defaultWeightBound.negate ≤ -4
      have hN : numerical32 defaultWeightBound.negate = -512 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
      rw [hN]; norm_num
  have hHi : 4 ≤ numerical32 ((Acorn.Cslu.Config.forWire w).paramHi32 k) := by
    cases k with
    | gateBias =>
      change 4 ≤ numerical32 Acorn.Cslu.defaultBgMax
      rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBgMax_val]
    | valBias =>
      change 4 ≤ numerical32 Acorn.Cslu.defaultBvBound
      rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBvBound_val]
    | weight =>
      change 4 ≤ numerical32 defaultWeightBound
      rw [AcornVerif.Intent.R2A2CapImplementation.Internal.defaultWeightBound_val]; norm_num
  unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted
  rw [hAdSc]
  have hRec : ∀ rem start (arr : Array Binary32), start + rem = count →
      arr.size = th.size →
      (∀ i, start ≤ i → getB32 arr i = getB32 th i) →
      (∀ i, i < start → (getB32 arr i).Finite ∧
        |numerical32 (getB32 arr i) - numerical32 (getB32 th i)| ≤ maxR + 1 / 100000 ∧
        (IsZero32 (getB32 rs i) → numerical32 (getB32 arr i) = numerical32 (getB32 th i)) ∧
        (IsZero32 (getB32 rs i) → IsZero32 (getB32 th i) → IsZero32 (getB32 arr i))) →
      let out := (foldNatRecCosted rem start arr fun arr idx =>
        let r := getB32 rs idx
        let next :=
          if r == .zero then arr
          else
            let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 arr idx))
            let upd := Conversion.narrow (cur.add ((Conversion.widen sc).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
            setB32 arr idx (Acorn.Cslu.defaultCsluOps.clampParam
              (Acorn.Cslu.Config.forWire w) k upd)
        CostedWith.op .sparseBackprop next).val
      out.size = th.size ∧
      (∀ i, i < count → (getB32 out i).Finite ∧
        |numerical32 (getB32 out i) - numerical32 (getB32 th i)| ≤ maxR + 1 / 100000 ∧
        (IsZero32 (getB32 rs i) → numerical32 (getB32 out i) = numerical32 (getB32 th i)) ∧
        (IsZero32 (getB32 rs i) → IsZero32 (getB32 th i) → IsZero32 (getB32 out i))) ∧
      (∀ i, count ≤ i → getB32 out i = getB32 th i) := by
    intro rem; induction rem with
    | zero =>
      intro start arr hSum hSz hTail hDone
      have hEq : start = count := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hDone, hTail⟩
    | succ rem ih =>
      intro start arr hSum hSz hTail hDone
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < count := by omega
      have hStSz : start < arr.size := by omega
      have hCurEq : getB32 arr start = getB32 th start := hTail start le_rfl
      have hCur := hTh start hStLt
      have hR := hRs start hStLt
      by_cases hRZ : (getB32 rs start == .zero) = true
      · rw [ite_eq_left hRZ]
        refine ih (start + 1) arr (by omega) hSz (fun i hi => hTail i (by omega)) fun i hi => ?_
        by_cases hIE : i = start
        · subst hIE; rw [hCurEq]
          exact ⟨hCur.1, by rw [sub_self, abs_zero]; linarith, fun _ => rfl, fun _ h => h⟩
        · exact hDone i (by omega)
      · rw [ite_eq_right hRZ, hCurEq]
        have hAdCur : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 th start) =
            getB32 th start := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hCur.1
        have hAdR : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rs start) =
            getB32 rs start := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hR.1
        rw [hAdCur, hAdR]
        have hCur64F := Conversion.widen_finite _ hCur.1
        have hCur64V := numerical_widen_exact _ hCur.1
        have hR64F := Conversion.widen_finite _ hR.1
        have hR64V := numerical_widen_exact _ hR.1
        have hMulAbs : |numerical64 (Conversion.widen sc) *
            numerical64 (Conversion.widen (getB32 rs start))| ≤ maxR := by
          rw [hSc64V, hR64V, abs_mul, abs_of_nonneg hScLo]
          nlinarith [hR.2, abs_nonneg (numerical32 (getB32 rs start))]
        have hMul := binary64_mul_finite_error _ _ hSc64F hR64F (hMulAbs.trans (by linarith))
        have hMulB : |numerical64 ((Conversion.widen sc).mul
            (Conversion.widen (getB32 rs start)))| ≤ maxR + 1 / 1000000000 := by
          have hE := abs_le.mp hMul.2; have hM := abs_le.mp hMulAbs
          rw [abs_le]; constructor <;> linarith
        have hAddAbs : |numerical64 (Conversion.widen (getB32 th start)) +
            numerical64 ((Conversion.widen sc).mul (Conversion.widen (getB32 rs start)))| ≤ 5 := by
          rw [hCur64V]
          have hT := abs_add_le (numerical32 (getB32 th start))
            (numerical64 ((Conversion.widen sc).mul (Conversion.widen (getB32 rs start))))
          linarith [hCur.2, hMulB]
        have hAdd := binary64_add_finite_error _ _ hCur64F hMul.1 (hAddAbs.trans (by norm_num))
        have hAddDiff : |numerical64 ((Conversion.widen (getB32 th start)).add
            ((Conversion.widen sc).mul (Conversion.widen (getB32 rs start)))) -
            numerical32 (getB32 th start)| ≤ maxR + 1 / 100000000 := by
          have hE := abs_le.mp hAdd.2; rw [hCur64V] at hE; have hM := abs_le.mp hMulB
          rw [abs_le]; constructor <;> linarith
        have hAddB : |numerical64 ((Conversion.widen (getB32 th start)).add
            ((Conversion.widen sc).mul (Conversion.widen (getB32 rs start))))| ≤ 5 := by
          have hT := abs_sub_abs_le_abs_sub
            (numerical64 ((Conversion.widen (getB32 th start)).add
              ((Conversion.widen sc).mul (Conversion.widen (getB32 rs start)))))
            (numerical32 (getB32 th start))
          linarith [hAddDiff, hCur.2]
        have hNar := narrow_finite_err_of_le _ hAdd.1 3 (1 / 1000000) (by decide) (by decide)
          (by norm_num) (hAddB.trans (by norm_num))
        set upd := Conversion.narrow ((Conversion.widen (getB32 th start)).add
          ((Conversion.widen sc).mul (Conversion.widen (getB32 rs start))))
        have hUpdDiff : |numerical32 upd - numerical32 (getB32 th start)| ≤ maxR + 1 / 100000 := by
          have hNE := abs_le.mp hNar.2
          have hAD := abs_le.mp hAddDiff
          rw [abs_le]; constructor <;> linarith [hNE.1, hNE.2, hAD.1, hAD.2]
        have hClamp := AcornVerif.Intent.CsluImplementation.clampParam32_exact w k upd
        set cl := Acorn.Cslu.defaultCsluOps.clampParam (Acorn.Cslu.Config.forWire w) k upd
        have hClDiff : |numerical32 cl - numerical32 (getB32 th start)| ≤ maxR + 1 / 100000 := by
          have hT := abs_le.mp hCur.2
          by_cases hLtLo :
              numerical32 upd < numerical32 ((Acorn.Cslu.Config.forWire w).paramLo32 k)
          · rw [show cl = (Acorn.Cslu.Config.forWire w).paramLo32 k from
              hClamp.2.2.2.1 hNar.1 hLtLo]
            have hU := abs_le.mp hUpdDiff; rw [abs_le]; constructor <;> linarith
          · push Not at hLtLo
            by_cases hGtHi :
                numerical32 ((Acorn.Cslu.Config.forWire w).paramHi32 k) < numerical32 upd
            · rw [show cl = (Acorn.Cslu.Config.forWire w).paramHi32 k from
                hClamp.2.2.2.2.1 hNar.1 hGtHi]
              have hU := abs_le.mp hUpdDiff; rw [abs_le]; constructor <;> linarith
            · push Not at hGtHi
              rw [show cl = upd from hClamp.2.2.2.2.2 hNar.1 hLtLo hGtHi]
              exact hUpdDiff
        have hClZero : IsZero32 (getB32 rs start) →
            numerical32 cl = numerical32 (getB32 th start) := by
          intro hR0
          have hM0 := mul64_zero_right hSc64F (widen_of_isZero32 hR0)
          have hA0 := add64_zero_right hCur64F hM0 (by rw [hCur64V]; linarith [hCur.2])
          have hNR := narrow_roundNearestEven _ hA0.1 hNar.1
          rw [hA0.2, hCur64V, roundNearestEven_exact32 _ hCur.1] at hNR
          have hUpdNum : numerical32 upd = numerical32 (getB32 th start) := Rat.cast_injective hNR
          have hT := abs_le.mp hCur.2
          have hEq := hClamp.2.2.2.2.2 hNar.1 (by rw [hUpdNum]; linarith)
            (by rw [hUpdNum]; linarith)
          rw [show cl = upd from hEq, hUpdNum]
        refine ih (start + 1) (setB32 arr start cl) (by omega)
          (setB32_size_eq arr start cl ▸ hSz)
          (fun i hi => by
            rw [getB32_setB32_ne arr start i cl (by omega)]; exact hTail i (by omega))
          fun i hi => ?_
        by_cases hIE : i = start
        · subst hIE
          rw [getB32_setB32_eq arr i cl hStSz]
          exact ⟨hClamp.1, hClDiff, hClZero, fun hR0 hT0 => ⟨hClamp.1, (hClZero hR0).trans hT0.2⟩⟩
        · rw [getB32_setB32_ne arr start i cl hIE]; exact hDone i (by omega)
  exact hRec count 0 th (Nat.zero_add count) rfl (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))

theorem applyParamSlice_zero_rs (w : WireInterface) (k : Acorn.Cslu.ParamKind)
    (sc : Binary32) (count : Nat) (th rs : Array Binary32)
    (hScF : sc.Finite) (hRs : ∀ i, i < count → IsZero32 (getB32 rs i))
    (hTh : ∀ i, i < count → IsZero32 (getB32 th i)) (hThSz : count ≤ th.size) :
    let out := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) k sc count th rs).val
    out.size = th.size ∧ (∀ i, i < count → IsZero32 (getB32 out i)) ∧
      (∀ i, count ≤ i → getB32 out i = getB32 th i) := by
  have hAdSc : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc = sc :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite sc hScF
  have hSc64F := Conversion.widen_finite sc hScF
  unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted
  rw [hAdSc]
  have hRec : ∀ rem start (arr : Array Binary32), start + rem = count → arr.size = th.size →
      (∀ i, start ≤ i → getB32 arr i = getB32 th i) →
      (∀ i, i < start → IsZero32 (getB32 arr i)) →
      let out := (foldNatRecCosted rem start arr fun arr idx =>
        let r := getB32 rs idx
        let next :=
          if r == .zero then arr
          else
            let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 arr idx))
            let upd := Conversion.narrow (cur.add ((Conversion.widen sc).mul
              (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
            setB32 arr idx (Acorn.Cslu.defaultCsluOps.clampParam
              (Acorn.Cslu.Config.forWire w) k upd)
        CostedWith.op .sparseBackprop next).val
      out.size = th.size ∧ (∀ i, i < count → IsZero32 (getB32 out i)) ∧
        (∀ i, count ≤ i → getB32 out i = getB32 th i) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum hSz hTail hDone
      have hEq : start = count := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSz, hDone, hTail⟩
    | succ rem ih =>
      intro start arr hSum hSz hTail hDone
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hCurEq : getB32 arr start = getB32 th start := hTail start le_rfl
      by_cases hRZ : (getB32 rs start == .zero) = true
      · rw [ite_eq_left hRZ]
        refine ih (start + 1) arr (by omega) hSz (fun i hi => hTail i (by omega)) fun i hi => ?_
        by_cases hE : i = start
        · subst hE; rw [hCurEq]; exact hTh i (by omega)
        · exact hDone i (by omega)
      · rw [ite_eq_right hRZ, hCurEq]
        have hC0 := widen_of_isZero32 (isZero32_admit32 (hTh start (by omega)))
        have hR0 := widen_of_isZero32 (isZero32_admit32 (hRs start (by omega)))
        have hM0 := mul64_zero_right hSc64F hR0
        have hA0 := add64_zero_right hC0.1 hM0 (by rw [hC0.2, abs_zero]; norm_num)
        set upd64 := (Conversion.widen (admit32 (getB32 th start))).add
          ((Conversion.widen sc).mul (Conversion.widen (admit32 (getB32 rs start))))
        have hUpd0 : IsZero32 (Conversion.narrow upd64) := by
          have hN := narrow_of_isZero64 ⟨hA0.1, hA0.2.trans hC0.2⟩
          have hNF := (narrow_finite_err_of_le upd64 hA0.1 0 1 (by decide) (by decide)
            (by norm_num) (by rw [hA0.2, hC0.2, abs_zero]; norm_num)).1
          rwa [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNF] at hN
        have hCl0 := clampParam32_isZero w k hUpd0
        set cl0 := Acorn.Cslu.defaultCsluOps.clampParam (Acorn.Cslu.Config.forWire w) k
          (Conversion.narrow upd64)
        refine ih (start + 1) (setB32 arr start cl0) (by omega)
          (setB32_size_eq arr start cl0 ▸ hSz)
          (fun i hi => by
            rw [getB32_setB32_ne arr start i cl0 (by omega)]; exact hTail i (by omega))
          fun i hi => ?_
        by_cases hE : i = start
        · subst hE; rw [getB32_setB32_eq arr i cl0 (by omega)]; exact hCl0
        · rw [getB32_setB32_ne arr start i cl0 hE]; exact hDone i (by omega)
  exact hRec count 0 th (Nat.zero_add count) rfl (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))

private theorem slotNormStep32_zero_of_vZero (w : WireInterface) {gp : Binary32}
    (hgp : IsZero32 gp) :
    IsZero32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp .zero) := by
  have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
  have hAr : (Acorn.Cslu.Config.forWire w).alphaRec = Acorn.Cslu.defaultAlphaRec := rfl
  unfold Acorn.Cslu.slotNormStep32; dsimp only; rw [hEps, hAr]
  rcases isZero32_cases hgp with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem slotStepUpdate_zero_of_isZero (w : WireInterface) (td ji eVal vOld : Binary32)
    (hZero : IsZero32 ji ∨ IsZero32 eVal) (hv0 : IsZero32 vOld) :
    let out := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
      td ji eVal vOld
    IsZero32 out.1 ∧ IsZero32 out.2.1 := by
  unfold Acorn.Cslu.slotStepUpdate; dsimp only
  set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
    ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ji)).mul
      (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps eVal))))
  have hPh : IsZero32 ph := by
    have hM : IsZero64 ((Conversion.widen (admit32 ji)).mul (Conversion.widen (admit32 eVal))) := by
      rcases hZero with hJ | hE
      · exact mul64_zero_left (widen_of_isZero32 (isZero32_admit32 hJ))
          (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
      · exact mul64_zero_right
          (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
          (widen_of_isZero32 (isZero32_admit32 hE))
    exact narrow_of_isZero64 hM
  split
  · exact ⟨hv0, isZero32_zero⟩
  · set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
        (Conversion.widen ph)))
    have hGp : IsZero32 gp :=
      narrow_of_isZero64 (mul64_zero_right
        (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
        (widen_of_isZero32 hPh))
    have hAg : abs32 gp = .zero := abs32_of_isZero32 hGp
    have hVNew : Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
        (Acorn.Cslu.Config.forWire w) vOld (abs32 gp)) = .zero := by
      rw [hAg]
      change Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
        (Acorn.Cslu.Config.forWire w) vOld .zero) = .zero
      have hLv : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
      have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = Acorn.Cslu.defaultEpsSlot := rfl
      unfold Acorn.Cslu.slotScaleUpdate32; dsimp only; rw [hLv, hEps]
      rcases isZero32_cases hv0 with rfl | rfl <;> decide
    rw [hVNew]
    exact ⟨isZero32_zero, slotNormStep32_zero_of_vZero w hGp⟩

structure CsluZeroObsInv (w : WireInterface) (s : Acorn.Cslu.CsluState w) : Prop where
  cfg_eq : s.cfg = Acorn.Cslu.Config.forWire w
  gtP0_zero : s.gtAccrualP0 = .zero
  gtP1_zero : s.gtAccrualP1 = .zero
  valB_zero : ∀ u, IsZero32 (getB32 s.sparse.valB u)
  gateB_zero : ∀ u, IsZero32 (getB32 s.sparse.gateB u)
  vSp_zero : ∀ u, IsZero32 (getB32 s.sparse.vSp u)
  wLin_zero : ∀ i, IsZero32 (getB32 s.head.wLin i)
  wNl_pool0_zero : ∀ a u, u < 32 → IsZero32 (getB32 s.head.wNl (a * 64 + u))
  wNl_finite : ∀ i, (getB32 s.head.wNl i).Finite
  wNl_bound : ∀ i, |numerical32 (getB32 s.head.wNl i)| ≤ 512
  wBias_size : s.head.wBias.size = w.iface.maxActions.word.toNat
  betaBias_size : s.head.betaBias.size = w.iface.maxActions.word.toNat
  hBias_size : s.head.hBias.size = w.iface.maxActions.word.toNat
  vBias_size : s.head.vBias.size = w.iface.maxActions.word.toNat
  betaLin_size : s.head.betaLin.size = w.iface.maxActions.word.toNat * 64
  betaNl_size : s.head.betaNl.size = w.iface.maxActions.word.toNat * 64
  betaMem_size : s.memHead.betaMem.size = w.iface.maxActions.word.toNat * 16
  wMem_size : s.memHead.wMem.size = w.iface.maxActions.word.toNat * 16
  wMem_finite : ∀ i, (getB32 s.memHead.wMem i).Finite
  wMem_bound : ∀ i, |numerical32 (getB32 s.memHead.wMem i)| ≤ 512
  gateWMem_finite : ∀ i, (getB32 s.cross.gateWMem i).Finite
  gateWMem_even_zero : ∀ pu i, i < 16 → i % 2 = 0 →
    IsZero32 (getB32 s.cross.gateWMem (pu * 16 + i))
  wMem_odd_zero : ∀ a i, i < 16 → i % 2 = 1 →
    IsZero32 (getB32 s.memHead.wMem (a * 16 + i))
  bv_size : s.mem.params.bv.size = 16
  bg_size : s.mem.params.bg.size = 16
  wg_size : s.mem.params.wg.size = 256
  wv_size : s.mem.params.wv.size = 256
  vBg_size : s.mem.traces.vBg.size = 16
  vBv_size : s.mem.traces.vBv.size = 16
  vWg_size : s.mem.traces.vWg.size = 256
  vWv_size : s.mem.traces.vWv.size = 256
  bv_odd_zero : ∀ i, i % 2 = 1 → IsZero32 (getB32 s.mem.params.bv i)
  hCur_odd_zero : ∀ i, i % 2 = 1 → IsZero32 (getB32 s.mem.dyn.hCur i)
  hCur_finite : ∀ i, (getB32 s.mem.dyn.hCur i).Finite
  vBg_odd_zero : ∀ i, i % 2 = 1 → IsZero32 (getB32 s.mem.traces.vBg i)
  vBv_odd_zero : ∀ i, i % 2 = 1 → IsZero32 (getB32 s.mem.traces.vBv i)
  vWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.vWg idx)
  vWv_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.vWv idx)
  eWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.eWg idx)
  eWv_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.eWv idx)
  wg_zero : ∀ idx, IsZero32 (getB32 s.mem.params.wg idx)
  wv_zero : ∀ idx, IsZero32 (getB32 s.mem.params.wv idx)
  prev_inv : ∀ pr, s.prev = some pr →
    (∀ i, IsZero32 (getB32 pr.base.obs i)) ∧
    (∀ u, IsZero32 (getB32 pr.base.feats u)) ∧
    (∀ u, IsZero32 (getB32 pr.base.pPre u)) ∧
    (∀ u, IsZero32 (getB32 pr.base.qPre u)) ∧
    (∀ i, (getB32 pr.prevH i).Finite) ∧
    (∀ i, i % 2 = 1 → IsZero32 (getB32 pr.prevH i))

theorem recLearnCoreCosted_val (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32) :
    (Acorn.Cslu.recLearnCoreCosted ops cfg rec jPrev td).val =
      let h := cfg.memUnits
      let kIn := cfg.sparseFanIn
      let tr := rec.traces
      let bgRes := (Acorn.Cslu.recLearnBiasVecCosted ops cfg td jPrev tr.eBg tr.vBg
        PortableTrig.zero64).val
      let bvRes := (Acorn.Cslu.recLearnBiasVecCosted ops cfg td jPrev tr.eBv tr.vBv
        bgRes.2.2).val
      let wgRes := (Acorn.Cslu.recLearnMatCosted ops cfg td jPrev tr.eWg tr.vWg
        bvRes.2.2).val
      let wvRes := (Acorn.Cslu.recLearnMatCosted ops cfg td jPrev tr.eWv tr.vWv
        wgRes.2.2).val
      let eff := Acorn.Cslu.admitCsluOp ops (Conversion.narrow
        (wvRes.2.2.div (Conversion.widen (Acorn.Cslu.admitCsluOp ops td))))
      let sc := ops.capScale eff cfg.etaRec
      let p := rec.params
      let bg' := (Acorn.Cslu.applyParamSliceCosted ops cfg .gateBias sc h p.bg bgRes.2.1).val
      let bv' := (Acorn.Cslu.applyParamSliceCosted ops cfg .valBias sc h p.bv bvRes.2.1).val
      let wg1 := (Acorn.Cslu.applyParamSliceCosted ops cfg .weight sc (h * kIn) p.wg
        wgRes.2.1).val
      let wv1 := (Acorn.Cslu.applyParamSliceCosted ops cfg .weight sc (h * kIn) p.wv
        wvRes.2.1).val
      let wg2 := (Acorn.Cslu.l2ProjectMatrixCosted ops h kIn cfg.gateL2Max wg1).val
      let wv2 := (Acorn.Cslu.l2ProjectMatrixCosted ops h kIn cfg.valL2Max wv1).val
      { rec with
        params := { bg := bg', bv := bv', wg := wg2, wv := wv2 }
        traces := { tr with vBg := bgRes.1, vBv := bvRes.1, vWg := wgRes.1, vWv := wvRes.1 } } := by
  unfold Acorn.Cslu.recLearnCoreCosted
  simp only [costedBind_val, CostedWith.op_val]

end AcornVerif.V2.CsluBridge
