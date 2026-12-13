module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.Intent.Frame2Implementation

import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung

def r2a2BiasScalarStep (sigmaR wOld bOld hOld vOld rew qAct qPrev : Binary32) :
    Binary32 × Binary32 × Binary32 × Binary32 × Binary32 :=
  let rewAdm := admit32 rew
  let ar := abs32 rewAdm
  let rn :=
    if ar == .zero then (sigmaR, .zero)
    else
      let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV sigmaR ar
      (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')
  let tdRaw := rn.2.add ((defaultGamma.mul qAct).sub qPrev)
  let td := tdRaw.project ⟨0x43800000⟩
  let g := admit32 ((td.mul Binary32.one).mul hOld)
  let vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vOld (abs32 g)
  let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
  let lin := admit32 (defaultMetaStep.mul u)
  let dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
  let b0 := ((admit32 bOld).add (admit32 dB)).saturate defaultBetaMin r2a2BetaBiasMaxConst
  let a0 := stepSize32 b0
  let (bNew, effA) :=
    if defaultEtaBias.less a0 then
      let sc := admit32 (defaultEtaBias.div a0)
      (((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))).saturate
        defaultBetaMin r2a2BetaBiasMaxConst,
       admit32 (a0.mul sc))
    else (b0, a0)
  let stepB := effA.mul td
  let wNew := (wOld.add stepB).saturate defaultWeightBound.negate defaultWeightBound
  let decay := clampNonneg32 (Binary32.one.sub effA)
  let hNew := ((hOld.mul decay).add stepB).saturate defaultWeightBound.negate defaultWeightBound
  (rn.1, wNew, bNew, hNew, vNew)

theorem admitOp_finite (x : Binary32) : (admitOp defaultR2A2CapOps x).Finite := by
  dsimp only [admitOp, defaultR2A2CapOps, admitWord32]
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    unfold isFiniteBits32 at h
    have hlt := x.bits.toNat_lt
    have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
      change (x.bits.toNat >>> 23) &&& 255 = _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
      unfold Binary32.magnitude; rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 31
    have hNe255 : (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 := by
      intro hEq
      have hU : ((x.bits >>> 23) &&& 0xff) = 0xff := UInt32.toNat_inj.mp (hexp.trans hEq)
      rw [hU] at h; exact Bool.noConfusion h
    unfold Binary32.Finite; rw [hmag]; omega
  · rw [ite_eq_right h]; decide

theorem b32_signedZero_mul (z y : Binary32) (hz : z = .zero ∨ z = ⟨0x80000000⟩) (hy : y.Finite) :
    z.mul y = .zero ∨ z.mul y = ⟨0x80000000⟩ := by
  have hzF : z.Finite := by rcases hz with rfl | rfl <;> decide
  have hzN : numerical32 z = 0 := by rcases hz with rfl | rfl <;> decide
  have hAbs : |numerical32 z * numerical32 y| ≤ 512 := by
    rw [hzN, zero_mul, abs_zero]; norm_num
  have hF := (binary32_rounded_mul z y hzF hy hAbs).1
  have hR := binary32_mul_roundNearestEven z y hzF hy hF
  rw [hzN, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  have hNum0 : numerical32 (z.mul y) = 0 := by simpa using hR
  have hZ : Binary32.zero.Finite := by decide
  have hMag0 : (z.mul y).magnitude = 0 := by
    by_contra hNe
    have hK := le_antisymm
      ((numerical32_order (z.mul y) .zero hF hZ).mp (le_of_eq (hNum0.trans (by decide))))
      ((numerical32_order .zero (z.mul y) hZ hF).mp
        (le_of_eq ((by decide : numerical32 .zero = 0).trans hNum0.symm)))
    rw [Binary32.key_eq_negative] at hK
    cases hN : (z.mul y).negative <;> rw [hN] at hK
    · rw [ite_eq_right Bool.false_ne_true] at hK
      exact hNe (Int.ofNat.inj (hK.trans rfl))
    · rw [ite_eq_left rfl] at hK; change _ = (0 : Int) at hK; omega
  have hMod : (z.mul y).bits.toNat % 2 ^ 31 = 0 := by
    have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    have hA : ((z.mul y).bits &&& 0x7fffffff).toNat = 0 := hMag0
    rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hA; exact hA
  have hLt := (z.mul y).bits.toNat_lt
  have hCases : (z.mul y).bits.toNat = 0 ∨ (z.mul y).bits.toNat = 2 ^ 31 := by omega
  rcases hCases with h0 | h1
  · left; cases hE : z.mul y with
    | mk b => rw [hE] at h0; exact congrArg Binary32.mk (UInt32.toNat_inj.mp h0)
  · right; cases hE : z.mul y with
    | mk b => rw [hE] at h1; exact congrArg Binary32.mk (UInt32.toNat_inj.mp (h1.trans (by decide)))

theorem b32_add_signedZero_num (x z : Binary32) (hx : x.Finite)
    (hxB : |numerical32 x| ≤ 1024) (hz : z = .zero ∨ z = ⟨0x80000000⟩) :
    (x.add z).Finite ∧ numerical32 (x.add z) = numerical32 x := by
  have hzF : z.Finite := by rcases hz with rfl | rfl <;> decide
  have hzN : numerical32 z = 0 := by rcases hz with rfl | rfl <;> decide
  have hAbs : |numerical32 x + numerical32 z| ≤ 8589934592 := by
    rw [hzN, add_zero]; exact hxB.trans (by norm_num)
  have hF := (binary32_rounded_add x z hx hzF hAbs).1
  have hR := binary32_add_roundNearestEven x z hx hzF hF
  rw [hzN, Rat.cast_zero, add_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_injective hR⟩

theorem saturate_weightBound_id (x : Binary32) (hx : x.Finite) (hxB : |numerical32 x| ≤ 512) :
    x.saturate defaultWeightBound.negate defaultWeightBound = x := by
  have hLoF : defaultWeightBound.negate.Finite := by decide
  have hHiF : defaultWeightBound.Finite := by decide
  have hLoN : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hHiN : numerical32 defaultWeightBound = 512 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num
  have hB := abs_le.mp hxB
  have hNLtLo : x.less defaultWeightBound.negate = false := by
    rw [numerical32_less x _ hx hLoF, hLoN]; exact decide_eq_false (not_lt.mpr hB.1)
  have hNGtHi : defaultWeightBound.less x = false := by
    rw [numerical32_less _ x hHiF hx, hHiN]; exact decide_eq_false (not_lt.mpr hB.2)
  have hNotNaN : x.isNaN = false := Binary32.finite_not_nan x hx
  rw [Binary32.saturate_eq_less, hNotNaN, hNLtLo, hNGtHi]; rfl

theorem sparseUnitSteps_zero_wOut (cfg : Config) (td pPre qPre : Binary32) (u : Nat)
    (hTdFin : td.Finite) (hLm : cfg.lambdaV = defaultLambdaV)
    (hOm : cfg.oneMinusLambdaV = defaultOneMinusLambdaV) (hNm : cfg.normMin = defaultNormMin) :
    let spLr := admitOp defaultR2A2CapOps (defaultEtaSparse.div (Binary32.ofUInt64 16))
    sparseUnitSteps defaultR2A2CapOps cfg td .zero pPre qPre spLr .zero u =
      (.zero, .zero, .zero) := by
  intro spLr
  have hBaseZ : td.mul .zero = .zero ∨ td.mul .zero = ⟨0x80000000⟩ :=
    b32_mul_zero_isSignedZero td hTdFin
  have hAdmitSZ : ∀ z : Binary32, (z = .zero ∨ z = ⟨0x80000000⟩) →
      admitOp defaultR2A2CapOps z = .zero ∨ admitOp defaultR2A2CapOps z = ⟨0x80000000⟩ := by
    rintro z (rfl | rfl)
    · left; unfold admitOp defaultR2A2CapOps; decide
    · right; unfold admitOp defaultR2A2CapOps; decide
  have hAbsSZ : ∀ z : Binary32, (z = .zero ∨ z = ⟨0x80000000⟩) → abs32 z = .zero := by
    rintro z (rfl | rfl) <;> decide
  have hSpMul0 : admitOp defaultR2A2CapOps (spLr.mul .zero) = .zero := by
    dsimp only [spLr]; unfold admitOp defaultR2A2CapOps; decide
  have hFinish : ∀ gP gQ : Binary32,
      (gP = .zero ∨ gP = ⟨0x80000000⟩) → (gQ = .zero ∨ gQ = ⟨0x80000000⟩) →
      let ap := abs32 gP; let aq := abs32 gQ
      let gMag := if ap.less aq then aq else ap
      let vSp' := maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV .zero gMag
      let stepP := admitOp defaultR2A2CapOps
        (spLr.mul (maxEmaNorm defaultR2A2CapOps cfg.normMin gP vSp'))
      let stepQ := admitOp defaultR2A2CapOps
        (spLr.mul (maxEmaNorm defaultR2A2CapOps cfg.normMin gQ vSp'))
      (stepP, stepQ, vSp') = (.zero, .zero, .zero) := by
    intro gP gQ hP hQ
    dsimp only
    rw [hAbsSZ gP hP, hAbsSZ gQ hQ, hLm, hOm, hNm]
    have hV : maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
        (if Binary32.zero.less .zero then .zero else .zero) = .zero := by
      unfold maxEmaUpdate admitOp defaultR2A2CapOps; decide
    have hN0 : ∀ g, maxEmaNorm defaultR2A2CapOps defaultNormMin g .zero = .zero := fun g => by
      unfold maxEmaNorm; have hLt : Binary32.zero.less defaultNormMin = true := by decide
      rw [ite_eq_left hLt]
    rw [hV, hN0 gP, hN0 gQ, hSpMul0]
  unfold sparseUnitSteps
  dsimp only
  cases unitKindOf u
  · refine hFinish _ _
      (hAdmitSZ _ (b32_signedZero_mul _ _ (b32_signedZero_mul _ _ hBaseZ (admitOp_finite _))
        (admitOp_finite _)))
      (hAdmitSZ _ (b32_signedZero_mul _ _ (b32_signedZero_mul _ _ hBaseZ (admitOp_finite _))
        (admitOp_finite _)))
  · refine hFinish _ _
      (hAdmitSZ _ (b32_signedZero_mul _ _ (b32_signedZero_mul _ _ hBaseZ (admitOp_finite _))
        (admitOp_finite _)))
      (hAdmitSZ _ (b32_signedZero_mul _ _ (b32_signedZero_mul _ _ hBaseZ (admitOp_finite _))
        (admitOp_finite _)))

theorem updateSparseBankWeights_zero_wNl (w : WireInterface) (cfg : Config)
    (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hTdFin : td.Finite)
    (hObsFin : ∀ i, (getB32 pr.obs i).Finite)
    (hWNl : ∀ i, getB32 oldWNl i = .zero)
    (hValB : ∀ u, getB32 sp.valB u = .zero)
    (hGateB : ∀ u, getB32 sp.gateB u = .zero)
    (hVSp : ∀ u, getB32 sp.vSp u = .zero)
    (hValW : ∀ k, (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hWB : cfg.weightBound = defaultWeightBound)
    (hFan : cfg.fanIn = 16)
    (hEtaSp : cfg.etaSparse = defaultEtaSparse)
    (hLm : cfg.lambdaV = defaultLambdaV)
    (hOm : cfg.oneMinusLambdaV = defaultOneMinusLambdaV)
    (hNm : cfg.normMin = defaultNormMin) :
    let sp' := (updateSparseBankWeightsCosted defaultR2A2CapOps cfg sp oldWNl pr td).val
    (∀ u, getB32 sp'.valB u = .zero) ∧
    (∀ u, getB32 sp'.gateB u = .zero) ∧
    (∀ u, getB32 sp'.vSp u = .zero) ∧
    (∀ k, (getB32 sp'.valW k).Finite ∧ |numerical32 (getB32 sp'.valW k)| ≤ 1 / 4) ∧
    (∀ k, (getB32 sp'.gateW k).Finite ∧ |numerical32 (getB32 sp'.gateW k)| ≤ 1 / 4) ∧
    (∀ k, numerical32 (getB32 sp'.valW k) = numerical32 (getB32 sp.valW k)) ∧
    (∀ k, numerical32 (getB32 sp'.gateW k) = numerical32 (getB32 sp.gateW k)) := by
  have hHalfPres : ∀ (obsDim u kOff rem k : Nat) (row : List Nat) (arr : Array Binary32),
      (∀ j, (getB32 arr j).Finite ∧ |numerical32 (getB32 arr j)| ≤ 1 / 4) →
      let res := (foldFanInHalfRecCosted obsDim u kOff rem k row arr
        (fun a j idx =>
          CostedWith.op .sparseBackprop
            (setB32 a (u * (cfg.fanIn / 2) + j)
              (((getB32 a (u * (cfg.fanIn / 2) + j)).add
                (Binary32.zero.mul (getB32 pr.obs idx))).saturate
                defaultWeightBound.negate defaultWeightBound)))).val.1
      (∀ j, (getB32 res j).Finite ∧ |numerical32 (getB32 res j)| ≤ 1 / 4) ∧
      (∀ j, numerical32 (getB32 res j) = numerical32 (getB32 arr j)) := by
    intro obsDim u kOff rem
    induction rem with
    | zero =>
      intro _ _ arr hA; unfold foldFanInHalfRecCosted; rw [CostedWith.op_val]
      exact ⟨hA, fun _ => rfl⟩
    | succ rem ih =>
      intro k row arr hA
      unfold foldFanInHalfRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      let pos := u * (cfg.fanIn / 2) + k
      have hOld := hA pos
      have hStepPres : ∀ idx,
          (∀ j, (getB32 (setB32 arr pos
              (((getB32 arr pos).add (Binary32.zero.mul (getB32 pr.obs idx))).saturate
                defaultWeightBound.negate defaultWeightBound)) j).Finite ∧
            |numerical32 (getB32 (setB32 arr pos
              (((getB32 arr pos).add (Binary32.zero.mul (getB32 pr.obs idx))).saturate
                defaultWeightBound.negate defaultWeightBound)) j)| ≤ 1 / 4) ∧
          (∀ j, numerical32 (getB32 (setB32 arr pos
              (((getB32 arr pos).add (Binary32.zero.mul (getB32 pr.obs idx))).saturate
                defaultWeightBound.negate defaultWeightBound)) j) =
              numerical32 (getB32 arr j)) := by
        intro idx
        have hSZ := b32_signedZero_mul .zero (getB32 pr.obs idx) (Or.inl rfl) (hObsFin idx)
        have hAdd := b32_add_signedZero_num (getB32 arr pos) _ hOld.1
          (hOld.2.trans (by norm_num)) hSZ
        have hSat : ((getB32 arr pos).add (Binary32.zero.mul (getB32 pr.obs idx))).saturate
            defaultWeightBound.negate defaultWeightBound =
            (getB32 arr pos).add (Binary32.zero.mul (getB32 pr.obs idx)) :=
          saturate_weightBound_id _ hAdd.1 (by rw [hAdd.2]; exact hOld.2.trans (by norm_num))
        refine ⟨fun j => ?_, fun j => ?_⟩
        · by_cases hEq : j = pos
          · subst hEq
            by_cases hLt : pos < arr.size
            · rw [getB32_setB32_eq arr pos _ hLt, hSat, hAdd.2]; exact ⟨hAdd.1, hOld.2⟩
            · unfold setB32; rw [dite_eq_right hLt]; exact hA pos
          · rw [getB32_setB32_ne arr pos j _ hEq]; exact hA j
        · by_cases hEq : j = pos
          · subst hEq
            by_cases hLt : pos < arr.size
            · rw [getB32_setB32_eq arr pos _ hLt, hSat, hAdd.2]
            · unfold setB32; rw [dite_eq_right hLt]
          · rw [getB32_setB32_ne arr pos j _ hEq]
      let prRow := match row with
        | i :: rs => (i, rs)
        | [] => ((u * 17 + (kOff + k) * 5) % max 1 obsDim, [])
      have hP := hStepPres prRow.1
      have hRec := ih (k + 1) prRow.2 _ hP.1
      exact ⟨hRec.1, fun j => (hRec.2 j).trans (hP.2 j)⟩
  have hZeroSat : (Binary32.zero.add Binary32.zero).saturate
      defaultWeightBound.negate defaultWeightBound = .zero := by decide
  have hSetZero : ∀ (arr : Array Binary32) (u : Nat), (∀ i, getB32 arr i = .zero) →
      ∀ i, getB32 (setB32 arr u .zero) i = .zero := by
    intro arr u hZ i
    by_cases hEq : i = u
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i .zero hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hZ i
    · rw [getB32_setB32_ne arr u i .zero hEq]; exact hZ i
  let spLr := admitOp defaultR2A2CapOps (defaultEtaSparse.div (Binary32.ofUInt64 16))
  let rowFn : SparseParams → Nat → List Nat → CostedWith R2A2CapSite SparseParams :=
    fun c k row =>
      let wOut := getB32 oldWNl (pr.action.val * cfg.bankSize + k)
      let (stepP, stepQ, vSp') :=
        sparseUnitSteps defaultR2A2CapOps cfg td wOut (getB32 pr.pPre k) (getB32 pr.qPre k)
          spLr (getB32 c.vSp k) k
      let base := k * (cfg.fanIn / 2)
      let stepHalf (step : Binary32) := fun acc j idx =>
        let wNew := ((getB32 acc (base + j)).add (step.mul (getB32 pr.obs idx))).saturate
          defaultWeightBound.negate defaultWeightBound
        CostedWith.op .sparseBackprop (setB32 acc (base + j) wNew)
      CostedWith.bind
        (foldFanInHalfRecCosted cfg.obsDim k 0 (cfg.fanIn / 2) 0 row c.valW (stepHalf stepP))
        fun (vw1, qRow) =>
          CostedWith.bind
            (foldFanInHalfRecCosted cfg.obsDim k (cfg.fanIn / 2) (cfg.fanIn / 2) 0 qRow c.gateW
              (stepHalf stepQ))
            fun (gw1, _) =>
              let vbNew := ((getB32 c.valB k).add stepP).saturate
                defaultWeightBound.negate defaultWeightBound
              let gbNew := ((getB32 c.gateB k).add stepQ).saturate
                defaultWeightBound.negate defaultWeightBound
              CostedWith.op .sparseBackprop
                { valW := vw1, valB := setB32 c.valB k vbNew,
                  gateW := gw1, gateB := setB32 c.gateB k gbNew,
                  vSp := setB32 c.vSp k vSp' }
  have hRows : ∀ rem u rows (cur : SparseParams),
      (∀ i, getB32 cur.valB i = .zero) →
      (∀ i, getB32 cur.gateB i = .zero) →
      (∀ i, getB32 cur.vSp i = .zero) →
      (∀ k, (getB32 cur.valW k).Finite ∧ |numerical32 (getB32 cur.valW k)| ≤ 1 / 4) →
      (∀ k, (getB32 cur.gateW k).Finite ∧ |numerical32 (getB32 cur.gateW k)| ≤ 1 / 4) →
      let out := (foldRowsRecCosted rem u rows cur rowFn).val
      (∀ i, getB32 out.valB i = .zero) ∧
      (∀ i, getB32 out.gateB i = .zero) ∧
      (∀ i, getB32 out.vSp i = .zero) ∧
      (∀ k, (getB32 out.valW k).Finite ∧ |numerical32 (getB32 out.valW k)| ≤ 1 / 4) ∧
      (∀ k, (getB32 out.gateW k).Finite ∧ |numerical32 (getB32 out.gateW k)| ≤ 1 / 4) ∧
      (∀ k, numerical32 (getB32 out.valW k) = numerical32 (getB32 cur.valW k)) ∧
      (∀ k, numerical32 (getB32 out.gateW k) = numerical32 (getB32 cur.gateW k)) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ cur hVB hGB hVS hVW hGW
      unfold foldRowsRecCosted; rw [CostedWith.op_val]
      exact ⟨hVB, hGB, hVS, hVW, hGW, fun _ => rfl, fun _ => rfl⟩
    | succ rem ih =>
      intro u rows cur hVB hGB hVS hVW hGW
      let rr := match rows with | r :: rs => (r, rs) | [] => ([], [])
      let stepHalf0 : Array Binary32 → Nat → Nat → CostedWith R2A2CapSite (Array Binary32) :=
        fun acc j idx => CostedWith.op .sparseBackprop (setB32 acc (u * (cfg.fanIn / 2) + j)
          (((getB32 acc (u * (cfg.fanIn / 2) + j)).add
            (Binary32.zero.mul (getB32 pr.obs idx))).saturate
            defaultWeightBound.negate defaultWeightBound))
      let vRes := (foldFanInHalfRecCosted cfg.obsDim u 0 (cfg.fanIn / 2) 0 rr.1 cur.valW
        stepHalf0).val
      let gRes := (foldFanInHalfRecCosted cfg.obsDim u (cfg.fanIn / 2) (cfg.fanIn / 2) 0 vRes.2
        cur.gateW stepHalf0).val
      let cur' : SparseParams :=
        { valW := vRes.1, valB := setB32 cur.valB u .zero,
          gateW := gRes.1, gateB := setB32 cur.gateB u .zero,
          vSp := setB32 cur.vSp u .zero }
      have hOneStep : ∀ row : List Nat, (rowFn cur u row).val =
          let vR := (foldFanInHalfRecCosted cfg.obsDim u 0 (cfg.fanIn / 2) 0 row cur.valW
            stepHalf0).val
          let gR := (foldFanInHalfRecCosted cfg.obsDim u (cfg.fanIn / 2) (cfg.fanIn / 2) 0 vR.2
            cur.gateW stepHalf0).val
          { valW := vR.1, valB := setB32 cur.valB u .zero,
            gateW := gR.1, gateB := setB32 cur.gateB u .zero,
            vSp := setB32 cur.vSp u .zero } := fun row => by
        dsimp only [rowFn, stepHalf0]
        rw [hWNl, hVS u, sparseUnitSteps_zero_wOut cfg td (getB32 pr.pPre u) (getB32 pr.qPre u) u
          hTdFin hLm hOm hNm]
        dsimp only
        rw [costedBind_val, costedBind_val, CostedWith.op_val, hVB u, hGB u, hZeroSat]
      have hV := hHalfPres cfg.obsDim u 0 (cfg.fanIn / 2) 0 rr.1 cur.valW hVW
      have hG := hHalfPres cfg.obsDim u (cfg.fanIn / 2) (cfg.fanIn / 2) 0 vRes.2 cur.gateW hGW
      have hRec := ih (u + 1) rr.2 cur' (hSetZero cur.valB u hVB) (hSetZero cur.gateB u hGB)
        (hSetZero cur.vSp u hVS) hV.1 hG.1
      unfold foldRowsRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val, hOneStep]
      exact ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1,
        fun k => (hRec.2.2.2.2.2.1 k).trans (hV.2 k),
        fun k => (hRec.2.2.2.2.2.2 k).trans (hG.2 k)⟩
  unfold updateSparseBankWeightsCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hSpLrEq : admitOp defaultR2A2CapOps (cfg.etaSparse.div
      (Binary32.ofUInt64 (max 1 cfg.fanIn).toUInt64)) = spLr := by
    rw [hEtaSp, hFan]; rfl
  rw [hWB, hSpLrEq]
  exact hRows cfg.bankSize 0 cfg.fanInIndices sp hValB hGateB hVSp hValW hGateW

theorem b32_project_256_finite_bound (x : Binary32) :
    (x.project ⟨0x43800000⟩).Finite ∧ |numerical32 (x.project ⟨0x43800000⟩)| ≤ 256 := by
  let b : Binary32 := ⟨0x43800000⟩
  have hbF : b.Finite := by decide
  have hbnF : b.negate.Finite := by decide
  have hbN : numerical32 b = 256 := by
    dsimp only [b]; change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = 256; norm_num
  have hbnN : numerical32 b.negate = -256 := by
    dsimp only [b]; change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = -256; norm_num
  unfold Binary32.project
  by_cases hNaN : x.isNaN = true
  · rw [ite_eq_left hNaN]
    exact ⟨by decide, by rw [show numerical32 Binary32.zero = 0 by decide, abs_zero]; norm_num⟩
  · rw [ite_eq_right hNaN]
    by_cases hHi : b.less x = true
    · rw [ite_eq_left hHi]; exact ⟨hbF, by rw [hbN]; norm_num⟩
    · rw [ite_eq_right hHi]
      by_cases hLo : x.less b.negate = true
      · rw [ite_eq_left hLo]; exact ⟨hbnF, by rw [hbnN]; norm_num⟩
      · rw [ite_eq_right hLo]
        have hNotNaN : x.isNaN = false := Bool.eq_false_iff.mpr hNaN
        have hHi' : ¬ (b.key < x.key) := by
          rw [Binary32.less_eq_key, Binary32.finite_not_nan b hbF, hNotNaN] at hHi
          simpa only [Bool.not_false, Bool.true_and, decide_eq_true_eq] using hHi
        have hLo' : ¬ (x.key < b.negate.key) := by
          rw [Binary32.less_eq_key, hNotNaN, Binary32.finite_not_nan b.negate hbnF] at hLo
          simpa only [Bool.not_false, Bool.true_and, decide_eq_true_eq] using hLo
        have hBk : b.key = 0x43800000 := by decide
        have hBnk : b.negate.key = -0x43800000 := by decide
        have hxF : x.Finite := by
          rw [hBk] at hHi'; rw [hBnk] at hLo'
          rw [Binary32.key_eq_negative] at hHi' hLo'
          unfold Binary32.Finite
          cases hNeg : x.negative <;> rw [hNeg] at hHi' hLo'
          · simp only [Bool.false_eq_true, ↓reduceIte] at hHi'; omega
          · simp only [↓reduceIte] at hLo'; omega
        refine ⟨hxF, abs_le.mpr ⟨?_, ?_⟩⟩
        · rw [← hbnN]; exact (numerical32_order b.negate x hbnF hxF).mpr (not_lt.mp hLo')
        · rw [← hbN]; exact (numerical32_order x b hxF hbF).mpr (not_lt.mp hHi')

theorem selectActionRaw_legal (w : WireInterface) (cfg : Config)
    (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256) :
    mask.allowed[(selectActionRawCosted defaultR2A2CapOps cfg qVals mask rng).val.1] = true := by
  let n := w.iface.maxActions.word.toNat
  let AllLeg (arr : Array (Fin n)) : Prop :=
    ∀ k (hk : k < arr.size), mask.allowed[arr[k]'hk] = true
  have hPush : ∀ (arr : Array (Fin n)) (a : Fin n),
      AllLeg arr → mask.allowed[a] = true → AllLeg (arr.push a) := by
    intro arr a hA hLeg k hk
    by_cases hK : k < arr.size
    · exact Eq.mp (congrArg (fun x => mask.allowed[x] = true) (Array.getElem_push_lt hK).symm)
        (hA k hK)
    · have hEq : k = arr.size := by rw [Array.size_push] at hk; omega
      subst hEq
      exact Eq.mp (congrArg (fun x => mask.allowed[x] = true) Array.getElem_push_eq.symm) hLeg
  have hFold : ∀ qMax rem i (p : Array (Fin n) × Array (Fin n)),
      AllLeg p.1 → AllLeg p.2 →
      let res := foldNatRec rem i p (fun q j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals j) qMax
              then q.1.push a else q.1
            (t', q.2.push a)
          else q
        else q)
      AllLeg res.1 ∧ AllLeg res.2 := by
    intro qMax rem
    induction rem with
    | zero => intro _ _ ht hl; exact ⟨ht, hl⟩
    | succ rem ih =>
      intro i p ht hl
      unfold foldNatRec; dsimp only
      let next : Array (Fin n) × Array (Fin n) :=
        if h : i < n then
          let a : Fin n := ⟨i, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qMax
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p
      have hNext : AllLeg next.1 ∧ AllLeg next.2 := by
        dsimp only [next]
        by_cases hi : i < n
        · rw [dite_eq_left hi]
          by_cases hLeg : mask.allowed[(⟨i, hi⟩ : Fin n)] = true
          · rw [ite_eq_left hLeg]
            refine ⟨?_, hPush p.2 ⟨i, hi⟩ hl hLeg⟩
            by_cases hTie : selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qMax = true
            · rw [ite_eq_left hTie]; exact hPush p.1 ⟨i, hi⟩ ht hLeg
            · rw [ite_eq_right hTie]; exact ht
          · rw [ite_eq_right hLeg]; exact ⟨ht, hl⟩
        · rw [dite_eq_right hi]; exact ⟨ht, hl⟩
      exact ih (i + 1) next hNext.1 hNext.2
  have hPick : ∀ (arr : Array (Fin n)) (fb : Fin n) (r : Rng.Xoshiro256),
      AllLeg arr → mask.allowed[fb] = true → mask.allowed[(pickFromArray arr fb r).1] = true := by
    intro arr fb r hA hFb
    unfold pickFromArray; dsimp only
    split
    · exact hA _ (Nat.mod_lt _ ‹_›)
    · exact hFb
  unfold selectActionRawCosted
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  simp only [CostedWith.op_val]
  have hFl : mask.allowed[(firstLegalCosted mask).val] = true := by
    have hE := firstLegalCosted_val mask
    simpa only [← hE] using mask.firstLegal_allowed
  let qMax := foldNatRec n 0 (getB32 qVals (firstLegalCosted mask).val.val) (fun best j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if best.less (getB32 qVals j) then getB32 qVals j else best
      else best
    else best)
  have hTL := hFold qMax n 0 (#[], #[])
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ hk => absurd hk (Nat.not_lt_zero _))
  split
  · exact hPick _ _ _ hTL.2 hFl
  · exact hPick _ _ _ hTL.1 hFl

theorem selectActionRaw_congr_qVals_ops (ops : R2A2CapOps) (w : WireInterface) (cfg : Config)
    (q1 q2 : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256)
    (hEq : ∀ a : Fin w.iface.maxActions.word.toNat, getB32 q1 a.val = getB32 q2 a.val) :
    (selectActionRawCosted ops cfg q1 mask rng).val =
      (selectActionRawCosted ops cfg q2 mask rng).val := by
  let n := w.iface.maxActions.word.toNat
  have hMaxEq : ∀ rem i (acc : Binary32), i + rem = n →
      foldNatRec rem i acc (fun best j =>
        if h : j < n then
          if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
            if best.less (getB32 q1 j) then getB32 q1 j else best
          else best
        else best) =
      foldNatRec rem i acc (fun best j =>
        if h : j < n then
          if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
            if best.less (getB32 q2 j) then getB32 q2 j else best
          else best
        else best) := by
    intro rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro i acc hSum; unfold foldNatRec; dsimp only
      have hi : i < n := by omega
      rw [dite_eq_left hi, dite_eq_left hi, hEq ⟨i, hi⟩]
      exact ih (i + 1) _ (by omega)
  have hTieEq : ∀ qMax rem i (acc : Array (Fin n) × Array (Fin n)), i + rem = n →
      foldNatRec rem i acc (fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp ops cfg (getB32 q1 j) qMax
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p) =
      foldNatRec rem i acc (fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp ops cfg (getB32 q2 j) qMax
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p) := by
    intro qMax rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro i acc hSum; unfold foldNatRec; dsimp only
      have hi : i < n := by omega
      rw [dite_eq_left hi, dite_eq_left hi, hEq ⟨i, hi⟩]
      exact ih (i + 1) _ (by omega)
  let qMax1 := foldNatRec n 0 (getB32 q1 (firstLegalCosted mask).val.val) (fun best j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if best.less (getB32 q1 j) then getB32 q1 j else best
      else best
    else best)
  let qMax2 := foldNatRec n 0 (getB32 q2 (firstLegalCosted mask).val.val) (fun best j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if best.less (getB32 q2 j) then getB32 q2 j else best
      else best
    else best)
  have hQM : qMax1 = qMax2 := by
    dsimp only [qMax1, qMax2]
    rw [hEq (firstLegalCosted mask).val]
    exact hMaxEq n 0 _ (Nat.zero_add n)
  let tl1 := foldNatRec n 0 (#[], #[]) (fun p j =>
    if h : j < n then
      let a : Fin n := ⟨j, h⟩
      if mask.allowed[a] = true then
        let t' := if selectTieOp ops cfg (getB32 q1 j) qMax1
          then p.1.push a else p.1
        (t', p.2.push a)
      else p
    else p)
  let tl2 := foldNatRec n 0 (#[], #[]) (fun p j =>
    if h : j < n then
      let a : Fin n := ⟨j, h⟩
      if mask.allowed[a] = true then
        let t' := if selectTieOp ops cfg (getB32 q2 j) qMax2
          then p.1.push a else p.1
        (t', p.2.push a)
      else p
    else p)
  have hTL : tl1 = tl2 := by
    dsimp only [tl1, tl2]
    rw [hQM]
    exact hTieEq qMax2 n 0 (#[], #[]) (Nat.zero_add n)
  unfold selectActionRawCosted
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  simp only [CostedWith.op_val]
  exact congrArg (fun tl : Array (Fin n) × Array (Fin n) =>
    if rng.nextF64.1.less (Conversion.widen (admitOp ops cfg.epsilon)) then
      pickFromArray tl.2 (firstLegalCosted mask).val rng.nextF64.2
    else
      pickFromArray tl.1 (firstLegalCosted mask).val rng.nextF64.2) hTL

theorem selectActionRaw_congr_qVals (w : WireInterface) (cfg : Config)
    (q1 q2 : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256)
    (hEq : ∀ a : Fin w.iface.maxActions.word.toNat, getB32 q1 a.val = getB32 q2 a.val) :
    (selectActionRawCosted defaultR2A2CapOps cfg q1 mask rng).val =
      (selectActionRawCosted defaultR2A2CapOps cfg q2 mask rng).val :=
  selectActionRaw_congr_qVals_ops defaultR2A2CapOps w cfg q1 q2 mask rng hEq

theorem updateBlockBetas_zero_xs (cfg : Config) (block : Block) (count base nTot : Nat)
    (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBound : base + count ≤ nTot)
    (hXs : ∀ i, getB32 xs i = .zero)
    (hBetas : ∀ i, i < nTot → getB32 betas i = r2a2BetaLinInitConst)
    (hVs : ∀ i, getB32 vs i = .zero)
    (hBetaMin : cfg.betaMin = defaultBetaMin)
    (hBetaMax : cfg.betaMaxOf block = r2a2BetaLinMaxConst)
    (hEta : cfg.etaOf block = defaultEtaLin ∨ cfg.etaOf block = defaultEtaNl) :
    let res := (updateBlockBetasCosted defaultR2A2CapOps cfg block count base td xs betas hs vs).val
    (∀ i, i < nTot → getB32 res.1 i = r2a2BetaLinInitConst) ∧
    (∀ i, i < nTot → getB32 res.2.1 i = r2a2BetaLinInitConst) ∧
    res.2.2.1 = Binary32.one ∧
    (∀ i, getB32 res.2.2.2 i = .zero) := by
  have hDbZero : ∀ hi vOld,
      computeDb defaultR2A2CapOps cfg td .zero hi vOld = (vOld, .zero) := fun _ _ => by
    unfold computeDb
    have hAbs : (abs32 Binary32.zero == .zero) = true := by decide
    rw [ite_eq_left hAbs]
  have hUpdBeta : updateBetaOp defaultR2A2CapOps cfg block r2a2BetaLinInitConst .zero =
      r2a2BetaLinInitConst := by
    dsimp only [updateBetaOp, defaultR2A2CapOps, updateBeta32]
    rw [hBetaMin, hBetaMax]; decide
  have hTermZero : admitOp defaultR2A2CapOps
      (Binary32.zero.add (admitOp defaultR2A2CapOps
        ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul
          (Binary32.zero.mul Binary32.zero)))) = .zero := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hSetConst : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, i < nTot → getB32 arr i = r2a2BetaLinInitConst) →
      ∀ i, i < nTot → getB32 (setB32 arr idx r2a2BetaLinInitConst) i = r2a2BetaLinInitConst := by
    intro arr idx hA i hi
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i _ hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i hi
    · rw [getB32_setB32_ne arr idx i _ hEq]; exact hA i hi
  have hSetZero : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, getB32 arr i = .zero) →
      ∀ i, getB32 (setB32 arr idx .zero) i = .zero := by
    intro arr idx hA i
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i .zero hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i
    · rw [getB32_setB32_ne arr idx i .zero hEq]; exact hA i
  have hLoop : ∀ rem i (bArr vArr : Array Binary32), i + rem = count →
      (∀ j, j < nTot → getB32 bArr j = r2a2BetaLinInitConst) →
      (∀ j, getB32 vArr j = .zero) →
      let out := foldNatRec rem i (bArr, Binary32.zero, vArr) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 p.2.2 idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 p.1 idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 p.1 idx bNew, admitOp defaultR2A2CapOps (p.2.1.add term), setB32 p.2.2 idx vNew))
      (∀ j, j < nTot → getB32 out.1 j = r2a2BetaLinInitConst) ∧
      out.2.1 = .zero ∧
      (∀ j, getB32 out.2.2 j = .zero) := by
    intro rem
    induction rem with
    | zero => intro _ bArr vArr _ hB hV; exact ⟨hB, rfl, hV⟩
    | succ rem ih =>
      intro i bArr vArr hSum hB hV
      unfold foldNatRec; dsimp only
      have hIdxLt : base + i < nTot := by omega
      rw [hXs i, hV (base + i), hDbZero, hB (base + i) hIdxLt, hUpdBeta, hTermZero]
      exact ih (i + 1) _ _ (by omega) (hSetConst bArr _ hB) (hSetZero vArr _ hV)
  unfold updateBlockBetasCosted
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  simp only [CostedWith.op_val]
  have hL := hLoop count 0 betas vs (Nat.zero_add count) hBetas hVs
  have hNotLt : (cfg.etaOf block).less
      (foldNatRec count 0 (betas, Binary32.zero, vs) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 p.2.2 idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 p.1 idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 p.1 idx bNew, admitOp defaultR2A2CapOps (p.2.1.add term),
          setB32 p.2.2 idx vNew))).2.1 =
      false := by
    rw [hL.2.1]
    rcases hEta with h | h <;> rw [h] <;> decide
  rw [CostedWith.ite_val, ite_eq_right (by rw [hNotLt]; exact Bool.false_ne_true),
    CostedWith.op_val]
  exact ⟨hL.1, hL.1, rfl, hL.2.2⟩

theorem updateWeightSlice_zero_xs (td : Binary32) (count base nTot : Nat)
    (xs ws betas hs : Array Binary32)
    (hBound : base + count ≤ nTot)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 256)
    (hXs : ∀ i, getB32 xs i = .zero)
    (hWs : ∀ i, getB32 ws i = .zero)
    (hHs : ∀ i, getB32 hs i = .zero)
    (hBetas : ∀ i, i < nTot → getB32 betas i = r2a2BetaLinInitConst) :
    let res := (updateWeightSliceCosted defaultR2A2CapOps
      defaultWeightBound.negate defaultWeightBound td Binary32.one count base xs ws betas hs).val
    (∀ i, getB32 res.1 i = .zero) ∧ (∀ i, getB32 res.2 i = .zero) := by
  have hAiEq : admitOp defaultR2A2CapOps
      ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul Binary32.one) =
      r2a2AlphaLinInitConst := by
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    unfold admitOp defaultR2A2CapOps; decide
  have hAiFin : r2a2AlphaLinInitConst.Finite := by decide
  have hAiNum : numerical32 r2a2AlphaLinInitConst = 1 / 512 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-32 : Int) = 1 / 512; norm_num
  have hAiTdFin : (r2a2AlphaLinInitConst.mul td).Finite := by
    refine (binary32_rounded_mul r2a2AlphaLinInitConst td hAiFin hTdF ?_).1
    rw [hAiNum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 512)]
    linarith
  have hStepSZ : (r2a2AlphaLinInitConst.mul td).mul .zero = .zero ∨
      (r2a2AlphaLinInitConst.mul td).mul .zero = ⟨0x80000000⟩ :=
    b32_mul_zero_isSignedZero _ hAiTdFin
  have hAddZero : Binary32.zero.add ((r2a2AlphaLinInitConst.mul td).mul .zero) = .zero :=
    b32_zero_add_signedZero _ hStepSZ
  have hSatZero : Binary32.zero.saturate defaultWeightBound.negate defaultWeightBound = .zero := by
    decide
  have hDecayOne : clampNonnegOp defaultR2A2CapOps
      (Binary32.one.sub (r2a2AlphaLinInitConst.mul (Binary32.zero.mul Binary32.zero))) =
      Binary32.one := by
    unfold clampNonnegOp admitOp defaultR2A2CapOps; decide
  have hZeroMulOne : Binary32.zero.mul Binary32.one = .zero := by decide
  have hSetZero : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, getB32 arr i = .zero) →
      ∀ i, getB32 (setB32 arr idx .zero) i = .zero := by
    intro arr idx hA i
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i .zero hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i
    · rw [getB32_setB32_ne arr idx i .zero hEq]; exact hA i
  have hLoop : ∀ rem i (wArr hArr : Array Binary32), i + rem = count →
      (∀ j, getB32 wArr j = .zero) → (∀ j, getB32 hArr j = .zero) →
      let out := foldNatRec rem i (wArr, hArr) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let ai := admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps (getB32 betas idx)).mul Binary32.one)
        let step := (ai.mul td).mul xi
        let wNew := ((getB32 p.1 idx).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        let decay := clampNonnegOp defaultR2A2CapOps (Binary32.one.sub (ai.mul (xi.mul xi)))
        let hNew := (((getB32 p.2 idx).mul decay).add step).saturate
          defaultWeightBound.negate defaultWeightBound
        (setB32 p.1 idx wNew, setB32 p.2 idx hNew))
      (∀ j, getB32 out.1 j = .zero) ∧ (∀ j, getB32 out.2 j = .zero) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ hW hH; exact ⟨hW, hH⟩
    | succ rem ih =>
      intro i wArr hArr hSum hW hH
      unfold foldNatRec; dsimp only
      have hIdxLt : base + i < nTot := by omega
      rw [hXs i, hBetas (base + i) hIdxLt, hAiEq, hW (base + i), hH (base + i),
        hDecayOne, hZeroMulOne, hAddZero, hSatZero]
      exact ih (i + 1) _ _ (by omega) (hSetZero wArr _ hW) (hSetZero hArr _ hH)
  unfold updateWeightSliceCosted
  rw [foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  exact hLoop count 0 ws hs (Nat.zero_add count) hWs hHs

structure ZeroObsInv (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w) : Prop where
  cfg_eq : s.cfg = Config.forWire w
  gtAccrual_zero : s.gtAccrual = .zero
  valB_zero : ∀ u, getB32 s.sparse.valB u = .zero
  gateB_zero : ∀ u, getB32 s.sparse.gateB u = .zero
  vSp_zero : ∀ u, getB32 s.sparse.vSp u = .zero
  valW_bound : ∀ k, (getB32 s.sparse.valW k).Finite ∧ |numerical32 (getB32 s.sparse.valW k)| ≤ 1 / 4
  gateW_bound : ∀ k, (getB32 s.sparse.gateW k).Finite ∧
    |numerical32 (getB32 s.sparse.gateW k)| ≤ 1 / 4
  wLin_zero : ∀ i, getB32 s.head.wLin i = .zero
  hLin_zero : ∀ i, getB32 s.head.hLin i = .zero
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaLin_init : ∀ i, i < w.iface.maxActions.word.toNat * 64 →
    getB32 s.head.betaLin i = r2a2BetaLinInitConst
  wNl_zero : ∀ i, getB32 s.head.wNl i = .zero
  hNl_zero : ∀ i, getB32 s.head.hNl i = .zero
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  betaNl_init : ∀ i, i < w.iface.maxActions.word.toNat * 64 →
    getB32 s.head.betaNl i = r2a2BetaLinInitConst
  wBias_size : s.head.wBias.size = w.iface.maxActions.word.toNat
  betaBias_size : s.head.betaBias.size = w.iface.maxActions.word.toNat
  hBias_size : s.head.hBias.size = w.iface.maxActions.word.toNat
  vBias_size : s.head.vBias.size = w.iface.maxActions.word.toNat
  prev_zero : ∀ pr, s.prev = some pr →
    (∀ i, getB32 pr.obs i = .zero) ∧ (∀ u, getB32 pr.feats u = .zero)

theorem r2a2CapInit_zeroObsInv (w : WireInterface) (seed : UInt64) :
    ZeroObsInv w (r2a2CapWireFactory.init w seed) := by
  have hF := r2a2CapInit_fields w seed
  have hSp := r2a2CapInit_sparseWeights_bounds w seed
  refine
    { cfg_eq := hF.1
      gtAccrual_zero := hF.2.2.1
      valB_zero := hF.2.2.2.2.2.1
      gateB_zero := hF.2.2.2.2.2.2.1
      vSp_zero := hF.2.2.2.2.2.2.2.1
      valW_bound := fun k => ⟨(hSp k).1, (hSp k).2.1⟩
      gateW_bound := fun k => ⟨(hSp k).2.2.1, (hSp k).2.2.2⟩
      wLin_zero := hF.2.2.2.2.2.2.2.2.2.2.2.2.1
      hLin_zero := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      vLin_zero := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      betaLin_init := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      wNl_zero := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hNl_zero := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      vNl_zero := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      betaNl_init := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      wBias_size := by rw [r2a2CapWireFactory_init_eq]; exact Array.size_replicate
      betaBias_size := by rw [r2a2CapWireFactory_init_eq]; exact Array.size_replicate
      hBias_size := by rw [r2a2CapWireFactory_init_eq]; exact Array.size_replicate
      vBias_size := by rw [r2a2CapWireFactory_init_eq]; exact Array.size_replicate
      prev_zero := fun _ h => by cases hF.2.2.2.2.1.symm.trans h }

private theorem updateUtilities_preserves_fields (w : WireInterface)
    (state : Acorn.R2A2Cap.AgentState w) (feats : Array Binary32) :
    let st := (updateUtilitiesCosted defaultR2A2CapOps state feats).val
    st.cfg = state.cfg ∧ st.rng = state.rng ∧ st.stepCount = state.stepCount ∧
    st.gtAccrual = state.gtAccrual ∧ st.sigmaR = state.sigmaR ∧
    st.sparse = state.sparse ∧ st.head = state.head ∧ st.prev = state.prev := by
  simp only [updateUtilitiesCosted, costedBind_val, CostedWith.op_val, and_self]

private theorem applyGtReplacement_noReplace (w : WireInterface)
    (state : Acorn.R2A2Cap.AgentState w)
    (hMat : state.stepCount < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero) :
    (applyGtReplacementCosted defaultR2A2CapOps state).val = (state, none) := by
  unfold applyGtReplacementCosted; dsimp only
  have hNotLe : ¬ (state.cfg.maturity ≤ state.stepCount) := Nat.not_le_of_lt hMat
  rw [ite_eq_right hNotLe, hAcc]
  have hAd0 : admitOp defaultR2A2CapOps Binary32.zero = .zero := by
    unfold admitOp defaultR2A2CapOps; decide
  rw [hAd0]
  have hLt1 : Binary32.zero.less Binary32.one = true := by decide
  rw [CostedWith.ite_val, ite_eq_left hLt1, CostedWith.op_val]
  cases state; cases hAcc; rfl

theorem r2a2CapStep_zeroObs_inv (w : WireInterface) (s : Acorn.R2A2Cap.AgentState w)
    (p : PolyPercept w.iface)
    (hInv : ZeroObsInv w s)
    (hStepLt : s.stepCount < 399)
    (hTok : p.obs.tokens = [])
    (hMask : ∀ i : Fin w.iface.maxScalars, p.obs.scalarMask.get i = false) :
    let res := r2a2CapStep w s p
    let act := (selectActionRawCosted defaultR2A2CapOps s.cfg s.head.wBias p.available s.rng).val.1
    let qAct := getB32 s.head.wBias act.val
    res.1 = act ∧
    ZeroObsInv w res.2 ∧
    res.2.rng = Rng.advance 2 s.rng ∧
    res.2.stepCount = s.stepCount + 1 ∧
    (∃ pr', res.2.prev = some pr' ∧ pr'.action = act ∧ pr'.qVal = qAct) ∧
    (s.prev = none → res.2.sigmaR = s.sigmaR ∧ res.2.head = s.head) ∧
    (∀ pr, s.prev = some pr →
      let upd := r2a2BiasScalarStep s.sigmaR (getB32 s.head.wBias pr.action.val)
        (getB32 s.head.betaBias pr.action.val) (getB32 s.head.hBias pr.action.val)
        (getB32 s.head.vBias pr.action.val) p.reward qAct pr.qVal
      res.2.sigmaR = upd.1 ∧
      getB32 res.2.head.wBias pr.action.val = upd.2.1 ∧
      getB32 res.2.head.betaBias pr.action.val = upd.2.2.1 ∧
      getB32 res.2.head.hBias pr.action.val = upd.2.2.2.1 ∧
      getB32 res.2.head.vBias pr.action.val = upd.2.2.2.2 ∧
      (∀ b : Fin w.iface.maxActions.word.toNat, b ≠ pr.action →
        getB32 res.2.head.wBias b.val = getB32 s.head.wBias b.val ∧
        getB32 res.2.head.betaBias b.val = getB32 s.head.betaBias b.val ∧
        getB32 res.2.head.hBias b.val = getB32 s.head.hBias b.val ∧
        getB32 res.2.head.vBias b.val = getB32 s.head.vBias b.val)) := by
  have hObs0 : ∀ i, getB32 (encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val i = .zero :=
    encodeObs_allZero s.cfg p.obs hTok hMask
  have hFwd0 := forwardBank_allZero w s (encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
    hObs0 hInv.valB_zero hInv.gateB_zero (fun k => (hInv.valW_bound k).1)
    (fun k => (hInv.gateW_bound k).1)
  set obs := (encodeObsCosted defaultR2A2CapOps s.cfg p.obs).val
  set fwd := (forwardBankCosted defaultR2A2CapOps s obs).val
  set qVals := (evalQValuesCosted defaultR2A2CapOps s obs fwd.1).val
  have hQEq : ∀ a : Fin w.iface.maxActions.word.toNat,
      getB32 qVals a.val = getB32 s.head.wBias a.val :=
    evalQValues_eq_wBias_of_zero_lin_nl w s obs fwd.1 hInv.wLin_zero hInv.wNl_zero
  have hSelEq : (selectActionRawCosted defaultR2A2CapOps s.cfg qVals p.available s.rng).val =
      (selectActionRawCosted defaultR2A2CapOps s.cfg s.head.wBias p.available s.rng).val :=
    selectActionRaw_congr_qVals w s.cfg qVals s.head.wBias p.available s.rng hQEq
  have hSelLeg : p.available.allowed[(selectActionRawCosted defaultR2A2CapOps s.cfg s.head.wBias
      p.available s.rng).val.1] = true :=
    selectActionRaw_legal w s.cfg s.head.wBias p.available s.rng
  have hRng : (selectActionRawCosted defaultR2A2CapOps s.cfg s.head.wBias p.available s.rng).val.2 =
      Rng.advance 2 s.rng :=
    selectActionRaw_rng w s.cfg s.head.wBias p.available s.rng
  set act := (selectActionRawCosted defaultR2A2CapOps s.cfg s.head.wBias p.available s.rng).val.1
  set rng1 := Rng.advance 2 s.rng
  set qAct := getB32 s.head.wBias act.val
  have hRawAct : (selectActionRawCosted defaultR2A2CapOps s.cfg qVals p.available s.rng).val.1 =
      act := congrArg Prod.fst hSelEq
  have hRng1 : (selectActionRawCosted defaultR2A2CapOps s.cfg qVals p.available s.rng).val.2 =
      rng1 := (congrArg Prod.snd hSelEq).trans hRng
  have hCoreEq : (stepCoreCosted defaultR2A2CapOps w s p.obs p.available
      (admitOp defaultR2A2CapOps p.reward)).val =
      (stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1 fwd.2.1 fwd.2.2 act qAct rng1
        (admitOp defaultR2A2CapOps p.reward)).val := by
    unfold stepCoreCosted
    simp only [costedBind_val]
    have hLegRaw : p.available.allowed[(selectActionRawCosted defaultR2A2CapOps s.cfg qVals
        p.available s.rng).val.1] = true :=
      Eq.mp (congrArg (fun x => p.available.allowed[x] = true) hRawAct.symm) hSelLeg
    rw [CostedWith.ite_val, ite_eq_left hLegRaw, CostedWith.pure_val]
    rw [hRawAct, hRng1, hQEq act]
  have hStepAct : (stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1 fwd.2.1 fwd.2.2 act qAct
      rng1 (admitOp defaultR2A2CapOps p.reward)).val.1 = act := by
    unfold stepCoreUpdateCosted; simp only [costedBind_val, CostedWith.op_val]
  have hStepUnfold : r2a2CapStep w s p =
      (act, { (stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1 fwd.2.1 fwd.2.2 act qAct
        rng1 (admitOp defaultR2A2CapOps p.reward)).val.2 with cfg := s.cfg }) := by
    rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
    have hCongr := congrArg (fun res : Fin w.iface.maxActions.word.toNat ×
        Acorn.R2A2Cap.AgentState w =>
      (if p.available.allowed[res.1] = true then res.1 else p.available.firstLegal,
        { res.2 with cfg := s.cfg })) hCoreEq
    refine hCongr.trans ?_
    have hLegStep : p.available.allowed[(stepCoreUpdateCosted defaultR2A2CapOps w s obs fwd.1
        fwd.2.1 fwd.2.2 act qAct rng1 (admitOp defaultR2A2CapOps p.reward)).val.1] = true :=
      Eq.mp (congrArg (fun x => p.available.allowed[x] = true) hStepAct.symm) hSelLeg
    rw [ite_eq_left hLegStep, hStepAct]
  rw [hStepUnfold]
  dsimp only
  unfold stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  cases hPrev : s.prev with
  | none =>
    simp only [CostedWith.pure_val]
    set s0 : Acorn.R2A2Cap.AgentState w := { s with rng := rng1, prev := none }
    have hU := updateUtilities_preserves_fields w s0 fwd.1
    set st3 := (updateUtilitiesCosted defaultR2A2CapOps s0 fwd.1).val
    have hMat : st3.stepCount + 1 < st3.cfg.maturity := by
      rw [hU.2.2.1, hU.1, show s0.cfg = Config.forWire w from hInv.cfg_eq, cfgForWire_maturity]
      exact Nat.succ_lt_succ hStepLt
    have hGt := applyGtReplacement_noReplace w { st3 with stepCount := st3.stepCount + 1 }
      hMat (hU.2.2.2.1.trans hInv.gtAccrual_zero)
    rw [hGt]
    dsimp only
    refine ⟨trivial, ?_, hU.2.1, by rw [hU.2.2.1], ⟨_, rfl, rfl, rfl⟩,
      fun _ => ⟨hU.2.2.2.2.1, hU.2.2.2.2.2.2.1⟩, fun _ h => by cases h⟩
    exact
      { cfg_eq := hInv.cfg_eq
        gtAccrual_zero := hU.2.2.2.1.trans hInv.gtAccrual_zero
        valB_zero := by rw [hU.2.2.2.2.2.1]; exact hInv.valB_zero
        gateB_zero := by rw [hU.2.2.2.2.2.1]; exact hInv.gateB_zero
        vSp_zero := by rw [hU.2.2.2.2.2.1]; exact hInv.vSp_zero
        valW_bound := by rw [hU.2.2.2.2.2.1]; exact hInv.valW_bound
        gateW_bound := by rw [hU.2.2.2.2.2.1]; exact hInv.gateW_bound
        wLin_zero := by rw [hU.2.2.2.2.2.2.1]; exact hInv.wLin_zero
        hLin_zero := by rw [hU.2.2.2.2.2.2.1]; exact hInv.hLin_zero
        vLin_zero := by rw [hU.2.2.2.2.2.2.1]; exact hInv.vLin_zero
        betaLin_init := by rw [hU.2.2.2.2.2.2.1]; exact hInv.betaLin_init
        wNl_zero := by rw [hU.2.2.2.2.2.2.1]; exact hInv.wNl_zero
        hNl_zero := by rw [hU.2.2.2.2.2.2.1]; exact hInv.hNl_zero
        vNl_zero := by rw [hU.2.2.2.2.2.2.1]; exact hInv.vNl_zero
        betaNl_init := by rw [hU.2.2.2.2.2.2.1]; exact hInv.betaNl_init
        wBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hInv.wBias_size
        betaBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hInv.betaBias_size
        hBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hInv.hBias_size
        vBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hInv.vBias_size
        prev_zero := fun pr' h => by cases h; exact ⟨hObs0, hFwd0.1⟩ }
  | some pr =>
    have hPr0 := hInv.prev_zero pr hPrev
    set rn := applyRewNorm defaultR2A2CapOps s.cfg s.sigmaR (admitOp defaultR2A2CapOps p.reward)
    set s1 : Acorn.R2A2Cap.AgentState w := { s with rng := rng1, sigmaR := rn.1, prev := some pr }
    unfold learnFromPrevCosted
    simp only [costedBind_val, CostedWith.op_val]
    set tdRaw := rn.2.add ((s1.cfg.gamma.mul qAct).sub pr.qVal)
    set td := tdRaw.project ⟨0x43800000⟩
    have hTdFB := b32_project_256_finite_bound tdRaw
    have hS1Cfg : s1.cfg = Config.forWire w := hInv.cfg_eq
    have hRnEq : rn =
        (let rewAdm := admit32 p.reward
         let ar := abs32 rewAdm
         if ar == .zero then (s.sigmaR, .zero)
         else
           let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
             s.sigmaR ar
           (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) := by
      dsimp only [rn]; unfold applyRewNorm
      rw [hInv.cfg_eq]; rfl
    have hLinUpd := updateBlockBetas_zero_xs s1.cfg .linear s1.cfg.obsDim
      (pr.action.val * s1.cfg.obsDim) (w.iface.maxActions.word.toNat * 64) td pr.obs
      s1.head.betaLin s1.head.hLin s1.head.vLin
      (by rw [hS1Cfg]; dsimp only [Config.forWire]; have := pr.action.isLt; nlinarith)
      hPr0.1 hInv.betaLin_init hInv.vLin_zero
      (by rw [hS1Cfg]; rfl)
      (by rw [hS1Cfg]; exact cfgForWire_betaMaxLin w)
      (Or.inl (by rw [hS1Cfg]; rfl))
    have hNlUpd := updateBlockBetas_zero_xs s1.cfg .nonlinear s1.cfg.bankSize
      (pr.action.val * s1.cfg.bankSize) (w.iface.maxActions.word.toNat * 64) td pr.feats
      s1.head.betaNl s1.head.hNl s1.head.vNl
      (by rw [hS1Cfg]; dsimp only [Config.forWire]; have := pr.action.isLt; nlinarith)
      hPr0.2 hInv.betaNl_init hInv.vNl_zero
      (by rw [hS1Cfg]; rfl)
      (by rw [hS1Cfg]; exact cfgForWire_betaMaxNl w)
      (Or.inr (by rw [hS1Cfg]; rfl))
    set upd := (updateHeadBetasCosted defaultR2A2CapOps s1 pr td).val
    have hUpdLin : upd.lin = (updateBlockBetasCosted defaultR2A2CapOps s1.cfg .linear
        s1.cfg.obsDim (pr.action.val * s1.cfg.obsDim) td pr.obs
        s1.head.betaLin s1.head.hLin s1.head.vLin).val := by
      dsimp only [upd]; unfold updateHeadBetasCosted
      simp only [costedBind_val, CostedWith.op_val]
    have hUpdNl : upd.nl = (updateBlockBetasCosted defaultR2A2CapOps s1.cfg .nonlinear
        s1.cfg.bankSize (pr.action.val * s1.cfg.bankSize) td pr.feats
        s1.head.betaNl s1.head.hNl s1.head.vNl).val := by
      dsimp only [upd]; unfold updateHeadBetasCosted
      simp only [costedBind_val, CostedWith.op_val]
    have hWLin := updateWeightSlice_zero_xs td s1.cfg.obsDim (pr.action.val * s1.cfg.obsDim)
      (w.iface.maxActions.word.toNat * 64) pr.obs s1.head.wLin upd.lin.1 s1.head.hLin
      (by rw [hS1Cfg]; dsimp only [Config.forWire]; have := pr.action.isLt; nlinarith)
      hTdFB.1 hTdFB.2 hPr0.1 hInv.wLin_zero hInv.hLin_zero (by rw [hUpdLin]; exact hLinUpd.1)
    have hWNl := updateWeightSlice_zero_xs td s1.cfg.bankSize (pr.action.val * s1.cfg.bankSize)
      (w.iface.maxActions.word.toNat * 64) pr.feats s1.head.wNl upd.nl.1 s1.head.hNl
      (by rw [hS1Cfg]; dsimp only [Config.forWire]; have := pr.action.isLt; nlinarith)
      hTdFB.1 hTdFB.2 hPr0.2 hInv.wNl_zero hInv.hNl_zero (by rw [hUpdNl]; exact hNlUpd.1)
    have hSp := updateSparseBankWeights_zero_wNl w s1.cfg s1.sparse s1.head.wNl pr td
      hTdFB.1 (fun i => by rw [hPr0.1 i]; decide) hInv.wNl_zero
      hInv.valB_zero hInv.gateB_zero hInv.vSp_zero hInv.valW_bound hInv.gateW_bound
      (by rw [hS1Cfg]; rfl) (by rw [hS1Cfg]; rfl) (by rw [hS1Cfg]; rfl)
      (by rw [hS1Cfg]; rfl) (by rw [hS1Cfg]; rfl) (by rw [hS1Cfg]; rfl)
    set hd' := (updateReadoutWeightsCosted defaultR2A2CapOps s1 pr td upd).val
    set sp' := (updateSparseBankWeightsCosted defaultR2A2CapOps s1.cfg s1.sparse s1.head.wNl
      pr td).val
    set st2 : Acorn.R2A2Cap.AgentState w := { s1 with sparse := sp', head := hd' }
    have hU := updateUtilities_preserves_fields w st2 fwd.1
    set st3 := (updateUtilitiesCosted defaultR2A2CapOps st2 fwd.1).val
    have hMat : st3.stepCount + 1 < st3.cfg.maturity := by
      rw [hU.2.2.1, hU.1, show st2.cfg = Config.forWire w from hS1Cfg, cfgForWire_maturity]
      exact Nat.succ_lt_succ hStepLt
    have hGt := applyGtReplacement_noReplace w { st3 with stepCount := st3.stepCount + 1 }
      hMat (hU.2.2.2.1.trans hInv.gtAccrual_zero)
    rw [hGt]
    dsimp only
    have hHdWLin : ∀ i, getB32 hd'.wLin i = .zero := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [show s1.cfg.weightBound = defaultWeightBound from by rw [hS1Cfg]; rfl,
        show upd.lin.2.2.1 = Binary32.one from by rw [hUpdLin]; exact hLinUpd.2.2.1]
      exact hWLin.1
    have hHdHLin : ∀ i, getB32 hd'.hLin i = .zero := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [show s1.cfg.weightBound = defaultWeightBound from by rw [hS1Cfg]; rfl,
        show upd.lin.2.2.1 = Binary32.one from by rw [hUpdLin]; exact hLinUpd.2.2.1]
      exact hWLin.2
    have hHdWNl : ∀ i, getB32 hd'.wNl i = .zero := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [show s1.cfg.weightBound = defaultWeightBound from by rw [hS1Cfg]; rfl,
        show upd.nl.2.2.1 = Binary32.one from by rw [hUpdNl]; exact hNlUpd.2.2.1]
      exact hWNl.1
    have hHdHNl : ∀ i, getB32 hd'.hNl i = .zero := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [show s1.cfg.weightBound = defaultWeightBound from by rw [hS1Cfg]; rfl,
        show upd.nl.2.2.1 = Binary32.one from by rw [hUpdNl]; exact hNlUpd.2.2.1]
      exact hWNl.2
    have hHdBetaLin : ∀ i, i < w.iface.maxActions.word.toNat * 64 →
        getB32 hd'.betaLin i = r2a2BetaLinInitConst := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [hUpdLin]; exact hLinUpd.2.1
    have hHdVLin : ∀ i, getB32 hd'.vLin i = .zero := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [hUpdLin]; exact hLinUpd.2.2.2
    have hHdBetaNl : ∀ i, i < w.iface.maxActions.word.toNat * 64 →
        getB32 hd'.betaNl i = r2a2BetaLinInitConst := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [hUpdNl]; exact hNlUpd.2.1
    have hHdVNl : ∀ i, getB32 hd'.vNl i = .zero := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [hUpdNl]; exact hNlUpd.2.2.2
    have hHdBiasSizes : hd'.wBias.size = w.iface.maxActions.word.toNat ∧
        hd'.betaBias.size = w.iface.maxActions.word.toNat ∧
        hd'.hBias.size = w.iface.maxActions.word.toNat ∧
        hd'.vBias.size = w.iface.maxActions.word.toNat := by
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val, setB32_size]
      exact ⟨hInv.wBias_size, hInv.betaBias_size, hInv.hBias_size, hInv.vBias_size⟩
    have hBiasMatch :
        let bs := r2a2BiasScalarStep s.sigmaR (getB32 s.head.wBias pr.action.val)
          (getB32 s.head.betaBias pr.action.val) (getB32 s.head.hBias pr.action.val)
          (getB32 s.head.vBias pr.action.val) p.reward qAct pr.qVal
        rn.1 = bs.1 ∧
        getB32 hd'.wBias pr.action.val = bs.2.1 ∧
        getB32 hd'.betaBias pr.action.val = bs.2.2.1 ∧
        getB32 hd'.hBias pr.action.val = bs.2.2.2.1 ∧
        getB32 hd'.vBias pr.action.val = bs.2.2.2.2 := by
      dsimp only [hd', upd]
      unfold updateReadoutWeightsCosted updateHeadBetasCosted r2a2BiasScalarStep
      simp only [costedBind_val, CostedWith.op_val]
      rw [getB32_setB32_eq _ _ _ (by rw [hInv.wBias_size]; exact pr.action.isLt),
        getB32_setB32_eq _ _ _ (by rw [hInv.betaBias_size]; exact pr.action.isLt),
        getB32_setB32_eq _ _ _ (by rw [hInv.hBias_size]; exact pr.action.isLt),
        getB32_setB32_eq _ _ _ (by rw [hInv.vBias_size]; exact pr.action.isLt)]
      dsimp only [s1]
      have hTdEq : td = (rn.2.add ((defaultGamma.mul qAct).sub pr.qVal)).project ⟨0x43800000⟩ := by
        dsimp only [td, tdRaw]; rw [hS1Cfg]; rfl
      have hDbEq : ∀ td' hOld vOld, computeDb defaultR2A2CapOps s.cfg td' Binary32.one hOld vOld =
          let g := admit32 ((td'.mul Binary32.one).mul hOld)
          let vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
            vOld (abs32 g)
          let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
          let lin := admit32 (defaultMetaStep.mul u)
          let dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
          (vNew, dB) := by
        intro td' hOld vOld
        unfold computeDb
        have hAbs1 : (abs32 Binary32.one == .zero) = false := by decide
        rw [ite_eq_right (by rw [hAbs1]; exact Bool.false_ne_true), hInv.cfg_eq]; rfl
      have hUbEq : ∀ b dB, updateBetaOp defaultR2A2CapOps s.cfg .bias b dB =
          ((admit32 b).add (admit32 dB)).saturate defaultBetaMin r2a2BetaBiasMaxConst := by
        intro b dB
        unfold updateBetaOp defaultR2A2CapOps updateBeta32
        rw [hInv.cfg_eq]; unfold Config.betaMaxOf Config.forWire; dsimp only
        rw [r2a2_ln_biasMax]
      have hEtaB : s.cfg.etaBias = defaultEtaBias := by rw [hInv.cfg_eq]; rfl
      have hWBEq : s.cfg.weightBound = defaultWeightBound := by rw [hInv.cfg_eq]; rfl
      have hStepSz : ∀ b, stepSizeOp defaultR2A2CapOps b = stepSize32 b := fun _ => rfl
      have hAdEq : ∀ x, admitOp defaultR2A2CapOps x = admit32 x := fun _ => rfl
      have hClampEq : ∀ x, clampNonnegOp defaultR2A2CapOps x = clampNonneg32 x := fun _ => rfl
      rw [hTdEq, hDbEq, hEtaB, hWBEq]
      simp only [hUbEq, hStepSz, hAdEq, hClampEq, ← hRnEq, and_self]
    have hBiasOther : ∀ b : Fin w.iface.maxActions.word.toNat, b ≠ pr.action →
        getB32 hd'.wBias b.val = getB32 s.head.wBias b.val ∧
        getB32 hd'.betaBias b.val = getB32 s.head.betaBias b.val ∧
        getB32 hd'.hBias b.val = getB32 s.head.hBias b.val ∧
        getB32 hd'.vBias b.val = getB32 s.head.vBias b.val := by
      intro b hNe
      have hValNe : b.val ≠ pr.action.val := fun h => hNe (Fin.ext h)
      dsimp only [hd']; unfold updateReadoutWeightsCosted
      simp only [costedBind_val, CostedWith.op_val]
      exact ⟨getB32_setB32_ne _ _ _ _ hValNe, getB32_setB32_ne _ _ _ _ hValNe,
        getB32_setB32_ne _ _ _ _ hValNe, getB32_setB32_ne _ _ _ _ hValNe⟩
    refine ⟨trivial, ?_, hU.2.1, by rw [hU.2.2.1], ⟨_, rfl, rfl, rfl⟩,
      (fun h => by cases h), fun pr0 hEq => ?_⟩
    · exact
        { cfg_eq := hInv.cfg_eq
          gtAccrual_zero := hU.2.2.2.1.trans hInv.gtAccrual_zero
          valB_zero := by rw [hU.2.2.2.2.2.1]; exact hSp.1
          gateB_zero := by rw [hU.2.2.2.2.2.1]; exact hSp.2.1
          vSp_zero := by rw [hU.2.2.2.2.2.1]; exact hSp.2.2.1
          valW_bound := by rw [hU.2.2.2.2.2.1]; exact hSp.2.2.2.1
          gateW_bound := by rw [hU.2.2.2.2.2.1]; exact hSp.2.2.2.2.1
          wLin_zero := by rw [hU.2.2.2.2.2.2.1]; exact hHdWLin
          hLin_zero := by rw [hU.2.2.2.2.2.2.1]; exact hHdHLin
          vLin_zero := by rw [hU.2.2.2.2.2.2.1]; exact hHdVLin
          betaLin_init := by rw [hU.2.2.2.2.2.2.1]; exact hHdBetaLin
          wNl_zero := by rw [hU.2.2.2.2.2.2.1]; exact hHdWNl
          hNl_zero := by rw [hU.2.2.2.2.2.2.1]; exact hHdHNl
          vNl_zero := by rw [hU.2.2.2.2.2.2.1]; exact hHdVNl
          betaNl_init := by rw [hU.2.2.2.2.2.2.1]; exact hHdBetaNl
          wBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hHdBiasSizes.1
          betaBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hHdBiasSizes.2.1
          hBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hHdBiasSizes.2.2.1
          vBias_size := by rw [hU.2.2.2.2.2.2.1]; exact hHdBiasSizes.2.2.2
          prev_zero := fun pr' h => by cases h; exact ⟨hObs0, hFwd0.1⟩ }
    · cases hEq
      rw [hU.2.2.2.2.1, hU.2.2.2.2.2.2.1]
      exact ⟨hBiasMatch.1, hBiasMatch.2.1, hBiasMatch.2.2.1, hBiasMatch.2.2.2.1,
        hBiasMatch.2.2.2.2, hBiasOther⟩

set_option maxRecDepth 16384 in
theorem r2a2BiasScalarStep_pos1 :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      Binary32.one .zero .zero).2.1 = r2a2BiasPos1Const := by decide

set_option maxRecDepth 16384 in
theorem r2a2BiasScalarStep_neg1 :
    (r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      Binary32.one.negate .zero .zero).2.1 = r2a2BiasNeg1Const := by decide

theorem selectTie_r2a2Pos1_sep :
    Binary32.zero.less r2a2BiasPos1Const = true ∧
    r2a2BiasPos1Const.less Binary32.zero = false ∧
    r2a2BiasPos1Const.less r2a2BiasPos1Const = false ∧
    selectTie32 (Config.forWire binaryProbeWireInterface) r2a2BiasPos1Const r2a2BiasPos1Const =
      true ∧
    selectTie32 (Config.forWire binaryProbeWireInterface) .zero r2a2BiasPos1Const = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [selectTie32]; rw [cfgForWire_tieWindow]; decide
  · dsimp only [selectTie32]; rw [cfgForWire_tieWindow]; decide

theorem selectTie_r2a2Neg1_sep :
    r2a2BiasNeg1Const.less Binary32.zero = true ∧
    Binary32.zero.less r2a2BiasNeg1Const = false ∧
    Binary32.zero.less Binary32.zero = false ∧
    selectTie32 (Config.forWire binaryProbeWireInterface) .zero .zero = true ∧
    selectTie32 (Config.forWire binaryProbeWireInterface) r2a2BiasNeg1Const .zero = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [selectTie32]; rw [cfgForWire_tieWindow]; decide
  · dsimp only [selectTie32]; rw [cfgForWire_tieWindow]; decide


end AcornVerif.V2.AgentV2Frame2

namespace AcornVerif.V2.AgentV2Frame2Bridge

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2
open AcornVerif.Intent.Frame2Implementation AcornVerif.Intent.Frame2.Linkage

abbrev probeCfg : AgentConfig := AgentConfig.forWire binaryProbeWireInterface

private theorem q_quarter_pos : (0 : ℚ) < 1 / 4 := div_pos zero_lt_one (by decide : (0 : ℚ) < 4)

private theorem q_quarter_lt_half : (1 / 4 : ℚ) < 1 / 2 :=
  one_div_lt_one_div_of_lt (by decide : (0 : ℚ) < 2) (by decide : (2 : ℚ) < 4)

theorem permuteActionMask_all {n : Word.Count} (π : ActionPerm n.word.toNat) :
    permuteActionMask π (ActionMask.all n) = ActionMask.all n := by
  cases h : permuteActionMask π (ActionMask.all n) with
  | mk allowed _ =>
    have hEq : allowed = (ActionMask.all n).allowed := by
      apply Vector.ext; intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      dsimp only [permuteActionMask] at hGet
      rw [← hGet, Vector.getElem_ofFn]
      exact (Vector.getElem_replicate (π.invFun ⟨i, hi⟩).isLt).trans
        (Vector.getElem_replicate hi).symm
    subst hEq; rfl

theorem binaryProbePercept_empty_obs (p : PolyPercept binaryProbeInterface) :
    p.obs.tokens = [] ∧
      ∀ i : Fin binaryProbeInterface.maxScalars, p.obs.scalarMask.get i = false := by
  rcases p with ⟨⟨toks, hToks, _, _⟩, _, _, _⟩
  exact ⟨List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks),
    fun i => (Nat.not_lt_zero i.val i.isLt).elim⟩

theorem v2WireFactory_polyKernel_equiv_r2a2Cap (w : WireInterface)
    (world : AcornVerif.PolyKernel.PolyWorld w.iface) (seed : UInt64) (s0 : world.State) :
    let agV := wireFactoryPolyAgent v2WireFactory w seed
    let agR := wireFactoryPolyAgent r2a2CapWireFactory w seed
    ∀ t : Nat,
      AcornVerif.PolyKernel.stateAt world agV s0 t =
        AcornVerif.PolyKernel.stateAt world agR s0 t ∧
      Acorn.R2A2Cap.StateEquiv w
        ((AcornVerif.PolyKernel.memoryAt world agV s0 t).r2a2.toState w)
        (AcornVerif.PolyKernel.memoryAt world agR s0 t) ∧
      AcornVerif.PolyKernel.actionAt world agV s0 t =
        AcornVerif.PolyKernel.actionAt world agR s0 t := by
  dsimp only
  let agV := wireFactoryPolyAgent v2WireFactory w seed
  let agR := wireFactoryPolyAgent r2a2CapWireFactory w seed
  have hActV : ∀ m p, agV.act m p = v2WireFactory.step w m p :=
    wireFactoryPolyAgent_act_eq v2WireFactory w seed (v2WireFactory_legal w)
  have hActR : ∀ m p, agR.act m p = r2a2CapWireFactory.step w m p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory w seed (r2a2CapWireFactory_legal w)
  have hPair : ∀ t : Nat,
      AcornVerif.PolyKernel.stateAt world agV s0 t =
        AcornVerif.PolyKernel.stateAt world agR s0 t ∧
      Acorn.R2A2Cap.StateEquiv w
        ((AcornVerif.PolyKernel.memoryAt world agV s0 t).r2a2.toState w)
        (AcornVerif.PolyKernel.memoryAt world agR s0 t) := by
    intro t
    induction t with
    | zero =>
      exact ⟨rfl, v2WireInit_r2a2_equiv w seed⟩
    | succ k ih =>
      obtain ⟨hSt, hEq⟩ := ih
      have hPer : AcornVerif.PolyKernel.perceptAt world agV s0 k =
          AcornVerif.PolyKernel.perceptAt world agR s0 k := by
        unfold AcornVerif.PolyKernel.perceptAt; rw [hSt]
      let p := AcornVerif.PolyKernel.perceptAt world agR s0 k
      let mV := AcornVerif.PolyKernel.memoryAt world agV s0 k
      let mR := AcornVerif.PolyKernel.memoryAt world agR s0 k
      have hStep := v2WireStep_r2a2_equiv w mV mR p hEq
      have hActK : AcornVerif.PolyKernel.actionAt world agV s0 k =
          AcornVerif.PolyKernel.actionAt world agR s0 k := by
        unfold AcornVerif.PolyKernel.actionAt
        rw [hPer, hActV mV p, hActR mR p]
        exact hStep.1
      have hStNext : AcornVerif.PolyKernel.stateAt world agV s0 (k + 1) =
          AcornVerif.PolyKernel.stateAt world agR s0 (k + 1) := by
        change world.step (AcornVerif.PolyKernel.stateAt world agV s0 k)
            (AcornVerif.PolyKernel.actionAt world agV s0 k) =
          world.step (AcornVerif.PolyKernel.stateAt world agR s0 k)
            (AcornVerif.PolyKernel.actionAt world agR s0 k)
        rw [hSt, hActK]
      have hMemNext : Acorn.R2A2Cap.StateEquiv w
          ((AcornVerif.PolyKernel.memoryAt world agV s0 (k + 1)).r2a2.toState w)
          (AcornVerif.PolyKernel.memoryAt world agR s0 (k + 1)) := by
        change Acorn.R2A2Cap.StateEquiv w
          (((agV.act mV (AcornVerif.PolyKernel.perceptAt world agV s0 k)).2).r2a2.toState w)
          ((agR.act mR p).2)
        rw [hPer, hActV mV p, hActR mR p]
        exact hStep.2
      exact ⟨hStNext, hMemNext⟩
  intro t
  obtain ⟨hSt, hEq⟩ := hPair t
  have hPer : AcornVerif.PolyKernel.perceptAt world agV s0 t =
      AcornVerif.PolyKernel.perceptAt world agR s0 t := by
    unfold AcornVerif.PolyKernel.perceptAt; rw [hSt]
  have hActT : AcornVerif.PolyKernel.actionAt world agV s0 t =
      AcornVerif.PolyKernel.actionAt world agR s0 t := by
    unfold AcornVerif.PolyKernel.actionAt
    rw [hPer, hActV, hActR]
    exact (v2WireStep_r2a2_equiv w _ _ _ hEq).1
  exact ⟨hSt, hEq, hActT⟩

theorem v2WireFactory_actionAt_eq_r2a2Cap (w : WireInterface)
    (world : AcornVerif.PolyKernel.PolyWorld w.iface) (seed : UInt64) (s0 : world.State)
    (t : Nat) :
    AcornVerif.PolyKernel.actionAt world (wireFactoryPolyAgent v2WireFactory w seed) s0 t =
      AcornVerif.PolyKernel.actionAt world (wireFactoryPolyAgent r2a2CapWireFactory w seed) s0 t :=
  (v2WireFactory_polyKernel_equiv_r2a2Cap w world seed s0 t).2.2

def v2ValProj (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) : Vector Binary32 2 :=
  let st := m.r2a2.toState binaryProbeWireInterface
  let obs := Acorn.R2A2Cap.encodeObs defaultR2A2CapOps st.cfg p.obs
  let feats := (forwardBankCosted defaultR2A2CapOps st obs).val.1
  let qVals := (evalQValuesCosted defaultR2A2CapOps st obs feats).val
  Vector.ofFn fun a : Fin 2 => getB32 qVals a.val

private theorem r2a2Cap_probe2_bias (seed : UInt64) (hit : Bool) :
    let w := binaryProbeWireInterface
    let r0 := r2a2CapWireFactory.init w seed
    let p0 := binaryProbePercept Binary32.zero
    let step0 := r2a2CapWireFactory.step w r0 p0
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := r2a2CapWireFactory.step w step0.2 p1
    ZeroObsInv w step1.2 ∧
    step1.2.rng = Rng.advance 4 (v2SeedToRng seed) ∧
    step1.2.stepCount = 2 ∧
    getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    getB32 step1.2.head.wBias (otherFin2 step0.1).val = .zero := by
  dsimp only
  let w := binaryProbeWireInterface
  let r0 := r2a2CapWireFactory.init w seed
  let p0 := binaryProbePercept Binary32.zero
  let step0 := r2a2CapWireFactory.step w r0 p0
  let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := r2a2CapWireFactory.step w step0.2 p1
  have hInv0 : ZeroObsInv w r0 := r2a2CapInit_zeroObsInv w seed
  have hF0 := r2a2CapInit_fields w seed
  have h0Empty := binaryProbePercept_empty_obs p0
  have hStep0 := r2a2CapStep_zeroObs_inv w r0 p0 hInv0
    (by rw [hF0.2.1]; decide) h0Empty.1 h0Empty.2
  have hStep0Eq : step0 = r2a2CapStep w r0 p0 := r2a2CapWireFactory_step_eq w r0 p0
  have hInv1 : ZeroObsInv w step0.2 := hStep0Eq.symm ▸ hStep0.2.1
  have hCnt1 : step0.2.stepCount = 1 := by rw [hStep0Eq, hStep0.2.2.2.1, hF0.2.1]
  have hRng1 : step0.2.rng = Rng.advance 2 (v2SeedToRng seed) := by
    rw [hStep0Eq, hStep0.2.2.1, r2a2CapInit_rng]; rfl
  have hSigHead1 : step0.2.sigmaR = r0.sigmaR ∧ step0.2.head = r0.head := by
    rw [hStep0Eq]; exact hStep0.2.2.2.2.2.1 hF0.2.2.2.2.1
  obtain ⟨pr1, hPr1Eq, hPr1Act, hPr1Q⟩ := hStep0.2.2.2.2.1
  have hPr1' : step0.2.prev = some pr1 := by rw [hStep0Eq]; exact hPr1Eq
  have h1Empty := binaryProbePercept_empty_obs p1
  have hStep1 := r2a2CapStep_zeroObs_inv w step0.2 p1 hInv1
    (by rw [hCnt1]; decide) h1Empty.1 h1Empty.2
  have hStep1Eq : step1 = r2a2CapStep w step0.2 p1 := r2a2CapWireFactory_step_eq w step0.2 p1
  have hUpd1 := hStep1.2.2.2.2.2.2 pr1 hPr1'
  have hRng2 : step1.2.rng = Rng.advance 4 (v2SeedToRng seed) := by
    rw [hStep1Eq, hStep1.2.2.1, hRng1, ← Rng.advance_add]
  have hCnt2 : step1.2.stepCount = 2 := by rw [hStep1Eq, hStep1.2.2.2.1, hCnt1]
  have hPrAct : pr1.action = step0.1 :=
    hPr1Act.trans (hStep0.1.symm.trans (congrArg Prod.fst hStep0Eq.symm))
  have hS0Sig : step0.2.sigmaR = .zero := by rw [hSigHead1.1]; exact hF0.2.2.2.1
  have hS0WB : ∀ i, getB32 step0.2.head.wBias i = .zero := fun i => by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 i
  have hS0HB : ∀ i, getB32 step0.2.head.hBias i = .zero := fun i => by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 i
  have hS0VB : ∀ i, getB32 step0.2.head.vBias i = .zero := fun i => by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 i
  have hS0BB : getB32 step0.2.head.betaBias pr1.action.val = r2a2BetaBiasInitConst := by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 pr1.action.val pr1.action.isLt
  have hPrQ0 : pr1.qVal = .zero := by rw [hPr1Q]; exact hF0.2.2.2.2.2.2.2.2.1 _
  have hWBA0 : getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
    rw [← hPrAct, hStep1Eq, hUpd1.2.1, hS0Sig, hS0WB, hS0BB, hS0HB, hS0VB, hS0WB, hPrQ0]
    cases hit
    · dsimp only [p1, binaryProbePercept]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact r2a2BiasScalarStep_neg1
    · dsimp only [p1, binaryProbePercept]
      simp only [↓reduceIte]
      exact r2a2BiasScalarStep_pos1
  have hWBOther : getB32 step1.2.head.wBias (otherFin2 step0.1).val = .zero := by
    have hNe : otherFin2 step0.1 ≠ pr1.action := by rw [hPrAct]; exact otherFin2_ne step0.1
    rw [hStep1Eq, (hUpd1.2.2.2.2.2 (otherFin2 step0.1) hNe).1, hS0WB]
  have hInv2 : ZeroObsInv w step1.2 := by rw [hStep1Eq]; exact hStep1.2.1
  exact ⟨hInv2, hRng2, hCnt2, hWBA0, hWBOther⟩

theorem v2WireFactory_probe2_separated (seed : UInt64) (hit : Bool) :
    let m0 := v2WireFactory.init binaryProbeWireInterface seed
    let p0 := binaryProbePercept Binary32.zero
    let step0 := v2WireFactory.step binaryProbeWireInterface m0 p0
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := v2WireFactory.step binaryProbeWireInterface step0.2 p1
    let vals2 := v2ValProj step1.2 p0
    (vals2.get (otherFin2 step0.1)).Finite ∧
      numerical32 (vals2.get (otherFin2 step0.1)) = 0 ∧
      (vals2.get step0.1).Finite ∧
      |numerical32 (vals2.get step0.1)| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then 1 else -1) * numerical32 (vals2.get step0.1) := by
  dsimp only
  let w := binaryProbeWireInterface
  let m0 := v2WireFactory.init w seed
  let r0 := r2a2CapWireFactory.init w seed
  let p0 := binaryProbePercept Binary32.zero
  let step0 := v2WireFactory.step w m0 p0
  let rStep0 := r2a2CapWireFactory.step w r0 p0
  let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := v2WireFactory.step w step0.2 p1
  let rStep1 := r2a2CapWireFactory.step w rStep0.2 p1
  have hE0 := v2WireStep_r2a2_equiv w m0 r0 p0 (v2WireInit_r2a2_equiv w seed)
  have hE1 := v2WireStep_r2a2_equiv w step0.2 rStep0.2 p1 hE0.2
  have hB := r2a2Cap_probe2_bias seed hit
  dsimp only at hB
  have hHeadEq : (step1.2.r2a2.toState w).head = rStep1.2.head := hE1.2.2.2.2.2.2.2.2.1
  have hValGet : ∀ a : Fin 2, (v2ValProj step1.2 p0).get a =
      getB32 rStep1.2.head.wBias a.val := fun a => by
    unfold v2ValProj; dsimp only
    change (Vector.ofFn (fun a : Fin 2 => _))[a.val]'a.isLt = _
    rw [Vector.getElem_ofFn]
    have hLin : ∀ i, getB32 (step1.2.r2a2.toState w).head.wLin i = .zero := by
      rw [hHeadEq]; exact hB.1.wLin_zero
    have hNl : ∀ i, getB32 (step1.2.r2a2.toState w).head.wNl i = .zero := by
      rw [hHeadEq]; exact hB.1.wNl_zero
    rw [evalQValues_eq_wBias_of_zero_lin_nl w (step1.2.r2a2.toState w) _ _ hLin hNl a, hHeadEq]
  have hOtherEq : (v2ValProj step1.2 p0).get (otherFin2 step0.1) = .zero := by
    rw [hValGet (otherFin2 step0.1), hE0.1]; exact hB.2.2.2.2
  have hA0Eq : (v2ValProj step1.2 p0).get step0.1 =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) := by
    rw [hValGet step0.1, hE0.1]; exact hB.2.2.2.1
  rw [hOtherEq, hA0Eq]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · cases hit <;> decide
  · cases hit
    · have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
      simp only [Bool.false_eq_true, ↓reduceIte, hN]; norm_num
    · have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      simp only [↓reduceIte, hN]; norm_num
  · cases hit
    · have hN : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
      simp only [Bool.false_eq_true, ↓reduceIte, hN]; norm_num
    · have hN : numerical32 r2a2BiasPos1Const = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      simp only [↓reduceIte, hN]; norm_num

theorem v2WireFactory_binaryProbe_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt2 v2SeedToRng seed = false)
    (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    (π.invFun (AcornVerif.PolyKernel.actionAt w
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) (0, false) 2)).val =
      target.val := by
  dsimp only
  let world : AcornVerif.PolyKernel.PolyWorld binaryProbeWireInterface.iface :=
    permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
  have hActLift : AcornVerif.PolyKernel.actionAt world
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) (0, false) 2 =
      AcornVerif.PolyKernel.actionAt world
      (wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed) (0, false) 2 :=
    v2WireFactory_actionAt_eq_r2a2Cap binaryProbeWireInterface world seed (0, false) 2
  refine (congrArg (fun a => (π.invFun a).val) hActLift).trans ?_
  let ag := wireFactoryPolyAgent r2a2CapWireFactory binaryProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p = r2a2CapWireFactory.step binaryProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory binaryProbeWireInterface seed
      (r2a2CapWireFactory_legal binaryProbeWireInterface)
  have hPerPerm : ∀ r,
      permutePolyPercept π (relabelPolyPercept σ (binaryProbePercept r)) =
        binaryProbePercept r := fun r => by
    rw [relabelPolyPercept_binaryProbe]
    unfold permutePolyPercept binaryProbePercept
    dsimp only
    rw [permuteActionMask_all]
  let r0 : ag.Memory := r2a2CapWireFactory.init binaryProbeWireInterface seed
  let p0 : PolyPercept binaryProbeWireInterface.iface := binaryProbePercept Binary32.zero
  have hPer0 : AcornVerif.PolyKernel.perceptAt world ag (0, false) 0 = p0 := by
    unfold AcornVerif.PolyKernel.perceptAt; exact hPerPerm Binary32.zero
  let step0 := r2a2CapWireFactory.step binaryProbeWireInterface r0 p0
  have hAct0 : AcornVerif.PolyKernel.actionAt world ag (0, false) 0 = step0.1 := by
    unfold AcornVerif.PolyKernel.actionAt; rw [hPer0]; exact congrArg Prod.fst (hActEq r0 p0)
  have hMem1 : AcornVerif.PolyKernel.memoryAt world ag (0, false) 1 = step0.2 := by
    change (ag.act r0 (AcornVerif.PolyKernel.perceptAt world ag (0, false) 0)).2 = step0.2
    rw [hPer0]
    exact congrArg Prod.snd (hActEq r0 p0)
  let hit : Bool := decide ((π.invFun step0.1).val = target.val)
  have hSt1 : AcornVerif.PolyKernel.stateAt world ag (0, false) 1 = (1, hit) := by
    change world.step (0, false) (AcornVerif.PolyKernel.actionAt world ag (0, false) 0) = (1, hit)
    rw [hAct0]; rfl
  let p1 : PolyPercept binaryProbeWireInterface.iface :=
    binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  have hPer1 : AcornVerif.PolyKernel.perceptAt world ag (0, false) 1 = p1 := by
    unfold AcornVerif.PolyKernel.perceptAt; rw [hSt1]; exact hPerPerm _
  let step1 := r2a2CapWireFactory.step binaryProbeWireInterface step0.2 p1
  have hMem2 : AcornVerif.PolyKernel.memoryAt world ag (0, false) 2 = step1.2 := by
    change (ag.act (AcornVerif.PolyKernel.memoryAt world ag (0, false) 1)
      (AcornVerif.PolyKernel.perceptAt world ag (0, false) 1)).2 = step1.2
    rw [hMem1, hPer1]
    exact congrArg Prod.snd (hActEq step0.2 p1)
  have hSt2 : AcornVerif.PolyKernel.stateAt world ag (0, false) 2 = (2, false) := by
    change world.step (AcornVerif.PolyKernel.stateAt world ag (0, false) 1)
      (AcornVerif.PolyKernel.actionAt world ag (0, false) 1) = (2, false)
    rw [hSt1]; rfl
  have hPer2 : AcornVerif.PolyKernel.perceptAt world ag (0, false) 2 = p0 := by
    unfold AcornVerif.PolyKernel.perceptAt; rw [hSt2]; exact hPerPerm Binary32.zero
  have hAct2 : AcornVerif.PolyKernel.actionAt world ag (0, false) 2 =
      (r2a2CapWireFactory.step binaryProbeWireInterface step1.2 p0).1 := by
    unfold AcornVerif.PolyKernel.actionAt
    rw [hMem2, hPer2]
    exact congrArg Prod.fst (hActEq step1.2 p0)
  have hB := r2a2Cap_probe2_bias seed hit
  dsimp only at hB
  have h0Empty := binaryProbePercept_empty_obs p0
  have hStep2 := r2a2CapStep_zeroObs_inv binaryProbeWireInterface step1.2 p0 hB.1
    (by rw [hB.2.2.1]; decide) h0Empty.1 h0Empty.2
  have hAct2Sel : AcornVerif.PolyKernel.actionAt world ag (0, false) 2 =
      (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps step1.2.cfg
        step1.2.head.wBias (ActionMask.all binaryProbeInterface.maxActions)
        step1.2.rng).val.1 := by
    rw [hAct2, r2a2CapWireFactory_step_eq, hStep2.1]; rfl
  have hNoExp' : step1.2.rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps step1.2.cfg.epsilon)) = false := by
    rw [hB.2.1, hB.1.cfg_eq, cfgForWire_epsilon]
    have hAdEps : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
      unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
    rw [hAdEps]
    exact hNoExp
  have hCfgEq : step1.2.cfg = Config.forWire binaryProbeWireInterface := hB.1.cfg_eq
  cases hHit : hit with
  | true =>
    have hHitEq : (π.invFun step0.1).val = target.val := of_decide_eq_true hHit
    have hBest : (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps
        step1.2.cfg step1.2.head.wBias (ActionMask.all binaryProbeInterface.maxActions)
        step1.2.rng).val.1 = step0.1 := by
      have hW0 : getB32 step1.2.head.wBias step0.1.val = r2a2BiasPos1Const :=
        hB.2.2.2.1.trans (ite_eq_left hHit)
      have hSep := selectTie_r2a2Pos1_sep
      refine selectActionRaw_picks_unique_argmax binaryProbeWireInterface step1.2.cfg
        step1.2.head.wBias (ActionMask.all binaryProbeInterface.maxActions) step0.1
        step1.2.rng hNoExp' (ActionMask.all_legal step0.1) ?_ ?_ ?_
      · rw [hW0, hCfgEq]; exact hSep.2.2.2.1
      · rw [hW0]; exact hSep.2.2.1
      · intro a _ hNe
        have hAO : a = otherFin2 step0.1 := (fin2_eq_or_eq_other step0.1 a).resolve_left hNe
        rw [hAO, hB.2.2.2.2, hW0, hCfgEq]
        exact ⟨hSep.1, hSep.2.1, hSep.2.2.2.2⟩
    rw [hAct2Sel, hBest]
    exact hHitEq
  | false =>
    have hHitNe : (π.invFun step0.1).val ≠ target.val := of_decide_eq_false hHit
    have hBest : (selectActionRawCosted (w := binaryProbeWireInterface) defaultR2A2CapOps
        step1.2.cfg step1.2.head.wBias (ActionMask.all binaryProbeInterface.maxActions)
        step1.2.rng).val.1 = otherFin2 step0.1 := by
      have hW0 : getB32 step1.2.head.wBias step0.1.val = r2a2BiasNeg1Const :=
        hB.2.2.2.1.trans (ite_eq_right (by rw [hHit]; decide))
      have hSep := selectTie_r2a2Neg1_sep
      refine selectActionRaw_picks_unique_argmax binaryProbeWireInterface step1.2.cfg
        step1.2.head.wBias (ActionMask.all binaryProbeInterface.maxActions)
        (otherFin2 step0.1) step1.2.rng hNoExp' (ActionMask.all_legal _) ?_ ?_ ?_
      · rw [hB.2.2.2.2, hCfgEq]; exact hSep.2.2.2.1
      · rw [hB.2.2.2.2]; exact hSep.2.2.1
      · intro a _ hNe
        have hA0 : a = step0.1 := (fin2_eq_or_eq_other step0.1 a).resolve_right hNe
        rw [hA0, hW0, hB.2.2.2.2, hCfgEq]
        exact ⟨hSep.1, hSep.2.1, hSep.2.2.2.2⟩
    rw [hAct2Sel, hBest]
    have hInvNe : (π.invFun (otherFin2 step0.1)).val ≠ (π.invFun step0.1).val := fun hVal =>
      otherFin2_ne step0.1 (by
        have hF : π.invFun (otherFin2 step0.1) = π.invFun step0.1 := Fin.ext hVal
        have := congrArg π.toFun hF
        exact (π.right_inv (otherFin2 step0.1)).symm.trans (this.trans (π.right_inv step0.1)))
    exact fin2_eq_of_ne_both hInvNe hHitNe

def v2WireFactory_blendedSeam : BlendedMaskedControlSeam v2WireFactory where
  seedToRng := v2SeedToRng
  step_legal m p := v2WireFactory_legal binaryProbeWireInterface m p
  joint_solves_of_not_explores := v2WireFactory_binaryProbe_joint_solves

def v2ProbeStepCosted (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    AgentCosted (PolyAction binaryProbeInterface ×
      Acorn.V2.Agent.WireState binaryProbeWireInterface) := do
  let res ← stepCosted probeCfg m p.obs p.reward p.available p.signals
  CostedWith.pure (res.1, res.2.1)

theorem v2ProbeStepCosted_matches (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    (v2ProbeStepCosted m p).val = v2WireFactory.step binaryProbeWireInterface m p := by
  unfold v2ProbeStepCosted
  rw [CostedWith.bind_val, CostedWith.pure_val]
  have h1 : v2WireFactory.step binaryProbeWireInterface m p =
      v2WireStep binaryProbeWireInterface m p :=
    v2WireFactory_step_eq binaryProbeWireInterface m p
  have h2 := v2WireStep_eq_step binaryProbeWireInterface m p
  have h3 := step_eq_stepCosted_val (AgentConfig.forWire binaryProbeWireInterface) m
    p.obs p.reward p.available p.signals
  exact (congrArg (fun r => (r.1, r.2.1)) h3.symm).trans (h1.trans h2).symm

theorem v2ProbeStepCosted_within (κ : CostsOf AgentSite)
    (m : Acorn.V2.Agent.WireState binaryProbeWireInterface)
    (p : PolyPercept binaryProbeInterface) :
    (v2ProbeStepCosted m p).Within κ (v2StepWork probeCfg κ) := by
  unfold v2ProbeStepCosted
  exact (CostedWith.bind_within_all
    (v2StepCosted_within probeCfg m p.obs p.reward p.available p.signals κ)
    fun _ => CostedWith.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _))

def v2WireProbeEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (stateFormat_boundedExact probeCfg).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (stateFormat_boundedExact probeCfg).bounds.maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat

private theorem v2WireProbe_work_le_env :
    v2StepWork probeCfg (fun _ => 1) ≤
      (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg

theorem v2WireFactory_meets_frame2_det :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryDetView Acorn.V2.Agent.WireState v2WireProbeEnvelope 0 v2WireFactory) :=
  wireFactoryDetView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope 0
    (by dsimp only [v2WireFactory_blendedSeam]; exact v2Seed0_noExplore)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

theorem v2WireFactory_meets_frame2_highProb :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryHighProbView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) :=
  wireFactoryHighProbView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope
    defaultProbeIntentSeedDist q_quarter_pos q_quarter_lt_half
    (by dsimp only [v2WireFactory_blendedSeam]
        rw [← toFrame2SeedDist_failProb, toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_v2_failProb_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

private theorem v2BlendedSeam_seedToRng_eq : v2WireFactory_blendedSeam.seedToRng = v2SeedToRng := by
  dsimp only [v2WireFactory_blendedSeam]

theorem v2WireFactory_meets_frame2_expectedRegret :
    AcornVerif.Intent.Decisions.frame2Deliverable.record.Meets
      (wireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) :=
  wireFactoryExpectedRegretView_meets_of_seam v2WireFactory_blendedSeam v2WireProbeEnvelope
    defaultProbeIntentSeedDist q_quarter_lt_half
    (by rw [v2BlendedSeam_seedToRng_eq, ← toFrame2SeedDist_expect,
          toFrame2SeedDist_defaultProbeIntentSeedDist]
        exact defaultProbeSeedDist_v2_expect_le)
    (stateFormat_boundedExact probeCfg) AgentSite.visit
    v2ProbeStepCosted v2ProbeStepCosted_matches (v2StepWork probeCfg)
    v2ProbeStepCosted_within
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    v2WireProbe_work_le_env le_rfl

end AcornVerif.V2.AgentV2Frame2Bridge
