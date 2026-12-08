module

public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Sarsa

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2SensitivityFloat
open AcornVerif.V2.AgentV2PerceivingFrame2Control
open AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots
open Float.Model (Format)

structure SarsaInv (latZero : Bool) (Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel : ℚ)
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩) : Prop where
  latSlots : ∀ a : Fin 2, ∀ j : Fin 16,
    if latZero then ZeroSlot ((st.heads.get a).slots.get ⟨j.val, by omega⟩)
    else BoundedSlot Wl Zl Hl Pl βLo βHi ALo AHi
      ((st.heads.get a).slots.get ⟨j.val, by omega⟩)
  biasSlot : ∀ a : Fin 2,
    BoundedSlot Wb Zb Hb Pb βLo βHi ALo AHi ((st.heads.get a).slots.get ⟨16, by decide⟩)
  vOldBound : |numerical32 st.vOld.value| ≤ VOld
  vDeltaBound : |numerical32 st.vDelta.value| ≤ VDel

private theorem sarsa_initial_slot_eq (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) (a : Fin maxActions.word.toNat) (i : Fin dim) :
    (((RealSwiftSarsaState.initial cfg dim maxActions).heads.get a).slots.get i) =
      Slot.initial cfg.td := by
  have h1 : ((RealSwiftSarsaState.initial cfg dim maxActions).heads.get a) =
      RealSwiftTdState.initial cfg.td dim := Vector.getElem_replicate a.isLt
  rw [h1]; exact Vector.getElem_replicate i.isLt

private theorem b64_mul_nonneg {a b : Binary64} (ha : a.Finite) (hb : b.Finite)
    (hab : (a.mul b).Finite) (hProd : 0 ≤ numerical64 a * numerical64 b) :
    0 ≤ numerical64 (a.mul b) := by
  have hR := binary64_mul_roundNearestEven a b ha hb hab
  exact Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary64]
    exact roundNearestEven_mono Format.binary64 (by
      rw [← Rat.cast_mul]; exact (Rat.cast_nonneg (K := ℝ)).mpr hProd))

private theorem widen_mul_bound {a b : Binary32} {A B M : ℚ}
    (ha : a.Finite) (hb : b.Finite)
    (hA : |numerical32 a| ≤ A) (hB : |numerical32 b| ≤ B)
    (hANN : 0 ≤ A) (hAB : A * B ≤ M) (hM : M ≤ 100) :
    ((Conversion.widen a).mul (Conversion.widen b)).Finite ∧
    |numerical64 ((Conversion.widen a).mul (Conversion.widen b))| ≤ M + 1 / 10000000 := by
  have hP : |numerical64 (Conversion.widen a) * numerical64 (Conversion.widen b)| ≤ M := by
    rw [numerical_widen_exact a ha, numerical_widen_exact b hb, abs_mul]
    exact le_trans (mul_le_mul hA hB (abs_nonneg _) hANN) hAB
  have hM' := binary64_mul_finite_error _ _ (Conversion.widen_finite a ha)
    (Conversion.widen_finite b hb) (le_trans hP (le_trans hM (by decide +kernel)))
  exact ⟨hM'.1, le_trans (q_abs_le_of_sub hM'.2 hP) (add_le_add le_rfl (by decide +kernel))⟩

private theorem rateSum_slot_term_bound {a f : Binary32} (F SqU M U : ℚ)
    (haF : a.Finite) (ha0 : 0 ≤ numerical32 a) (haHi : numerical32 a ≤ 1 / 5000)
    (hfF : f.Finite) (hfB : |numerical32 f| ≤ F) (hFNN : 0 ≤ F)
    (hF2 : F * F ≤ 1) (hSqU : F * F + 1 / 137438953472 ≤ SqU)
    (hM : (1 / 5000) * SqU ≤ M) (hM1 : M ≤ 1) (hU : M + 1 / 137438953472 ≤ U) :
    let wf := Conversion.widen f
    let t := (Conversion.widen a).mul (wf.mul wf)
    t.Finite ∧ 0 ≤ numerical64 t ∧ numerical64 t ≤ U := by
  have hWF := Conversion.widen_finite f hfF
  have hSqP : |numerical64 (Conversion.widen f) * numerical64 (Conversion.widen f)| ≤ F * F := by
    rw [numerical_widen_exact f hfF, abs_mul]
    exact mul_le_mul hfB hfB (abs_nonneg _) hFNN
  have hSq := binary64_mul_finite_error _ _ hWF hWF
    (le_trans hSqP (le_trans hF2 (by decide +kernel)))
  have hSq0 : 0 ≤ numerical64 ((Conversion.widen f).mul (Conversion.widen f)) :=
    b64_mul_nonneg hWF hWF hSq.1 (mul_self_nonneg _)
  have hSqHi : numerical64 ((Conversion.widen f).mul (Conversion.widen f)) ≤ SqU :=
    le_trans (abs_le.mp (q_abs_le_of_sub hSq.2 hSqP)).2 hSqU
  have hMP : |numerical64 (Conversion.widen a) *
      numerical64 ((Conversion.widen f).mul (Conversion.widen f))| ≤ M := by
    rw [numerical_widen_exact a haF, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hSq0]
    exact le_trans (mul_le_mul haHi hSqHi hSq0 (by decide +kernel)) hM
  have hWA := Conversion.widen_finite a haF
  have hMul := binary64_mul_finite_error _ _ hWA hSq.1
    (le_trans hMP (le_trans hM1 (by decide +kernel)))
  have hMul0 : 0 ≤ numerical64 ((Conversion.widen a).mul
      ((Conversion.widen f).mul (Conversion.widen f))) :=
    b64_mul_nonneg hWA hSq.1 hMul.1
      (mul_nonneg (by rw [numerical_widen_exact a haF]; exact ha0) hSq0)
  exact ⟨hMul.1, hMul0, le_trans (abs_le.mp (q_abs_le_of_sub hMul.2 hMP)).2 hU⟩

private theorem fin17_eq16 {idx : Fin 17} (h : ¬ idx.val < 16) :
    idx = ⟨16, Nat.lt_succ_self 16⟩ :=
  Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp idx.isLt) (Nat.le_of_not_lt h))

private theorem value1024_lower :
    numerical32 defaultControlConfig.valueBound.range.lower = -1024 := by
  have hEq : defaultControlConfig.valueBound.range.lower = ⟨0xc4800000⟩ := by
    dsimp only [defaultControlConfig, value1024Bound, symmetricOfBound]
    rfl
  rw [hEq]
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024
  decide +kernel

theorem sarsa_initial_inv :
    SarsaInv true 0 0 0 0 0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) 0 0
      (RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩) := by
  have hSlot := sarsa_initial_slot_eq defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩
  refine ⟨fun a j => ?_, fun a => ?_, ?_, ?_⟩
  · rw [ite_eq_left rfl, hSlot a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]; exact slot_initial_zeroSlot
  · rw [hSlot a ⟨16, Nat.lt_succ_self 16⟩]
    exact zeroSlot_boundedSlot (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0)
      (le_refl _) (le_refl _) (le_refl _) (le_refl _) slot_initial_zeroSlot
  · change |numerical32 Binary32.zero| ≤ 0; rw [binary32_zero_numerical, abs_zero]
  · change |numerical32 Binary32.zero| ≤ 0; rw [binary32_zero_numerical, abs_zero]

theorem sarsa_predictAll_bounds
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩)
    (feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (Wl Wb : ℚ) (hWlNN : 0 ≤ Wl) (hWbNN : 0 ≤ Wb) (hTot : Wl + Wb ≤ 30)
    (hLatW : ∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value| ≤ Wl)
    (hBiasW : ∀ a : Fin 2,
      |numerical32 ((st.heads.get a).slots.get ⟨16, by decide⟩).weight.value| ≤ Wb) :
    ∀ a : Fin 2,
      ((st.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st.predictAllCosted feats).val.get a)| ≤ Wl + Wb + 1 / 30000 := by
  intro a
  have hGet : (st.predictAllCosted feats).val.get a =
      ((st.heads.get a).predictCosted feats).val := by
    unfold RealSwiftSarsaState.predictAllCosted
    rw [CostedWith.mapVector_val]
    exact sarsa_vec_get_map (fun head => (head.predictCosted feats).val) st.heads a
  rw [hGet]; unfold RealSwiftTdState.predictCosted
  have hSplitEq : 16 * (Wl / 16 + 1 / 10000000) + (Wb + 1 / 10000000) =
      Wl + Wb + 17 / 10000000 := by
    rw [mul_add, mul_div_cancel₀ Wl (by decide +kernel : (16 : ℚ) ≠ 0),
      add_assoc Wl, add_left_comm (16 * (1 / 10000000 : ℚ)) Wb, ← add_assoc Wl Wb,
      (by decide +kernel : (16 : ℚ) * (1 / 10000000) + 1 / 10000000 =
        17 / 10000000)]
  have hWlLe100 : Wl / 16 ≤ 100 :=
    le_trans (div_le_div_of_nonneg_right (le_trans (le_add_of_nonneg_right hWbNN) hTot)
      (by decide +kernel)) (by decide +kernel)
  have hWbLe100 : Wb ≤ 100 :=
    le_trans (le_trans (le_add_of_nonneg_left hWlNN) hTot) (by decide +kernel)
  have hB := dotReduce32_split17_bound
    (fun idx : Fin 17 =>
      (Conversion.widen ((st.heads.get a).slots.get idx).weight.value).mul
        (Conversion.widen (feats.get idx)))
    (Wl / 16 + 1 / 10000000) (Wb + 1 / 10000000)
    (add_nonneg (div_nonneg hWlNN (by decide +kernel)) (by decide +kernel))
    (add_nonneg hWbNN (by decide +kernel))
    (fun j => widen_mul_bound
      ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.legal.1
      (hFeats.1 j).1 (hLatW a j) (hFeats.1 j).2 hWlNN (by rw [mul_one_div]) hWlLe100)
    (widen_mul_bound ((st.heads.get a).slots.get ⟨16, Nat.lt_succ_self 16⟩).weight.legal.1
      (hFeats.2 ▸ binary32_one_finite) (hBiasW a)
      (show |numerical32 (feats.get ⟨16, Nat.lt_succ_self 16⟩)| ≤ 1 by
        rw [hFeats.2, binary32_one_numerical, abs_one])
      hWbNN (by rw [mul_one]) hWbLe100)
    (by rw [hSplitEq]; exact le_trans (add_le_add hTot le_rfl) (by decide +kernel))
  rw [hSplitEq, add_assoc] at hB
  exact ⟨hB.1, le_trans hB.2 (add_le_add le_rfl (by decide +kernel))⟩

private theorem rateSum_bound_aux {cfg : RealSwiftTdConfig}
    (head : RealSwiftTdState cfg 17)
    (feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (hLatA : ∀ j : Fin 16,
      (head.slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).alpha ∧
      numerical32 (head.slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).alpha ≤ 1 / 5000)
    (hBiasA : (head.slots.get ⟨16, Nat.lt_succ_self 16⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨16, Nat.lt_succ_self 16⟩).alpha ∧
      numerical32 (head.slots.get ⟨16, Nat.lt_succ_self 16⟩).alpha ≤ 1 / 5000) :
    (head.rateSumCosted feats).val.Finite ∧
      0 ≤ numerical32 (head.rateSumCosted feats).val ∧
      numerical32 (head.rateSumCosted feats).val ≤ 1 / 1000 := by
  unfold RealSwiftTdState.rateSumCosted
  let term : Fin 17 → Binary64 := fun idx =>
    let f := Conversion.widen (feats.get idx)
    (Conversion.widen (head.slots.get idx).alpha).mul (f.mul f)
  have hTerm : ∀ j : Fin 16,
      (term ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).Finite ∧
      0 ≤ numerical64 (term ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∧
      numerical64 (term ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ≤ 1 / 100000 := fun j =>
    rateSum_slot_term_bound (1 / 16) (1 / 200) (1 / 1000000) (1 / 100000)
      (hLatA j).1 (hLatA j).2.1 (hLatA j).2.2 (hFeats.1 j).1 (hFeats.1 j).2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hBiasT : (term ⟨16, Nat.lt_succ_self 16⟩).Finite ∧
      0 ≤ numerical64 (term ⟨16, Nat.lt_succ_self 16⟩) ∧
      numerical64 (term ⟨16, Nat.lt_succ_self 16⟩) ≤ 1 / 4000 :=
    rateSum_slot_term_bound 1 (11 / 10) (11 / 50000) (1 / 4000)
      hBiasA.1 hBiasA.2.1 hBiasA.2.2 (hFeats.2 ▸ binary32_one_finite)
      (by rw [hFeats.2, binary32_one_numerical, abs_one])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hB := dotReduce32_split17_bound term (1 / 100000) (1 / 4000)
    (by decide +kernel) (by decide +kernel)
    (fun j => ⟨(hTerm j).1, by rw [abs_of_nonneg (hTerm j).2.1]; exact (hTerm j).2.2⟩)
    ⟨hBiasT.1, by rw [abs_of_nonneg hBiasT.2.1]; exact hBiasT.2.2⟩ (by decide +kernel)
  have hNN := dotReduce32_split17_nonneg term (1 / 100000) (1 / 4000)
    (by decide +kernel) (by decide +kernel) hTerm hBiasT (by decide +kernel)
  exact ⟨hB.1, hNN, le_trans (abs_le.mp hB.2).2 (by decide +kernel)⟩

private theorem vecDot_bound_aux (vals feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (B : ℚ) (hBNN : 0 ≤ B) (hBLe : B ≤ 1 / 2)
    (hVals : ∀ idx : Fin 17, (vals.get idx).Finite ∧ |numerical32 (vals.get idx)| ≤ B) :
    let res := (dotReduce32Costed fun idx =>
      (Conversion.widen (vals.get idx)).mul (Conversion.widen (feats.get idx))).val
    res.Finite ∧ |numerical32 res| ≤ 2 * B + 1 / 30000 := by
  let term : Fin 17 → Binary64 := fun idx =>
    (Conversion.widen (vals.get idx)).mul (Conversion.widen (feats.get idx))
  have hSplitEq : 16 * (B / 16 + 1 / 10000000) + (B + 1 / 10000000) =
      2 * B + 17 / 10000000 := by
    rw [mul_add, mul_div_cancel₀ B (by decide +kernel : (16 : ℚ) ≠ 0),
      add_assoc B, add_left_comm (16 * (1 / 10000000 : ℚ)) B, ← add_assoc B B, ← two_mul,
      (by decide +kernel : (16 : ℚ) * (1 / 10000000) + 1 / 10000000 =
        17 / 10000000)]
  have hB := dotReduce32_split17_bound term (B / 16 + 1 / 10000000) (B + 1 / 10000000)
    (add_nonneg (div_nonneg hBNN (by decide +kernel)) (by decide +kernel))
    (add_nonneg hBNN (by decide +kernel))
    (fun j => widen_mul_bound (hVals ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).1 (hFeats.1 j).1
      (hVals ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).2 (hFeats.1 j).2 hBNN (by rw [mul_one_div])
      (le_trans (div_le_div_of_nonneg_right hBLe (by decide +kernel)) (by decide +kernel)))
    (widen_mul_bound (hVals ⟨16, Nat.lt_succ_self 16⟩).1 (hFeats.2 ▸ binary32_one_finite)
      (hVals ⟨16, Nat.lt_succ_self 16⟩).2
      (show |numerical32 (feats.get ⟨16, Nat.lt_succ_self 16⟩)| ≤ 1 by
        rw [hFeats.2, binary32_one_numerical, abs_one])
      hBNN (by rw [mul_one]) (le_trans hBLe (by decide +kernel)))
    (by rw [hSplitEq]
        exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hBLe (by decide +kernel)) le_rfl)
          (by decide +kernel))
  rw [hSplitEq, add_assoc] at hB
  exact ⟨hB.1, le_trans hB.2 (add_le_add le_rfl (by decide +kernel))⟩

private theorem secondLoop_noOvershoot_and_scale_one
    (head : RealSwiftTdState defaultControlConfig 17)
    (feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (Z W : ℚ) (hZNN : 0 ≤ Z) (hZLe : Z ≤ 1 / 500) (hWNN : 0 ≤ W) (hWLe : W ≤ 1 / 2)
    (hLatA : ∀ j : Fin 16,
      (head.slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).alpha ∧
      numerical32 (head.slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).alpha ≤ 1 / 5000)
    (hBiasA : (head.slots.get ⟨16, Nat.lt_succ_self 16⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨16, Nat.lt_succ_self 16⟩).alpha ∧
      numerical32 (head.slots.get ⟨16, Nat.lt_succ_self 16⟩).alpha ≤ 1 / 5000)
    (hAllZ : ∀ idx : Fin 17, |numerical32 (head.slots.get idx).z.value| ≤ Z)
    (hAllDW : ∀ idx : Fin 17, |numerical32 (head.slots.get idx).deltaWeight.value| ≤ W) :
    let tau := (head.rateSumCosted feats).val
    let tDot := (head.traceDotCosted feats).val
    let nextVDelta := (head.vDeltaDotCosted feats).val
    let oneSubT := Binary32.one.sub (defaultControlConfig.valueBound.range.saturate tDot)
    (!decide tau.Finite || tau.less .zero || defaultControlConfig.eta.less tau) = false ∧
    (if !decide tau.Finite || tau.less .zero then Binary32.zero
      else Acorn.Poly.unitInterval.saturate
        (defaultControlConfig.eta.div (if defaultControlConfig.eta.less tau then tau
          else defaultControlConfig.eta))) = Binary32.one ∧
    oneSubT.Finite ∧ |numerical32 oneSubT| ≤ 101 / 100 ∧
    nextVDelta.Finite ∧ |numerical32 nextVDelta| ≤ 2 * W + 1 / 30000 := by
  have hTauB := rateSum_bound_aux head feats hFeats hLatA hBiasA
  have hNotLt0 : (head.rateSumCosted feats).val.less .zero = false := by
    rw [numerical32_less _ .zero hTauB.1 binary32_zero_finite, binary32_zero_numerical,
      decide_eq_false_iff_not]
    exact not_lt.mpr hTauB.2.1
  have hEta := defaultEta_bounds
  have hEtaNotLt : defaultControlConfig.eta.less (head.rateSumCosted feats).val = false := by
    rw [numerical32_less _ _ hEta.1 hTauB.1, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans hTauB.2.2 (le_trans (by decide +kernel) hEta.2.1))
  have hTDot : (head.traceDotCosted feats).val.Finite ∧
      |numerical32 (head.traceDotCosted feats).val| ≤ 2 * Z + 1 / 30000 := by
    let vZ : Vector Binary32 17 := Vector.ofFn fun i : Fin 17 => (head.slots.get i).z.value
    have hV := vecDot_bound_aux vZ feats hFeats Z hZNN (le_trans hZLe (by decide +kernel))
      (fun idx => by
        have hG : vZ.get idx = (head.slots.get idx).z.value := Vector.getElem_ofFn idx.isLt
        rw [hG]; exact ⟨(head.slots.get idx).z.legal.1, hAllZ idx⟩)
    have hEq : (head.traceDotCosted feats).val = (dotReduce32Costed fun idx =>
        (Conversion.widen (vZ.get idx)).mul (Conversion.widen (feats.get idx))).val :=
      congrArg (fun f => (dotReduce32Costed f).val) (funext fun idx => by
        have hG : vZ.get idx = (head.slots.get idx).z.value := Vector.getElem_ofFn idx.isLt
        rw [hG])
    rw [hEq]; exact hV
  have h2ZLe : 2 * Z + 1 / 30000 ≤ 1 / 200 :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left hZLe (by decide +kernel)) le_rfl)
      (by decide +kernel)
  have hSatT : defaultControlConfig.valueBound.range.saturate (head.traceDotCosted feats).val =
      (head.traceDotCosted feats).val := by
    have hAbs := abs_le.mp hTDot.2
    have h1024 : 2 * Z + 1 / 30000 ≤ 1024 := le_trans h2ZLe (by decide +kernel)
    exact defaultControlConfig.valueBound.range.saturate_identity _ ⟨hTDot.1,
      (numerical32_order _ _ defaultControlConfig.valueBound.range.lowerFinite hTDot.1).mp
        (by rw [value1024_lower]; exact le_trans (neg_le_neg h1024) hAbs.1),
      (numerical32_order _ _ hTDot.1 defaultControlConfig.valueBound.range.upperFinite).mp
        (by rw [value1024_upper]; exact le_trans hAbs.2 h1024)⟩
  have hOST := b32_sub_abs .one (head.traceDotCosted feats).val 1 (2 * Z + 1 / 30000)
    binary32_one_finite hTDot.1 (by rw [binary32_one_numerical, abs_one]) hTDot.2
    (le_trans (add_le_add le_rfl h2ZLe) (by decide +kernel))
  have hVD : (head.vDeltaDotCosted feats).val.Finite ∧
      |numerical32 (head.vDeltaDotCosted feats).val| ≤ 2 * W + 1 / 30000 := by
    let vD : Vector Binary32 17 :=
      Vector.ofFn fun i : Fin 17 => (head.slots.get i).deltaWeight.value
    have hV := vecDot_bound_aux vD feats hFeats W hWNN hWLe (fun idx => by
      have hG : vD.get idx = (head.slots.get idx).deltaWeight.value := Vector.getElem_ofFn idx.isLt
      rw [hG]; exact ⟨(head.slots.get idx).deltaWeight.legal.1, hAllDW idx⟩)
    have hEq : (head.vDeltaDotCosted feats).val = (dotReduce32Costed fun idx =>
        (Conversion.widen (vD.get idx)).mul (Conversion.widen (feats.get idx))).val :=
      congrArg (fun f => (dotReduce32Costed f).val) (funext fun idx => by
        have hG : vD.get idx = (head.slots.get idx).deltaWeight.value :=
          Vector.getElem_ofFn idx.isLt
        rw [hG])
    rw [hEq]; exact hV
  refine ⟨?_, ?_, by rw [hSatT]; exact hOST.1,
    by rw [hSatT]
       exact le_trans hOST.2
         (le_trans (add_le_add (add_le_add le_rfl h2ZLe) le_rfl) (by decide +kernel)),
    hVD.1, hVD.2⟩
  · simp only [hTauB.1, decide_true, Bool.not_true, hNotLt0, hEtaNotLt, Bool.or_self]
  · simp only [hTauB.1, decide_true, Bool.not_true, hNotLt0, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hEtaNotLt, defaultEta_div_self]
    exact Acorn.Poly.unitInterval.saturate_identity .one (by decide)

private theorem sarsa_step_heads_eq
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (input : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (delta decay : Binary32)
    (hDelta : delta = tdError input.reward input.gamma
      (maskedExpectedValue (st.predictAllCosted input.features).val input.mask
        defaultSarsaConfig.targetEpsilon)
      st.vOld.value)
    (hDecay : decay = (Acorn.Poly.unitInterval.saturate input.gamma).mul
      (traceCoeff .retrace defaultControlConfig.lambda.value
        input.targetProb input.behaviorProb))
    (credited : Vector (RealSwiftTdState defaultControlConfig 17) 2)
    (hCred : credited = st.heads.map fun head =>
      (head.firstLoopCosted delta st.vDelta.value decay .one).val) :
    (st.step input).1.heads =
      credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt ∧
    (st.step input).1.vOld =
      Bounded32.projectSymmetric defaultControlConfig.valueBound
        ((st.predictAllCosted input.features).val.get input.action) ∧
    (st.step input).1.vDelta =
      Bounded32.projectSymmetric defaultControlConfig.valueBound
        ((credited.get input.action).secondLoopCosted input.features).val.2 := by
  subst hCred hDelta hDecay
  unfold RealSwiftSarsaState.step RealSwiftSarsaState.stepCosted sarsaBootstrapCosted
  rw [defaultSarsa_traceMode_eq]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]
  exact ⟨rfl, rfl, rfl⟩

private theorem secondLoopSlot_of_zeroSlot_lat (oneSubT phi : Binary32)
    (βLo' βHi' ALo' AHi' : ℚ)
    (hOSTF : oneSubT.Finite) (hOSTB : |numerical32 oneSubT| ≤ 101 / 100)
    (hPhiF : phi.Finite) (hPhiB : |numerical32 phi| ≤ 1 / 16)
    (hIN : βLo' ≤ -(100 / 10 : ℚ) ∧ -(99 / 10 : ℚ) ≤ βHi' ∧
      ALo' ≤ 1 / 35000 ∧ 1 / 15000 ≤ AHi')
    (sl : Slot defaultControlConfig) (hZ : ZeroSlot sl) :
    BoundedSlot 0 ((101 / 100) * (1 / 15000) * (1 / 16) + 5 / 1000000) (1 / 100000) (5 / 1000000)
      βLo' βHi' ALo' AHi'
      (secondLoopSlot defaultControlConfig false Binary32.one oneSubT sl phi) := by
  have hB0 := zeroSlot_boundedSlot (W := 0) (Z := 0) (H := 0) (P := 0)
    (βLo := -(100 / 10)) (βHi := -(99 / 10)) (ALo := 1 / 35000) (AHi := 1 / 15000)
    (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) (le_refl _) (le_refl _)
    (le_refl _) (le_refl _) hZ
  have hB := secondLoopSlot_bounded oneSubT phi
    0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) (1 / 16)
    hOSTF hOSTB hPhiF hPhiB (by decide +kernel) sl hB0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rcases hB with ⟨hw, hz, hzd, hzb, hh, hho, hht, hp, hdw, hbl, hbh, hal, hah⟩
  exact ⟨hw, le_trans hz (by decide +kernel), le_trans hzd (by decide +kernel),
    le_trans hzb (by decide +kernel), le_trans hh (by decide +kernel),
    le_trans hho (by decide +kernel), le_trans hht (by decide +kernel),
    le_trans hp (by decide +kernel), hdw, le_trans hIN.1 hbl, le_trans hbh hIN.2.1,
    le_trans hIN.2.2.1 hal, le_trans hah hIN.2.2.2⟩

theorem sarsa_step_from_zeroLatent
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩)
    (input : ControlStepInput 17 ⟨2, by decide⟩)
    (keepZeroLat : Bool)
    (hFeats : if keepZeroLat then FeatsZeroLatent input.features else FeatsBounded input.features)
    (Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi' : ℚ)
    (hInv : SarsaInv true 0 0 0 0 Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R) (hRLe : R ≤ 35)
    (hDGe : R + Wb + VOld + 1 / 5000 ≤ D) (hDLe : D ≤ 40)
    (hWbNN : 0 ≤ Wb) (hZbNN : 0 ≤ Zb) (hHbNN : 0 ≤ Hb)
    (hWbLe : Wb ≤ 1 / 20) (hZbLe : Zb ≤ 1 / 1000)
    (hHbLe : Hb ≤ 1 / 10) (hPbLe : Pb ≤ 1 / 50)
    (hVOldLe : VOld ≤ 1 / 10) (hVDelNN : 0 ≤ VDel) (hVDelLe : VDel ≤ 1 / 10)
    (hALoPos : 1 / 66000 ≤ ALo)
    (hBetaShift :
      βLo' ≤ βLo - (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ∧
      βHi + (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ≤ βHi')
    (hBetaInWide : -(87 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(73 / 8 : ℚ))
    (hNextAlpha :
      ∀ b : Binary32, b.Finite → βLo' ≤ numerical32 b → numerical32 b ≤ βHi' →
        ALo' ≤ numerical32 (Portable.exp b) ∧ numerical32 (Portable.exp b) ≤ AHi')
    (hALo'NN : 0 ≤ ALo') (hAHi'Le : AHi' ≤ 1 / 5000)
    (hInitInNext : keepZeroLat = false →
      βLo' ≤ -(100 / 10 : ℚ) ∧ -(99 / 10 : ℚ) ≤ βHi' ∧
      ALo' ≤ 1 / 35000 ∧ 1 / 15000 ≤ AHi') :
    let Wb1 := Wb + (D + VDel) * Zb + 5 / 1000000
    let Zb1 := Zb + 1 / 1000000
    let Hb1 := Hb + (D + VDel) * Zb + 5 / 1000000
    let Pb1 := Pb + 1 / 1000000
    let Zl2 := (101 / 100) * (1 / 15000) * (1 / 16) + 5 / 1000000
    let Zb2 := Zb1 + (101 / 100) * AHi' + 5 / 1000000
    let Hb2 := Hb1 + Hb1 * (Zb1 + 3 * AHi') + 1 / 100000
    let Pb2 := Pb1 + Hb1 + 5 / 1000000
    SarsaInv keepZeroLat 0 Zl2 (1 / 100000) (5 / 1000000) Wb1 Zb2 Hb2 Pb2 βLo' βHi' ALo' AHi'
      (Wb + 1 / 30000) (2 * Wb1 + 1 / 30000) (st.step input).1 := by
  intro Wb1 Zb1 Hb1 Pb1 Zl2 Zb2 Hb2 Pb2
  have hFB : FeatsBounded input.features := by
    cases keepZeroLat
    · exact hFeats
    · exact featsZeroLatent_bounded hFeats
  have hPred := sarsa_predictAll_bounds st input.features hFB 0 Wb (le_refl 0) hWbNN
    (by rw [zero_add]; exact le_trans hWbLe (by decide +kernel))
    (fun a j => by
      have hZ := hInv.latSlots a j; rw [ite_eq_left rfl] at hZ; rw [hZ.1, abs_zero])
    (fun a => (hInv.biasSlot a).1)
  let boot := maskedExpectedValue (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon
  have hBoot := maskedExpectedValue_bound (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon (Wb + 1 / 30000) (fun a => ⟨(hPred a).1, by
      have h := (hPred a).2; rwa [zero_add] at h⟩)
  have hTD := tdError_bounded input.reward input.gamma boot st.vOld.value R (Wb + 1 / 30000) VOld
    hRF hRB (le_trans hRLe (by decide +kernel)) hBoot.1 hBoot.2
    (le_trans (add_le_add hWbLe le_rfl) (by decide +kernel))
    st.vOld.legal.1 hInv.vOldBound (le_trans hVOldLe (by decide +kernel))
  have hTD_D : |numerical32 (tdError input.reward input.gamma boot st.vOld.value)| ≤ D := by
    have hRe : R + (Wb + 1 / 30000) + VOld + 1 / 10000 = R + Wb + VOld + 2 / 15000 := by
      rw [← add_assoc R Wb, add_right_comm (R + Wb) (1 / 30000 : ℚ) VOld,
        add_assoc (R + Wb + VOld), (by decide +kernel : (1 / 30000 : ℚ) + 1 / 10000 = 2 / 15000)]
    exact le_trans (hRe ▸ hTD.2) (le_trans (add_le_add le_rfl (by decide +kernel)) hDGe)
  have hDec := decay_unit_bounds .retrace input.gamma defaultControlConfig.lambda.value
    input.targetProb input.behaviorProb
  let delta := tdError input.reward input.gamma boot st.vOld.value
  let coeff := traceCoeff .retrace defaultControlConfig.lambda.value
    input.targetProb input.behaviorProb
  let decay := (Acorn.Poly.unitInterval.saturate input.gamma).mul coeff
  let credited : Vector (RealSwiftTdState defaultControlConfig 17) 2 :=
    st.heads.map fun head =>
      (head.firstLoopCosted delta st.vDelta.value decay .one).val
  have hFields := sarsa_step_heads_eq st input delta decay rfl rfl credited rfl
  have hFirstLat : ∀ a : Fin 2, ∀ j : Fin 16,
      ZeroSlot ((credited.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := fun a j => by
    let hA : RealSwiftTdState defaultControlConfig 17 := st.heads.get a
    have hGet : credited.get a = (hA.firstLoopCosted delta st.vDelta.value decay .one).val :=
      sarsa_vec_get_map _ st.heads a
    rw [hGet, firstLoopCosted_slot_get]
    have hZ := hInv.latSlots a j; rw [ite_eq_left rfl] at hZ
    exact firstLoopSlot_preserves_zeroSlot delta st.vDelta.value decay hTD.1
      (le_trans hTD_D hDLe) st.vDelta.legal.1
      (le_trans hInv.vDeltaBound (le_trans hVDelLe (by decide +kernel))) hDec.1 _ hZ
  have hFirstBias : ∀ a : Fin 2,
      BoundedSlot Wb1 Zb1 Hb1 Pb1 βLo' βHi' ALo' AHi'
        ((credited.get a).slots.get ⟨16, Nat.lt_succ_self 16⟩) := fun a => by
    let hA : RealSwiftTdState defaultControlConfig 17 := st.heads.get a
    have hGet : credited.get a = (hA.firstLoopCosted delta st.vDelta.value decay .one).val :=
      sarsa_vec_get_map _ st.heads a
    rw [hGet, firstLoopCosted_slot_get]
    exact firstLoopSlot_bounded delta st.vDelta.value decay Wb Zb Hb Pb βLo βHi ALo AHi
      D VDel βLo' βHi' ALo' AHi' hTD.1 hTD_D hDLe st.vDelta.legal.1 hInv.vDeltaBound
      (le_trans hVDelLe (by decide +kernel)) hDec.1 hDec.2.1 hDec.2.2 _ (hInv.biasSlot a)
      (le_trans hWbLe (by decide +kernel)) (le_trans hZbLe (by decide +kernel))
      (le_trans hHbLe (by decide +kernel)) (le_trans hPbLe (by decide +kernel))
      hALoPos hBetaShift hBetaInWide hNextAlpha
  have hAHi'NN : 0 ≤ AHi' := le_trans hALo'NN
    (le_trans (hFirstBias input.action).2.2.2.2.2.2.2.2.2.2.2.1
      (hFirstBias input.action).2.2.2.2.2.2.2.2.2.2.2.2)
  have hDVZbNN : 0 ≤ (D + VDel) * Zb :=
    mul_nonneg (add_nonneg (le_trans (abs_nonneg _) hTD_D) hVDelNN) hZbNN
  have hDVZbLe : (D + VDel) * Zb ≤ 41 / 1000 :=
    le_trans (mul_le_mul (add_le_add hDLe hVDelLe) hZbLe hZbNN (by decide +kernel))
      (by decide +kernel)
  have hWb1NN : 0 ≤ Wb1 := add_nonneg (add_nonneg hWbNN hDVZbNN) (by decide +kernel)
  have hWb1Le : Wb1 ≤ 1 / 2 :=
    le_trans (add_le_add (add_le_add hWbLe hDVZbLe) le_rfl) (by decide +kernel)
  have hZb1NN : 0 ≤ Zb1 := add_nonneg hZbNN (by decide +kernel)
  have hZb1Le : Zb1 ≤ 1 / 500 := le_trans (add_le_add hZbLe le_rfl) (by decide +kernel)
  have hHb1NN : 0 ≤ Hb1 := add_nonneg (add_nonneg hHbNN hDVZbNN) (by decide +kernel)
  have hHb1Le : Hb1 ≤ 1 / 2 :=
    le_trans (add_le_add (add_le_add hHbLe hDVZbLe) le_rfl) (by decide +kernel)
  have hPb1Le : Pb1 ≤ 1 / 20 := le_trans (add_le_add hPbLe le_rfl) (by decide +kernel)
  have hSec := secondLoop_noOvershoot_and_scale_one (credited.get input.action) input.features hFB
    Zb1 Wb1 hZb1NN hZb1Le hWb1NN hWb1Le
    (fun j => by
      have hZ := hFirstLat input.action j; have hA := defaultAlpha_interval
      rw [hZ.2.2.1]
      exact ⟨hA.1, le_trans (by decide +kernel) hA.2.1, le_trans hA.2.2 (by decide +kernel)⟩)
    (by
      have hB := hFirstBias input.action
      have hAF : ((credited.get input.action).slots.get
          ⟨16, Nat.lt_succ_self 16⟩).alpha.Finite := by
        rw [((credited.get input.action).slots.get ⟨16, Nat.lt_succ_self 16⟩).alphaEq]
        exact (beta_wide_alpha_bounds _
          ((credited.get input.action).slots.get ⟨16, Nat.lt_succ_self 16⟩).beta.legal.1
          (le_trans hBetaInWide.1 hB.2.2.2.2.2.2.2.2.2.1)
          (le_trans hB.2.2.2.2.2.2.2.2.2.2.1 hBetaInWide.2)).1
      exact ⟨hAF, le_trans hALo'NN hB.2.2.2.2.2.2.2.2.2.2.2.1,
        le_trans hB.2.2.2.2.2.2.2.2.2.2.2.2 hAHi'Le⟩)
    (fun idx => by
      by_cases hLt : idx.val < 16
      · have hZ := hFirstLat input.action ⟨idx.val, hLt⟩
        rw [hZ.2.2.2.1, abs_zero]; exact hZb1NN
      · rw [fin17_eq16 hLt]; exact (hFirstBias input.action).2.1)
    (fun idx => by
      by_cases hLt : idx.val < 16
      · have hZ := hFirstLat input.action ⟨idx.val, hLt⟩
        rw [hZ.2.2.2.2.2.2.2.2.2.2, abs_zero]; exact hWb1NN
      · rw [fin17_eq16 hLt]; exact (hFirstBias input.action).2.2.2.2.2.2.2.2.1)
  have hSecSlot : ∀ idx : Fin 17,
      (((credited.get input.action).secondLoopCosted input.features).val.1.slots.get idx) =
        secondLoopSlot defaultControlConfig false Binary32.one
          (Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
            ((credited.get input.action).traceDotCosted input.features).val))
          ((credited.get input.action).slots.get idx) (input.features.get idx) := fun idx => by
    unfold RealSwiftTdState.secondLoopCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    rw [sarsa_vec_get_mapFinIdx]
    change secondLoopSlot defaultControlConfig _ _ _ _ (input.features.get idx) = _
    rw [hSec.1, hSec.2.1]
  have hSecBias : BoundedSlot Wb1 Zb2 Hb2 Pb2 βLo' βHi' ALo' AHi'
      (((credited.get input.action).secondLoopCosted input.features).val.1.slots.get
        ⟨16, Nat.lt_succ_self 16⟩) := by
    rw [hSecSlot ⟨16, Nat.lt_succ_self 16⟩]
    have hB := secondLoopSlot_bounded _ (input.features.get ⟨16, Nat.lt_succ_self 16⟩)
      Wb1 Zb1 Hb1 Pb1 βLo' βHi' ALo' AHi' 1 hSec.2.2.1 hSec.2.2.2.1
      (hFB.2 ▸ binary32_one_finite) (by rw [hFB.2, binary32_one_numerical, abs_one]) (le_refl 1)
      _ (hFirstBias input.action) hZb1Le hHb1Le hPb1Le hBetaInWide hALo'NN hAHi'Le
    rw [mul_one, mul_one, mul_one] at hB; exact hB
  have hHeadGet : ∀ a : Fin 2,
      ((st.step input).1.heads.get a) =
      if a.val = input.action.val then
        ((credited.get input.action).secondLoopCosted input.features).val.1
      else credited.get a := fun a => by
    rw [hFields.1]
    by_cases hE : a.val = input.action.val
    · rw [ite_eq_left hE]; exact sarsa_vec_get_set_eq credited input.action a _ hE
    · rw [ite_eq_right hE]; exact sarsa_vec_get_set_ne credited input.action a _ hE
  have hHbZNN : 0 ≤ Hb1 * (Zb1 + 3 * AHi') :=
    mul_nonneg hHb1NN (add_nonneg hZb1NN (mul_nonneg (by decide +kernel) hAHi'NN))
  refine ⟨fun a j => ?_, fun a => ?_, ?_, ?_⟩
  · cases keepZeroLat with
    | true =>
      rw [ite_eq_left rfl, hHeadGet a]
      split
      · exact (congrArg ZeroSlot (hSecSlot ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mpr
          (by rw [secondLoopSlot_zeroNum_eq _ _ _ _ _ (hFeats.1 j).1 (hFeats.1 j).2]
              exact hFirstLat input.action j)
      · exact hFirstLat a j
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have hIN := hInitInNext rfl
      rw [hHeadGet a]
      split
      · exact (congrArg (BoundedSlot 0 Zl2 (1 / 100000) (5 / 1000000) βLo' βHi' ALo' AHi')
          (hSecSlot ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mpr
          (secondLoopSlot_of_zeroSlot_lat _ (input.features.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            βLo' βHi' ALo' AHi' hSec.2.2.1 hSec.2.2.2.1 (hFB.1 j).1 (hFB.1 j).2 hIN
            _ (hFirstLat input.action j))
      · exact zeroSlot_boundedSlot (le_refl 0) (by dsimp only [Zl2]; decide +kernel)
          (by decide +kernel) (by decide +kernel) hIN.1 hIN.2.1 hIN.2.2.1 hIN.2.2.2
          (hFirstLat a j)
  · rw [hHeadGet a]
    split
    · exact hSecBias
    · rcases hFirstBias a with ⟨hw, hz, hzd, hzb, hh, hho, hht, hp, hdw, hbl, hbh, hal, hah⟩
      have hZbGrow : Zb1 ≤ Zb2 :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (by decide +kernel) hAHi'NN))
          (le_add_of_nonneg_right (by decide +kernel))
      have hHbGrow : Hb1 ≤ Hb2 :=
        le_trans (le_add_of_nonneg_right hHbZNN) (le_add_of_nonneg_right (by decide +kernel))
      have hPbGrow : Pb1 ≤ Pb2 :=
        le_trans (le_add_of_nonneg_right hHb1NN) (le_add_of_nonneg_right (by decide +kernel))
      exact ⟨hw, le_trans hz hZbGrow, le_trans hzd hZbGrow, le_trans hzb hZbGrow,
        le_trans hh hHbGrow, le_trans hho hHbGrow, le_trans hht hHbGrow,
        le_trans hp hPbGrow, hdw, hbl, hbh, hal, hah⟩
  · have hP := hPred input.action
    have hP2 : |numerical32 ((st.predictAllCosted input.features).val.get input.action)| ≤
        Wb + 1 / 30000 := by have h := hP.2; rwa [zero_add] at h
    rw [hFields.2.1, projSym_id defaultControlConfig.valueBound _ hP.1
      (by rw [value1024_upper]; exact le_trans hP2 (le_trans (add_le_add hWbLe le_rfl)
        (by decide +kernel)))]
    exact hP2
  · have hV2 := hSec.2.2.2.2
    have hV2Eq : ((credited.get input.action).secondLoopCosted input.features).val.2 =
        ((credited.get input.action).vDeltaDotCosted input.features).val := by
      unfold RealSwiftTdState.secondLoopCosted
      simp only [CostedWith.bind_val, CostedWith.op_val]
    have hV2Le : |numerical32 ((credited.get input.action).vDeltaDotCosted input.features).val| ≤
        numerical32 defaultControlConfig.valueBound.range.upper := by
      rw [value1024_upper]
      exact le_trans hV2.2
        (le_trans (add_le_add (mul_le_mul_of_nonneg_left hWb1Le (by decide +kernel)) le_rfl)
          (by decide +kernel))
    rw [hFields.2.2, hV2Eq, projSym_id defaultControlConfig.valueBound _ hV2.1 hV2Le]
    exact hV2.2

theorem sarsa_step_weights_only
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩)
    (input : ControlStepInput 17 ⟨2, by decide⟩)
    (hFeats : FeatsBounded input.features)
    (latZero : Bool) (Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D : ℚ)
    (hInv : SarsaInv latZero Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R) (hRLe : R ≤ 35)
    (hDGe : R + Wl + Wb + VOld + 1 / 5000 ≤ D) (hDLe : D ≤ 40)
    (hWlNN : 0 ≤ Wl) (hZlNN : 0 ≤ Zl) (hWbNN : 0 ≤ Wb)
    (hWlLe : Wl ≤ 1 / 10) (hZlLe : Zl ≤ 1 / 100)
    (hWbLe : Wb ≤ 1 / 10) (hZbLe : Zb ≤ 1 / 100)
    (hVOldLe : VOld ≤ 1 / 10) (hVDelLe : VDel ≤ 1 / 10) :
    (∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32
        (((st.step input).1.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value| ≤
        Wl + (D + VDel) * Zl + 1 / 50000) ∧
    (∀ a : Fin 2,
      |numerical32 (((st.step input).1.heads.get a).slots.get ⟨16, by decide⟩).weight.value| ≤
        Wb + (D + VDel) * Zb + 1 / 50000) := by
  have hLatW : ∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value| ≤
        Wl := by
    intro a j; have hS := hInv.latSlots a j
    cases latZero
    · rw [ite_eq_right Bool.false_ne_true] at hS; exact hS.1
    · rw [ite_eq_left rfl] at hS; rw [hS.1, abs_zero]; exact hWlNN
  have hLatZ : ∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).z.value| ≤ Zl ∧
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).zDelta.value| ≤
        Zl := by
    intro a j; have hS := hInv.latSlots a j
    cases latZero
    · rw [ite_eq_right Bool.false_ne_true] at hS; exact ⟨hS.2.1, hS.2.2.1⟩
    · rw [ite_eq_left rfl] at hS
      rw [hS.2.2.2.1, hS.2.2.2.2.1, abs_zero]; exact ⟨hZlNN, hZlNN⟩
  have hPred := sarsa_predictAll_bounds st input.features hFeats Wl Wb hWlNN hWbNN
    (le_trans (add_le_add hWlLe hWbLe) (by decide +kernel)) hLatW (fun a => (hInv.biasSlot a).1)
  let boot := maskedExpectedValue (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon
  have hBoot := maskedExpectedValue_bound (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon (Wl + Wb + 1 / 30000) (fun a => hPred a)
  have hTD := tdError_bounded input.reward input.gamma boot st.vOld.value R (Wl + Wb + 1 / 30000)
    VOld hRF hRB (le_trans hRLe (by decide +kernel)) hBoot.1 hBoot.2
    (le_trans (add_le_add (add_le_add hWlLe hWbLe) le_rfl) (by decide +kernel))
    st.vOld.legal.1 hInv.vOldBound (le_trans hVOldLe (by decide +kernel))
  have hTD_D : |numerical32 (tdError input.reward input.gamma boot st.vOld.value)| ≤ D := by
    have hRe : R + (Wl + Wb + 1 / 30000) + VOld + 1 / 10000 =
        R + Wl + Wb + VOld + 2 / 15000 := by
      rw [← add_assoc R (Wl + Wb), ← add_assoc R Wl Wb,
        add_right_comm (R + Wl + Wb) (1 / 30000 : ℚ) VOld, add_assoc (R + Wl + Wb + VOld),
        (by decide +kernel : (1 / 30000 : ℚ) + 1 / 10000 = 2 / 15000)]
    exact le_trans (hRe ▸ hTD.2) (le_trans (add_le_add le_rfl (by decide +kernel)) hDGe)
  unfold RealSwiftSarsaState.step RealSwiftSarsaState.stepCosted sarsaBootstrapCosted
  rw [defaultSarsa_traceMode_eq]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]
  let delta := tdError input.reward input.gamma boot st.vOld.value
  let coeff := traceCoeff .retrace defaultControlConfig.lambda.value
    input.targetProb input.behaviorProb
  let decay := (Acorn.Poly.unitInterval.saturate input.gamma).mul coeff
  let credited : Vector (RealSwiftTdState defaultControlConfig 17) 2 :=
    st.heads.map fun head =>
      (head.firstLoopCosted delta st.vDelta.value decay .one).val
  have hSecWeightEq : ∀ idx : Fin 17,
      (((credited.get input.action).secondLoopCosted input.features).val.1.slots.get idx).weight =
        ((credited.get input.action).slots.get idx).weight := fun idx => by
    unfold RealSwiftTdState.secondLoopCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    rw [sarsa_vec_get_mapFinIdx]
    exact secondLoopSlot_preserves_weight _ _ _ _ _
  have hCredWeight : ∀ (a : Fin 2) (idx : Fin 17),
      ((credited.get a).slots.get idx).weight =
        (firstLoopSlot defaultControlConfig delta st.vDelta.value decay .one
          ((st.heads.get a).slots.get idx)).weight := fun a idx => by
    let hA : RealSwiftTdState defaultControlConfig 17 := st.heads.get a
    have hGet : credited.get a = (hA.firstLoopCosted delta st.vDelta.value decay .one).val :=
      sarsa_vec_get_map _ st.heads a
    rw [hGet, firstLoopCosted_slot_get]; rfl
  have hFinalW : ∀ (a : Fin 2) (idx : Fin 17),
      (((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a).slots.get idx).weight =
        ((credited.get a).slots.get idx).weight := fun a idx => by
    by_cases hE : a.val = input.action.val
    · rw [sarsa_vec_get_set_eq credited input.action a _ hE, hSecWeightEq]
      have hF : input.action = a := Fin.ext hE.symm
      rw [hF]
    · rw [sarsa_vec_get_set_ne credited input.action a _ hE]
  refine ⟨fun a j => ?_, fun a => ?_⟩
  · change |numerical32 (((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value| ≤ _
    rw [hFinalW a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
      hCredWeight a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
    exact firstLoopSlot_weight_only_bound delta st.vDelta.value decay Wl Zl D VDel
      hTD.1 hTD_D hDLe st.vDelta.legal.1 hInv.vDeltaBound (le_trans hVDelLe (by decide +kernel)) _
      (hLatW a j) (le_trans hWlLe (by decide +kernel)) (hLatZ a j).1 (hLatZ a j).2 hZlLe
  · change |numerical32 (((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a).slots.get ⟨16, Nat.lt_succ_self 16⟩).weight.value| ≤ _
    rw [hFinalW a ⟨16, Nat.lt_succ_self 16⟩, hCredWeight a ⟨16, Nat.lt_succ_self 16⟩]
    exact firstLoopSlot_weight_only_bound delta st.vDelta.value decay Wb Zb D VDel
      hTD.1 hTD_D hDLe st.vDelta.legal.1 hInv.vDeltaBound (le_trans hVDelLe (by decide +kernel)) _
      (hInv.biasSlot a).1 (le_trans hWbLe (by decide +kernel)) (hInv.biasSlot a).2.1
      (hInv.biasSlot a).2.2.1 hZbLe

theorem sarsaInv_zeroLatentWeights {latZero : Bool}
    {Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel : ℚ}
    {st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩}
    (hInv : SarsaInv latZero 0 Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st) :
    ∀ a : Fin 2, ∀ j : Fin 16,
      let w := ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
  intro a j
  have hS := hInv.latSlots a j
  have hF := ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.legal.1
  cases latZero
  · rw [ite_eq_right Bool.false_ne_true] at hS
    exact ⟨hF, abs_nonpos_iff.mp hS.1⟩
  · rw [ite_eq_left rfl] at hS
    exact ⟨hF, hS.1⟩

private theorem boundedSlot_mono {W Z H P W' Z' H' P' βLo βHi ALo AHi : ℚ}
    {sl : Slot defaultControlConfig}
    (h : BoundedSlot W Z H P βLo βHi ALo AHi sl)
    (hW : W ≤ W') (hZ : Z ≤ Z') (hH : H ≤ H') (hP : P ≤ P') :
    BoundedSlot W' Z' H' P' βLo βHi ALo AHi sl :=
  ⟨le_trans h.1 hW, le_trans h.2.1 hZ, le_trans h.2.2.1 hZ, le_trans h.2.2.2.1 hZ,
    le_trans h.2.2.2.2.1 hH, le_trans h.2.2.2.2.2.1 hH, le_trans h.2.2.2.2.2.2.1 hH,
    le_trans h.2.2.2.2.2.2.2.1 hP, le_trans h.2.2.2.2.2.2.2.2.1 hW,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem sarsaInv_mono_true
    {Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel
      Wb' Zb' Hb' Pb' VOld' VDel' : ℚ}
    {st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩}
    (h : SarsaInv true Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hWb : Wb ≤ Wb') (hZb : Zb ≤ Zb') (hHb : Hb ≤ Hb') (hPb : Pb ≤ Pb')
    (hVO : VOld ≤ VOld') (hVD : VDel ≤ VDel') :
    SarsaInv true 0 0 0 0 Wb' Zb' Hb' Pb' βLo βHi ALo AHi VOld' VDel' st :=
  ⟨h.latSlots, fun a => boundedSlot_mono (h.biasSlot a) hWb hZb hHb hPb,
    le_trans h.vOldBound hVO, le_trans h.vDeltaBound hVD⟩

theorem sarsaInv_mono_false
    {Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel
      Wl' Zl' Hl' Pl' Wb' Zb' Hb' Pb' VOld' VDel' : ℚ}
    {st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, by decide⟩}
    (h : SarsaInv false Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hWl : Wl ≤ Wl') (hZl : Zl ≤ Zl') (hHl : Hl ≤ Hl') (hPl : Pl ≤ Pl')
    (hWb : Wb ≤ Wb') (hZb : Zb ≤ Zb') (hHb : Hb ≤ Hb') (hPb : Pb ≤ Pb')
    (hVO : VOld ≤ VOld') (hVD : VDel ≤ VDel') :
    SarsaInv false Wl' Zl' Hl' Pl' Wb' Zb' Hb' Pb' βLo βHi ALo AHi VOld' VDel' st :=
  ⟨fun a j => boundedSlot_mono (h.latSlots a j) hWl hZl hHl hPl,
    fun a => boundedSlot_mono (h.biasSlot a) hWb hZb hHb hPb,
    le_trans h.vOldBound hVO, le_trans h.vDeltaBound hVD⟩

private theorem sarsa_step_true_pack
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (input : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hF : FeatsZeroLatent input.features)
    (Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi'
      Wb' Zb' Hb' Pb' VOld' VDel' : ℚ)
    (useWide : Bool)
    (hInv : SarsaInv true 0 0 0 0 Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R)
    (hChk : R ≤ 35 ∧ R + Wb + VOld + 1 / 5000 ≤ D ∧ D ≤ 40 ∧
      0 ≤ Wb ∧ 0 ≤ Zb ∧ 0 ≤ Hb ∧ Wb ≤ 1 / 20 ∧ Zb ≤ 1 / 1000 ∧
      Hb ≤ 1 / 10 ∧ Pb ≤ 1 / 50 ∧ VOld ≤ 1 / 10 ∧ 0 ≤ VDel ∧ VDel ≤ 1 / 10 ∧
      1 / 66000 ≤ ALo ∧
      βLo' ≤ βLo - (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ∧
      βHi + (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ≤ βHi' ∧
      -(87 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(73 / 8 : ℚ) ∧
      0 ≤ ALo' ∧ AHi' ≤ 1 / 5000 ∧
      (if useWide then
          ALo' ≤ 1 / 66000 ∧ 1 / 8000 ≤ AHi'
        else
          -(83 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(39 / 4 : ℚ) ∧
          ALo' ≤ 1 / 35000 ∧ 1 / 15000 ≤ AHi') ∧
      Wb + (D + VDel) * Zb + 5 / 1000000 ≤ Wb' ∧
      (Zb + 1 / 1000000) + (101 / 100) * AHi' + 5 / 1000000 ≤ Zb' ∧
      (Hb + (D + VDel) * Zb + 5 / 1000000) +
        (Hb + (D + VDel) * Zb + 5 / 1000000) * ((Zb + 1 / 1000000) + 3 * AHi') +
        1 / 100000 ≤ Hb' ∧
      (Pb + 1 / 1000000) + (Hb + (D + VDel) * Zb + 5 / 1000000) + 5 / 1000000 ≤ Pb' ∧
      Wb + 1 / 30000 ≤ VOld' ∧
      2 * (Wb + (D + VDel) * Zb + 5 / 1000000) + 1 / 30000 ≤ VDel') :
    SarsaInv true 0 0 0 0 Wb' Zb' Hb' Pb' βLo' βHi' ALo' AHi' VOld' VDel' (st.step input).1 := by
  rcases hChk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, hAlC, hM1, hM2, hM3, hM4, hM5, hM6⟩
  have hAlpha : ∀ b : Binary32, b.Finite → βLo' ≤ numerical32 b → numerical32 b ≤ βHi' →
      ALo' ≤ numerical32 (Portable.exp b) ∧ numerical32 (Portable.exp b) ≤ AHi' :=
    fun b hbF hLo hHi => by
    cases useWide
    · rw [ite_eq_right Bool.false_ne_true] at hAlC
      have h := beta_interval_alpha_bounds b hbF (le_trans hAlC.1 hLo) (le_trans hHi hAlC.2.1)
      exact ⟨le_trans hAlC.2.2.1 h.2.1, le_trans h.2.2 hAlC.2.2.2⟩
    · rw [ite_eq_left rfl] at hAlC
      have h := beta_wide_alpha_bounds b hbF (le_trans h17 hLo) (le_trans hHi h18)
      exact ⟨le_trans hAlC.1 h.2.1, le_trans h.2.2 hAlC.2⟩
  have hRaw := sarsa_step_from_zeroLatent st input true hF
    Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi'
    hInv hRF hRB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⟨h15, h16⟩ ⟨h17, h18⟩
    hAlpha h19 h20 (fun h => Bool.noConfusion h)
  exact sarsaInv_mono_true hRaw hM1 hM2 hM3 hM4 hM5 hM6

private theorem sarsa_step_false_pack
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (input : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hF : FeatsBounded input.features)
    (Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi'
      Zl' Wb' Zb' Hb' Pb' VOld' VDel' : ℚ)
    (hInv : SarsaInv true 0 0 0 0 Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R)
    (hChk : R ≤ 35 ∧ R + Wb + VOld + 1 / 5000 ≤ D ∧ D ≤ 40 ∧
      0 ≤ Wb ∧ 0 ≤ Zb ∧ 0 ≤ Hb ∧ Wb ≤ 1 / 20 ∧ Zb ≤ 1 / 1000 ∧
      Hb ≤ 1 / 10 ∧ Pb ≤ 1 / 50 ∧ VOld ≤ 1 / 10 ∧ 0 ≤ VDel ∧ VDel ≤ 1 / 10 ∧
      1 / 66000 ≤ ALo ∧
      βLo' ≤ βLo - (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ∧
      βHi + (80 * (D + VDel + 1 / 1000) * Pb + 1 / 10000) ≤ βHi' ∧
      -(87 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(73 / 8 : ℚ) ∧
      -(83 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(39 / 4 : ℚ) ∧
      0 ≤ ALo' ∧ AHi' ≤ 1 / 5000 ∧
      βLo' ≤ -(100 / 10 : ℚ) ∧ -(99 / 10 : ℚ) ≤ βHi' ∧
      ALo' ≤ 1 / 35000 ∧ 1 / 15000 ≤ AHi' ∧
      (101 / 100) * (1 / 15000) * (1 / 16) + 5 / 1000000 ≤ Zl' ∧
      Wb + (D + VDel) * Zb + 5 / 1000000 ≤ Wb' ∧
      (Zb + 1 / 1000000) + (101 / 100) * AHi' + 5 / 1000000 ≤ Zb' ∧
      (Hb + (D + VDel) * Zb + 5 / 1000000) +
        (Hb + (D + VDel) * Zb + 5 / 1000000) * ((Zb + 1 / 1000000) + 3 * AHi') +
        1 / 100000 ≤ Hb' ∧
      (Pb + 1 / 1000000) + (Hb + (D + VDel) * Zb + 5 / 1000000) + 5 / 1000000 ≤ Pb' ∧
      Wb + 1 / 30000 ≤ VOld' ∧
      2 * (Wb + (D + VDel) * Zb + 5 / 1000000) + 1 / 30000 ≤ VDel') :
    SarsaInv false 0 Zl' (1 / 100000) (5 / 1000000) Wb' Zb' Hb' Pb' βLo' βHi' ALo' AHi'
      VOld' VDel' (st.step input).1 := by
  rcases hChk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hZl, hM1, hM2, hM3, hM4, hM5, hM6⟩
  have hRaw := sarsa_step_from_zeroLatent st input false hF
    Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D βLo' βHi' ALo' AHi'
    hInv hRF hRB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⟨h15, h16⟩ ⟨h17, h18⟩
    (fun b hbF hLo hHi =>
      let h := beta_interval_alpha_bounds b hbF (le_trans h19 hLo) (le_trans hHi h20)
      ⟨le_trans h25 h.2.1, le_trans h.2.2 h26⟩)
    h21 h22 (fun _ => ⟨h23, h24, h25, h26⟩)
  exact sarsaInv_mono_false hRaw le_rfl hZl le_rfl le_rfl hM1 hM2 hM3 hM4 hM5 hM6

private theorem sarsa_step_weights_only_pack
    (st : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (input : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hFeats : FeatsBounded input.features)
    (latZero : Bool) (Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel R D WlOut WbOut : ℚ)
    (hInv : SarsaInv latZero Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi ALo AHi VOld VDel st)
    (hRF : input.reward.Finite) (hRB : |numerical32 input.reward| ≤ R)
    (hChk : R ≤ 35 ∧ R + Wl + Wb + VOld + 1 / 5000 ≤ D ∧ D ≤ 40 ∧
      0 ≤ Wl ∧ 0 ≤ Zl ∧ 0 ≤ Wb ∧ Wl ≤ 1 / 10 ∧ Zl ≤ 1 / 100 ∧
      Wb ≤ 1 / 10 ∧ Zb ≤ 1 / 100 ∧ VOld ≤ 1 / 10 ∧ VDel ≤ 1 / 10 ∧
      Wl + (D + VDel) * Zl + 1 / 50000 ≤ WlOut ∧
      Wb + (D + VDel) * Zb + 1 / 50000 ≤ WbOut) :
    (∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32
        (((st.step input).1.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value|
        ≤ WlOut) ∧
    (∀ a : Fin 2,
      |numerical32
        (((st.step input).1.heads.get a).slots.get ⟨16, Nat.lt_succ_self 16⟩).weight.value| ≤
        WbOut) := by
  rcases hChk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hO1, hO2⟩
  have h := sarsa_step_weights_only st input hFeats latZero Wl Zl Hl Pl Wb Zb Hb Pb βLo βHi
    ALo AHi VOld VDel R D hInv hRF hRB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨fun a j => le_trans (h.1 a j) hO1, fun a => le_trans (h.2 a) hO2⟩

private theorem sarsa_step0_inv
    (inp0 : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hF0 : FeatsZeroLatent inp0.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0) :
    SarsaInv true 0 0 0 0 (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
      (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
      ((RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩).step inp0).1 :=
  sarsa_step_true_pack _ inp0 hF0
    0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) 0 0
    0 (1 / 1000) (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000)
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000) (1 / 30000) (5 / 100000)
    false sarsa_initial_inv hR0F hR0 (by decide +kernel)

private theorem perceiving_sarsa_core
    (inp0 inp1 inp2 inp3 : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hF0 : FeatsZeroLatent inp0.features) (hF1 : FeatsZeroLatent inp1.features)
    (hF2 : FeatsBounded inp2.features) (hF3 : FeatsBounded inp3.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hR1F : inp1.reward.Finite) (hR1 : |numerical32 inp1.reward| ≤ 32)
    (hR2F : inp2.reward.Finite) (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hR3F : inp3.reward.Finite) (hR3 : |numerical32 inp3.reward| ≤ 16)
    (st0 st1 st2 st3 st4 : RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hS0 : st0 = RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hS1 : st1 = (st0.step inp0).1) (hS2 : st2 = (st1.step inp1).1)
    (hS3 : st3 = (st2.step inp2).1) (hS4 : st4 = (st3.step inp3).1) :
    (∀ st ∈ [st0, st1, st2, st3], ∀ a : Fin 2, ∀ j : Fin 16,
      let w := ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st2.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st2.predictAllCosted feats).val.get a)| ≤ 3 / 1000) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st4.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st4.predictAllCosted feats).val.get a)| ≤ 8 / 1000) := by
  have h0 : SarsaInv true 0 0 0 0 0 0 0 0 (-(100 / 10)) (-(99 / 10))
      (1 / 35000) (1 / 15000) 0 0 st0 := hS0 ▸ sarsa_initial_inv
  have h1 := hS1 ▸ hS0 ▸ sarsa_step0_inv inp0 hF0 hR0F hR0
  have h2 := hS2 ▸ sarsa_step_true_pack st1 inp1 hF1
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
    (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
    32 33 (-(1004 / 100)) (-(986 / 100)) (1 / 35000) (1 / 15000)
    (27 / 10000) (16 / 100000) (27 / 10000) (27 / 10000) (4 / 100000) (54 / 10000)
    false h1 hR1F hR1 (by decide +kernel)
  have h3 := hS3 ▸ sarsa_step_false_pack st2 inp2 hF2
    (27 / 10000) (16 / 100000) (27 / 10000) (27 / 10000)
    (-(1004 / 100)) (-(986 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (54 / 10000)
    0 (3 / 1000) (-(1005 / 100)) (-(985 / 100)) (1 / 35000) (1 / 15000)
    (1 / 100000) (28 / 10000) (25 / 100000) (28 / 10000) (56 / 10000) (28 / 10000) (55 / 10000)
    h2 hR2F hR2 (by decide +kernel)
  have h4 := hS4 ▸ sarsa_step_weights_only_pack st3 inp3 hF3 false
    0 (1 / 100000) (1 / 100000) (5 / 1000000)
    (28 / 10000) (25 / 100000) (28 / 10000) (56 / 10000)
    (-(1005 / 100)) (-(985 / 100)) (1 / 35000) (1 / 15000) (28 / 10000) (55 / 10000)
    16 17 (2 / 10000) (71 / 10000) h3 hR3F hR3 (by decide +kernel)
  refine ⟨?_, ?_, ?_⟩
  · intro st hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact sarsaInv_zeroLatentWeights h0
    · exact sarsaInv_zeroLatentWeights h1
    · exact sarsaInv_zeroLatentWeights h2
    · exact sarsaInv_zeroLatentWeights h3
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st2 feats hFB 0 (27 / 10000) le_rfl (by decide +kernel)
      (by decide +kernel)
      (fun b j => by have := (sarsaInv_zeroLatentWeights h2 b j).2; rw [this, abs_zero])
      (fun b => (h2.biasSlot b).1) a
    exact ⟨hP.1, le_trans hP.2 (by decide +kernel)⟩
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st4 feats hFB (2 / 10000) (71 / 10000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h4.1 h4.2 a
    exact ⟨hP.1, le_trans hP.2 (by decide +kernel)⟩

theorem perceiving_sarsa_t0_to_t4
    (inp0 inp1 inp2 inp3 : ControlStepInput 17 ⟨2, by decide⟩)
    (hF0 : FeatsZeroLatent inp0.features) (hF1 : FeatsZeroLatent inp1.features)
    (hF2 : FeatsBounded inp2.features) (hF3 : FeatsBounded inp3.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hR1F : inp1.reward.Finite) (hR1 : |numerical32 inp1.reward| ≤ 32)
    (hR2F : inp2.reward.Finite) (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hR3F : inp3.reward.Finite) (hR3 : |numerical32 inp3.reward| ≤ 16) :
    let st0 := RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩
    let st1 := (st0.step inp0).1
    let st2 := (st1.step inp1).1
    let st3 := (st2.step inp2).1
    let st4 := (st3.step inp3).1
    (∀ st ∈ [st0, st1, st2, st3], ∀ a : Fin 2, ∀ j : Fin 16,
      let w := ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st2.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st2.predictAllCosted feats).val.get a)| ≤ 3 / 1000) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st4.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st4.predictAllCosted feats).val.get a)| ≤ 8 / 1000) :=
  perceiving_sarsa_core inp0 inp1 inp2 inp3 hF0 hF1 hF2 hF3 hR0F hR0 hR1F hR1 hR2F hR2 hR3F hR3
    _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem regimeShift_sarsa_core
    (inp0 inp1 inp2 inp3 inp4 inp5 : ControlStepInput 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hF0 : FeatsZeroLatent inp0.features) (hF1 : FeatsZeroLatent inp1.features)
    (hF2 : FeatsZeroLatent inp2.features) (hF3 : FeatsZeroLatent inp3.features)
    (hF4 : FeatsZeroLatent inp4.features) (hF5 : FeatsZeroLatent inp5.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hR1F : inp1.reward.Finite) (hR1 : |numerical32 inp1.reward| ≤ 1)
    (hR2F : inp2.reward.Finite) (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hR3F : inp3.reward.Finite) (hR3 : |numerical32 inp3.reward| ≤ 16)
    (hR4F : inp4.reward.Finite) (hR4 : |numerical32 inp4.reward| ≤ 0)
    (hR5F : inp5.reward.Finite) (hR5 : |numerical32 inp5.reward| ≤ 0)
    (st0 st1 st2 st3 st4 st5 st6 :
      RealSwiftSarsaState defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hS0 : st0 = RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, Nat.zero_lt_succ 1⟩)
    (hS1 : st1 = (st0.step inp0).1) (hS2 : st2 = (st1.step inp1).1)
    (hS3 : st3 = (st2.step inp2).1) (hS4 : st4 = (st3.step inp3).1)
    (hS5 : st5 = (st4.step inp4).1) (hS6 : st6 = (st5.step inp5).1) :
    (∀ st ∈ [st0, st1, st2, st3, st4, st5], ∀ a : Fin 2, ∀ j : Fin 16,
      let w := ((st.heads.get a).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st2.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st2.predictAllCosted feats).val.get a)| ≤ 3 / 10000) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st6.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st6.predictAllCosted feats).val.get a)| ≤ 5 / 1000) := by
  have h0 : SarsaInv true 0 0 0 0 0 0 0 0 (-(100 / 10)) (-(99 / 10))
      (1 / 35000) (1 / 15000) 0 0 st0 := hS0 ▸ sarsa_initial_inv
  have h1 := hS1 ▸ hS0 ▸ sarsa_step0_inv inp0 hF0 hR0F hR0
  have h2 := hS2 ▸ sarsa_step_true_pack st1 inp1 hF1
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
    (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
    1 2 (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000)
    (18 / 100000) (16 / 100000) (20 / 100000) (21 / 100000) (4 / 100000) (38 / 100000)
    false h1 hR1F hR1 (by decide +kernel)
  have h3 := hS3 ▸ sarsa_step_true_pack st2 inp2 hF2
    (18 / 100000) (16 / 100000) (20 / 100000) (21 / 100000)
    (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (38 / 100000)
    0 (1 / 1000) (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000)
    (19 / 100000) (24 / 100000) (22 / 100000) (43 / 100000) (22 / 100000) (41 / 100000)
    false h2 hR2F hR2 (by decide +kernel)
  have h4 := hS4 ▸ sarsa_step_true_pack st3 inp3 hF3
    (19 / 100000) (24 / 100000) (22 / 100000) (43 / 100000)
    (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000) (22 / 100000) (41 / 100000)
    16 17 (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000)
    (43 / 10000) (38 / 100000) (44 / 10000) (48 / 10000) (23 / 100000) (86 / 10000)
    true h3 hR3F hR3 (by decide +kernel)
  have h5 := hS5 ▸ sarsa_step_true_pack st4 inp4 hF4
    (43 / 10000) (38 / 100000) (44 / 10000) (48 / 10000)
    (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000) (23 / 100000) (86 / 10000)
    0 (1 / 100) (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000)
    (44 / 10000) (52 / 100000) (45 / 10000) (93 / 10000) (44 / 10000) (87 / 10000)
    true h4 hR4F hR4 (by decide +kernel)
  have h6 := hS6 ▸ sarsa_step_weights_only_pack st5 inp5 (featsZeroLatent_bounded hF5) true
    0 0 0 0 (44 / 10000) (52 / 100000) (45 / 10000) (93 / 10000)
    (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000) (44 / 10000) (87 / 10000)
    0 (1 / 100) (1 / 50000) (45 / 10000) h5 hR5F hR5 (by decide +kernel)
  refine ⟨?_, ?_, ?_⟩
  · intro st hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sarsaInv_zeroLatentWeights h0
    · exact sarsaInv_zeroLatentWeights h1
    · exact sarsaInv_zeroLatentWeights h2
    · exact sarsaInv_zeroLatentWeights h3
    · exact sarsaInv_zeroLatentWeights h4
    · exact sarsaInv_zeroLatentWeights h5
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st2 feats hFB 0 (18 / 100000) le_rfl (by decide +kernel)
      (by decide +kernel)
      (fun b j => by have := (sarsaInv_zeroLatentWeights h2 b j).2; rw [this, abs_zero])
      (fun b => (h2.biasSlot b).1) a
    exact ⟨hP.1, le_trans hP.2 (by decide +kernel)⟩
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st6 feats hFB (1 / 50000) (45 / 10000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h6.1 h6.2 a
    exact ⟨hP.1, le_trans hP.2 (by decide +kernel)⟩

theorem regimeShift_sarsa_t0_to_t6
    (inp0 inp1 inp2 inp3 inp4 inp5 : ControlStepInput 17 ⟨2, by decide⟩)
    (hF0 : FeatsZeroLatent inp0.features) (hF1 : FeatsZeroLatent inp1.features)
    (hF2 : FeatsZeroLatent inp2.features) (hF3 : FeatsZeroLatent inp3.features)
    (hF4 : FeatsZeroLatent inp4.features) (hF5 : FeatsZeroLatent inp5.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hR1F : inp1.reward.Finite) (hR1 : |numerical32 inp1.reward| ≤ 1)
    (hR2F : inp2.reward.Finite) (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hR3F : inp3.reward.Finite) (hR3 : |numerical32 inp3.reward| ≤ 16)
    (hR4F : inp4.reward.Finite) (hR4 : |numerical32 inp4.reward| ≤ 0)
    (hR5F : inp5.reward.Finite) (hR5 : |numerical32 inp5.reward| ≤ 0) :
    let st0 := RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩
    let st1 := (st0.step inp0).1
    let st2 := (st1.step inp1).1
    let st3 := (st2.step inp2).1
    let st4 := (st3.step inp3).1
    let st5 := (st4.step inp4).1
    let st6 := (st5.step inp5).1
    (∀ st ∈ [st0, st1, st2, st3, st4, st5], ∀ a : Fin 2, ∀ j : Fin 16,
      let w := ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st2.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st2.predictAllCosted feats).val.get a)| ≤ 3 / 10000) ∧
    (∀ feats : Vector Binary32 17, FeatsBounded feats → ∀ a : Fin 2,
      ((st6.predictAllCosted feats).val.get a).Finite ∧
      |numerical32 ((st6.predictAllCosted feats).val.get a)| ≤ 5 / 1000) :=
  regimeShift_sarsa_core inp0 inp1 inp2 inp3 inp4 inp5 hF0 hF1 hF2 hF3 hF4 hF5
    hR0F hR0 hR1F hR1 hR2F hR2 hR3F hR3 hR4F hR4 hR5F hR5
    _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

theorem zeroBiasFeatures_featsZeroLatent : FeatsZeroLatent (zeroBiasFeatures probeCfg) :=
  ⟨fun j => by
    have h0 := zeroBiasFeatures_latent_zero probeCfg j
    refine ⟨h0.symm ▸ binary32_zero_finite, ?_⟩
    change numerical32
      ((zeroBiasFeatures probeCfg).get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0
    rw [h0]; exact binary32_zero_numerical,
   zeroBiasFeatures_bias_one probeCfg⟩

theorem encodeAndForward_controlFeats_bounded {maxTokens maxScalars : Nat}
    (s : State probeCfg) (obs : StructuredObs maxTokens maxScalars) :
    FeatsBounded (encodeAndForwardCosted probeCfg s obs).val.controlFeats := by
  rw [encodeAndForward_controlFeats_eq]
  have hB := buildControlFeatures_bounded probeCfg rfl
    (encodeAndForwardCosted probeCfg s obs).val.zLatent
  have hEq : (Vector.ofFn fun i : Fin 17 =>
      (buildControlFeatures probeCfg (encodeAndForwardCosted probeCfg s obs).val.zLatent).get
        ⟨i.val, i.isLt⟩) =
      buildControlFeatures probeCfg (encodeAndForwardCosted probeCfg s obs).val.zLatent := by
    apply Vector.ext; intro i hi
    rw [Vector.getElem_ofFn]; rfl
  rwa [hEq] at hB

theorem sarsa_step_eps_eq {cfg : RealSwiftSarsaConfig} {d : Nat} {maxA : Word.Count}
    (s : RealSwiftSarsaState cfg d maxA) (inp : ControlStepInput d maxA) :
    (s.step inp).1.epsilon = s.epsilon := by
  simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
    CostedWith.bind_val, CostedWith.op_val]

end AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
