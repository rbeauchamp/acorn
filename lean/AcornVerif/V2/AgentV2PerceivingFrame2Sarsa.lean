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

theorem sarsa_initial_inv :
    SarsaInv true 0 0 0 0 0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) 0 0
      (RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩) := by
  have hSlot := sarsa_initial_slot_eq defaultSarsaConfig 17 ⟨2, by decide⟩
  refine ⟨fun a j => ?_, fun a => ?_, ?_, ?_⟩
  · simp only [↓reduceIte]; rw [hSlot a ⟨j.val, by omega⟩]; exact slot_initial_zeroSlot
  · rw [hSlot a ⟨16, by decide⟩]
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
  have hB := dotReduce32_split17_bound
    (fun idx : Fin 17 =>
      (Conversion.widen ((st.heads.get a).slots.get idx).weight.value).mul
        (Conversion.widen (feats.get idx)))
    (Wl / 16 + 1 / 10000000) (Wb + 1 / 10000000)
    (by linarith only [hWlNN]) (by linarith only [hWbNN])
    (fun j => by
      have hFj := hFeats.1 j
      have hWFin := ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.legal.1
      have hP : |numerical64 (Conversion.widen
            ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value) *
          numerical64 (Conversion.widen (feats.get ⟨j.val, by omega⟩))| ≤ Wl / 16 := by
        rw [numerical_widen_exact _ hWFin, numerical_widen_exact _ hFj.1, abs_mul]
        have h1 := mul_le_mul (hLatW a j) hFj.2 (abs_nonneg _) hWlNN; linarith only [h1]
      have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hWFin)
        (Conversion.widen_finite _ hFj.1) (le_trans hP (by linarith only [hTot, hWbNN]))
      exact ⟨hM.1, by linarith only [q_abs_le_of_sub hM.2 hP]⟩)
    (by
      have hWFin := ((st.heads.get a).slots.get ⟨16, by decide⟩).weight.legal.1
      have hP : |numerical64 (Conversion.widen
            ((st.heads.get a).slots.get ⟨16, by decide⟩).weight.value) *
          numerical64 (Conversion.widen (feats.get ⟨16, by decide⟩))| ≤ Wb := by
        rw [hFeats.2, numerical_widen_exact _ hWFin,
          numerical_widen_exact _ binary32_one_finite, binary32_one_numerical, mul_one]
        exact hBiasW a
      have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hWFin)
        (Conversion.widen_finite _ (hFeats.2 ▸ binary32_one_finite))
        (le_trans hP (by linarith only [hTot, hWlNN]))
      exact ⟨hM.1, by linarith only [q_abs_le_of_sub hM.2 hP]⟩)
    (by linarith only [hTot])
  exact ⟨hB.1, by linarith only [hB.2]⟩

private theorem rateSum_bound_aux {cfg : RealSwiftTdConfig}
    (head : RealSwiftTdState cfg 17)
    (feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (hLatA : ∀ j : Fin 16,
      (head.slots.get ⟨j.val, by omega⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨j.val, by omega⟩).alpha ∧
      numerical32 (head.slots.get ⟨j.val, by omega⟩).alpha ≤ 1 / 5000)
    (hBiasA : (head.slots.get ⟨16, by decide⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨16, by decide⟩).alpha ∧
      numerical32 (head.slots.get ⟨16, by decide⟩).alpha ≤ 1 / 5000) :
    (head.rateSumCosted feats).val.Finite ∧
      0 ≤ numerical32 (head.rateSumCosted feats).val ∧
      numerical32 (head.rateSumCosted feats).val ≤ 1 / 1000 := by
  unfold RealSwiftTdState.rateSumCosted
  let term : Fin 17 → Binary64 := fun idx =>
    let f := Conversion.widen (feats.get idx)
    (Conversion.widen (head.slots.get idx).alpha).mul (f.mul f)
  have hTerm : ∀ j : Fin 16,
      (term ⟨j.val, by omega⟩).Finite ∧ 0 ≤ numerical64 (term ⟨j.val, by omega⟩) ∧
      numerical64 (term ⟨j.val, by omega⟩) ≤ 1 / 100000 := fun j => by
    have hFj := hFeats.1 j; have hAj := hLatA j
    have hSqP : |numerical64 (Conversion.widen (feats.get ⟨j.val, by omega⟩)) *
        numerical64 (Conversion.widen (feats.get ⟨j.val, by omega⟩))| ≤ 1 / 256 := by
      rw [numerical_widen_exact _ hFj.1, abs_mul]
      have h1 := mul_le_mul hFj.2 hFj.2 (abs_nonneg _) (by norm_num); linarith only [h1]
    have hSq := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hFj.1)
      (Conversion.widen_finite _ hFj.1) (le_trans hSqP (by norm_num))
    have hSq0 : 0 ≤ numerical64 ((Conversion.widen (feats.get ⟨j.val, by omega⟩)).mul
        (Conversion.widen (feats.get ⟨j.val, by omega⟩))) := by
      have hR := binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hFj.1)
        (Conversion.widen_finite _ hFj.1) hSq.1
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary64]
        exact roundNearestEven_mono Format.binary64 (by rw [← sq]; exact sq_nonneg _))
    have hSqU : numerical64 ((Conversion.widen (feats.get ⟨j.val, by omega⟩)).mul
        (Conversion.widen (feats.get ⟨j.val, by omega⟩))) ≤ 1 / 200 := by
      have h1 := (abs_le.mp (q_abs_le_of_sub hSq.2 hSqP)).2; linarith only [h1]
    have hMP : |numerical64 (Conversion.widen (head.slots.get ⟨j.val, by omega⟩).alpha) *
        numerical64 ((Conversion.widen (feats.get ⟨j.val, by omega⟩)).mul
          (Conversion.widen (feats.get ⟨j.val, by omega⟩)))| ≤ 1 / 1000000 := by
      rw [numerical_widen_exact _ hAj.1, abs_mul, abs_of_nonneg hAj.2.1, abs_of_nonneg hSq0]
      have h1 := mul_le_mul hAj.2.2 hSqU hSq0 (by norm_num); linarith only [h1]
    have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hAj.1) hSq.1
      (le_trans hMP (by norm_num))
    have hM0 : 0 ≤ numerical64 (term ⟨j.val, by omega⟩) := by
      have hR := binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hAj.1) hSq.1 hM.1
      have hW0 : 0 ≤ numerical64
          (Conversion.widen (head.slots.get ⟨j.val, by omega⟩).alpha) := by
        rw [numerical_widen_exact _ hAj.1]; exact hAj.2.1
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_zero]; change _ ≤ (numerical64 _ : ℝ); rw [hR,
          ← roundNearestEven_zero Format.binary64]
        exact roundNearestEven_mono Format.binary64 (by
          have h := q_le_to_r (mul_nonneg hW0 hSq0); push_cast at h ⊢; exact h))
    have hMU : numerical64 (term ⟨j.val, by omega⟩) ≤ 1 / 100000 := by
      have h1 := (abs_le.mp (q_abs_le_of_sub hM.2 hMP)).2; linarith only [h1]
    exact ⟨hM.1, hM0, hMU⟩
  have hBiasT : (term ⟨16, by decide⟩).Finite ∧
      0 ≤ numerical64 (term ⟨16, by decide⟩) ∧
      numerical64 (term ⟨16, by decide⟩) ≤ 1 / 4000 := by
    dsimp only [term]; rw [hFeats.2]
    have h1F : (Conversion.widen Binary32.one).Finite :=
      Conversion.widen_finite _ binary32_one_finite
    have h1N : numerical64 (Conversion.widen Binary32.one) = 1 := by
      rw [numerical_widen_exact _ binary32_one_finite, binary32_one_numerical]
    have hSqP1 : |numerical64 (Conversion.widen Binary32.one) *
        numerical64 (Conversion.widen Binary32.one)| ≤ 1 := by rw [h1N]; norm_num
    have hSq := binary64_mul_finite_error _ _ h1F h1F (le_trans hSqP1 (by norm_num))
    have hSq0 : 0 ≤ numerical64
        ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one)) := by
      have hR := binary64_mul_roundNearestEven _ _ h1F h1F hSq.1
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary64]
        exact roundNearestEven_mono Format.binary64 (by rw [h1N]; norm_num))
    have hSqU : numerical64
        ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one)) ≤ 11 / 10 := by
      have h1 := (abs_le.mp (q_abs_le_of_sub hSq.2 hSqP1)).2; linarith only [h1]
    have hMP : |numerical64 (Conversion.widen (head.slots.get ⟨16, by decide⟩).alpha) *
        numerical64 ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one))| ≤
        11 / 50000 := by
      rw [numerical_widen_exact _ hBiasA.1, abs_mul, abs_of_nonneg hBiasA.2.1, abs_of_nonneg hSq0]
      have h1 := mul_le_mul hBiasA.2.2 hSqU hSq0 (by norm_num); linarith only [h1]
    have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hBiasA.1) hSq.1
      (le_trans hMP (by norm_num))
    have hM0 : 0 ≤ numerical64 ((Conversion.widen (head.slots.get ⟨16, by decide⟩).alpha).mul
        ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one))) := by
      have hR := binary64_mul_roundNearestEven _ _ (Conversion.widen_finite _ hBiasA.1) hSq.1 hM.1
      have hW0 : 0 ≤ numerical64
          (Conversion.widen (head.slots.get ⟨16, by decide⟩).alpha) := by
        rw [numerical_widen_exact _ hBiasA.1]; exact hBiasA.2.1
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary64]
        exact roundNearestEven_mono Format.binary64 (by
          have h := q_le_to_r (mul_nonneg hW0 hSq0); push_cast at h ⊢; exact h))
    have hMU : numerical64 ((Conversion.widen (head.slots.get ⟨16, by decide⟩).alpha).mul
        ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one))) ≤ 1 / 4000 := by
      have h1 := (abs_le.mp (q_abs_le_of_sub hM.2 hMP)).2; linarith only [h1]
    exact ⟨hM.1, hM0, hMU⟩
  have hB := dotReduce32_split17_bound term (1 / 100000) (1 / 4000) (by norm_num) (by norm_num)
    (fun j => ⟨(hTerm j).1, by rw [abs_of_nonneg (hTerm j).2.1]; exact (hTerm j).2.2⟩)
    ⟨hBiasT.1, by rw [abs_of_nonneg hBiasT.2.1]; exact hBiasT.2.2⟩ (by norm_num)
  have hNN := dotReduce32_split17_nonneg term (1 / 100000) (1 / 4000) (by norm_num) (by norm_num)
    hTerm hBiasT (by norm_num)
  exact ⟨hB.1, hNN, by have := (abs_le.mp hB.2).2; linarith only [this]⟩

private theorem vecDot_bound_aux (vals feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (B : ℚ) (hBNN : 0 ≤ B) (hBLe : B ≤ 1 / 2)
    (hVals : ∀ idx : Fin 17, (vals.get idx).Finite ∧ |numerical32 (vals.get idx)| ≤ B) :
    let res := (dotReduce32Costed fun idx =>
      (Conversion.widen (vals.get idx)).mul (Conversion.widen (feats.get idx))).val
    res.Finite ∧ |numerical32 res| ≤ 2 * B + 1 / 30000 := by
  let term : Fin 17 → Binary64 := fun idx =>
    (Conversion.widen (vals.get idx)).mul (Conversion.widen (feats.get idx))
  have hB := dotReduce32_split17_bound term (B / 16 + 1 / 10000000) (B + 1 / 10000000)
    (by linarith only [hBNN]) (by linarith only [hBNN])
    (fun j => by
      have hFj := hFeats.1 j; have hVj := hVals ⟨j.val, by omega⟩
      have hP : |numerical64 (Conversion.widen (vals.get ⟨j.val, by omega⟩)) *
          numerical64 (Conversion.widen (feats.get ⟨j.val, by omega⟩))| ≤ B / 16 := by
        rw [numerical_widen_exact _ hVj.1, numerical_widen_exact _ hFj.1, abs_mul]
        have h1 := mul_le_mul hVj.2 hFj.2 (abs_nonneg _) hBNN; linarith only [h1]
      have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hVj.1)
        (Conversion.widen_finite _ hFj.1) (le_trans hP (by linarith only [hBLe]))
      exact ⟨hM.1, by linarith only [q_abs_le_of_sub hM.2 hP]⟩)
    (by
      have hVb := hVals ⟨16, by decide⟩
      have hP : |numerical64 (Conversion.widen (vals.get ⟨16, by decide⟩)) *
          numerical64 (Conversion.widen (feats.get ⟨16, by decide⟩))| ≤ B := by
        rw [hFeats.2, numerical_widen_exact _ hVb.1,
          numerical_widen_exact _ binary32_one_finite, binary32_one_numerical, mul_one]
        exact hVb.2
      have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hVb.1)
        (Conversion.widen_finite _ (hFeats.2 ▸ binary32_one_finite))
        (le_trans hP (by linarith only [hBLe]))
      exact ⟨hM.1, by linarith only [q_abs_le_of_sub hM.2 hP]⟩)
    (by linarith only [hBLe])
  exact ⟨hB.1, by linarith only [hB.2]⟩

private theorem secondLoop_noOvershoot_and_scale_one
    (head : RealSwiftTdState defaultControlConfig 17)
    (feats : Vector Binary32 17) (hFeats : FeatsBounded feats)
    (Z W : ℚ) (hZNN : 0 ≤ Z) (hZLe : Z ≤ 1 / 500) (hWNN : 0 ≤ W) (hWLe : W ≤ 1 / 2)
    (hLatA : ∀ j : Fin 16,
      (head.slots.get ⟨j.val, by omega⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨j.val, by omega⟩).alpha ∧
      numerical32 (head.slots.get ⟨j.val, by omega⟩).alpha ≤ 1 / 5000)
    (hBiasA : (head.slots.get ⟨16, by decide⟩).alpha.Finite ∧
      0 ≤ numerical32 (head.slots.get ⟨16, by decide⟩).alpha ∧
      numerical32 (head.slots.get ⟨16, by decide⟩).alpha ≤ 1 / 5000)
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
    linarith only [hTauB.2.1]
  have hEta := defaultEta_bounds
  have hEtaNotLt : defaultControlConfig.eta.less (head.rateSumCosted feats).val = false := by
    rw [numerical32_less _ _ hEta.1 hTauB.1, decide_eq_false_iff_not]
    linarith only [hEta.2.1, hTauB.2.2]
  have hTDot : (head.traceDotCosted feats).val.Finite ∧
      |numerical32 (head.traceDotCosted feats).val| ≤ 2 * Z + 1 / 30000 := by
    let vZ : Vector Binary32 17 := Vector.ofFn fun i : Fin 17 => (head.slots.get i).z.value
    have hV := vecDot_bound_aux vZ feats hFeats Z hZNN (by linarith only [hZLe]) (fun idx => by
      have hG : vZ.get idx = (head.slots.get idx).z.value := Vector.getElem_ofFn idx.isLt
      rw [hG]; exact ⟨(head.slots.get idx).z.legal.1, hAllZ idx⟩)
    have hEq : (head.traceDotCosted feats).val = (dotReduce32Costed fun idx =>
        (Conversion.widen (vZ.get idx)).mul (Conversion.widen (feats.get idx))).val :=
      congrArg (fun f => (dotReduce32Costed f).val) (funext fun idx => by
        have hG : vZ.get idx = (head.slots.get idx).z.value := Vector.getElem_ofFn idx.isLt
        rw [hG])
    rw [hEq]; exact hV
  have hSatT : defaultControlConfig.valueBound.range.saturate (head.traceDotCosted feats).val =
      (head.traceDotCosted feats).val := by
    have hV1024 := value1024_upper
    have hLoN : numerical32 defaultControlConfig.valueBound.range.lower = -1024 := by
      have hW : (⟨0xc4800000⟩ : Binary32).Finite ∧ numerical32 ⟨0xc4800000⟩ = -1024 :=
        ⟨by decide, by change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024; norm_num⟩
      have hEq : defaultControlConfig.valueBound.range.lower = ⟨0xc4800000⟩ := by decide
      rw [hEq]; exact hW.2
    have hAbs := abs_le.mp hTDot.2
    exact defaultControlConfig.valueBound.range.saturate_identity _ ⟨hTDot.1,
      (numerical32_order _ _ defaultControlConfig.valueBound.range.lowerFinite hTDot.1).mp
        (by rw [hLoN]; linarith only [hAbs.1, hZLe]),
      (numerical32_order _ _ hTDot.1 defaultControlConfig.valueBound.range.upperFinite).mp
        (by rw [hV1024]; linarith only [hAbs.2, hZLe])⟩
  have hOST := b32_sub_abs .one (head.traceDotCosted feats).val 1 (2 * Z + 1 / 30000)
    binary32_one_finite hTDot.1 (by rw [binary32_one_numerical]; norm_num) hTDot.2
    (by linarith only [hZLe])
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
    by rw [hSatT]; linarith only [hOST.2, hZLe], hVD.1, hVD.2⟩
  · simp only [hTauB.1, decide_true, Bool.not_true, hNotLt0, hEtaNotLt, Bool.or_self]
  · simp only [hTauB.1, decide_true, Bool.not_true, hNotLt0, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hEtaNotLt, defaultEta_div_self]
    exact Acorn.Poly.unitInterval.saturate_identity .one (by decide)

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
    (by linarith only [hWbLe])
    (fun a j => by
      have hZ := hInv.latSlots a j; simp only [↓reduceIte] at hZ; rw [hZ.1, abs_zero])
    (fun a => (hInv.biasSlot a).1)
  let boot := maskedExpectedValue (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon
  have hBoot := maskedExpectedValue_bound (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon (Wb + 1 / 30000) (fun a => ⟨(hPred a).1, by
      have := (hPred a).2; linarith only [this]⟩)
  have hTD := tdError_bounded input.reward input.gamma boot st.vOld.value R (Wb + 1 / 30000) VOld
    hRF hRB (by linarith only [hRLe]) hBoot.1 hBoot.2 (by linarith only [hWbLe])
    st.vOld.legal.1 hInv.vOldBound (by linarith only [hVOldLe])
  have hTD_D : |numerical32 (tdError input.reward input.gamma boot st.vOld.value)| ≤ D := by
    linarith only [hTD.2, hDGe]
  have hDec := decay_unit_bounds .retrace input.gamma defaultControlConfig.lambda.value
    input.targetProb input.behaviorProb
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
  have hFirstLat : ∀ a : Fin 2, ∀ j : Fin 16,
      ZeroSlot ((credited.get a).slots.get ⟨j.val, by omega⟩) := fun a j => by
    let hA : RealSwiftTdState defaultControlConfig 17 := st.heads.get a
    have hGet : credited.get a = (hA.firstLoopCosted delta st.vDelta.value decay .one).val :=
      sarsa_vec_get_map _ st.heads a
    rw [hGet, firstLoopCosted_slot_get]
    have hZ := hInv.latSlots a j; simp only [↓reduceIte] at hZ
    exact firstLoopSlot_preserves_zeroSlot delta st.vDelta.value decay hTD.1
      (le_trans hTD_D hDLe) st.vDelta.legal.1
      (le_trans hInv.vDeltaBound (by linarith only [hVDelLe])) hDec.1 _ hZ
  have hFirstBias : ∀ a : Fin 2,
      BoundedSlot Wb1 Zb1 Hb1 Pb1 βLo' βHi' ALo' AHi'
        ((credited.get a).slots.get ⟨16, by decide⟩) := fun a => by
    let hA : RealSwiftTdState defaultControlConfig 17 := st.heads.get a
    have hGet : credited.get a = (hA.firstLoopCosted delta st.vDelta.value decay .one).val :=
      sarsa_vec_get_map _ st.heads a
    rw [hGet, firstLoopCosted_slot_get]
    exact firstLoopSlot_bounded delta st.vDelta.value decay Wb Zb Hb Pb βLo βHi ALo AHi
      D VDel βLo' βHi' ALo' AHi' hTD.1 hTD_D hDLe st.vDelta.legal.1 hInv.vDeltaBound
      (by linarith only [hVDelLe]) hDec.1 hDec.2.1 hDec.2.2 _ (hInv.biasSlot a)
      (by linarith only [hWbLe]) (by linarith only [hZbLe]) (by linarith only [hHbLe])
      (by linarith only [hPbLe]) hALoPos hBetaShift hBetaInWide hNextAlpha
  have hAHi'NN : 0 ≤ AHi' := le_trans hALo'NN
    (le_trans (hFirstBias input.action).2.2.2.2.2.2.2.2.2.2.2.1
      (hFirstBias input.action).2.2.2.2.2.2.2.2.2.2.2.2)
  have hWb1NN : 0 ≤ Wb1 := by
    have : 0 ≤ (D + VDel) * Zb :=
      mul_nonneg (by linarith only [le_trans (abs_nonneg _) hTD_D, hVDelNN]) hZbNN
    dsimp only [Wb1]; linarith only [hWbNN, this]
  have hWb1Le : Wb1 ≤ 1 / 2 := by
    dsimp only [Wb1]; nlinarith only [hWbLe, hDLe, hVDelLe, hZbLe, hZbNN, hVDelNN]
  have hZb1Le : Zb1 ≤ 1 / 500 := by dsimp only [Zb1]; linarith only [hZbLe]
  have hHb1NN : 0 ≤ Hb1 := by
    have : 0 ≤ (D + VDel) * Zb :=
      mul_nonneg (by linarith only [le_trans (abs_nonneg _) hTD_D, hVDelNN]) hZbNN
    dsimp only [Hb1]; linarith only [hHbNN, this]
  have hHb1Le : Hb1 ≤ 1 / 2 := by
    dsimp only [Hb1]; nlinarith only [hHbLe, hDLe, hVDelLe, hZbLe, hZbNN, hVDelNN]
  have hPb1Le : Pb1 ≤ 1 / 20 := by dsimp only [Pb1]; linarith only [hPbLe]
  have hSec := secondLoop_noOvershoot_and_scale_one (credited.get input.action) input.features hFB
    Zb1 Wb1 (by dsimp only [Zb1]; linarith only [hZbNN]) hZb1Le hWb1NN hWb1Le
    (fun j => by
      have hZ := hFirstLat input.action j; have hA := defaultAlpha_interval
      rw [hZ.2.2.1]; exact ⟨hA.1, by linarith only [hA.2.1], by linarith only [hA.2.2]⟩)
    (by
      have hB := hFirstBias input.action
      have hAF : ((credited.get input.action).slots.get ⟨16, by decide⟩).alpha.Finite := by
        rw [((credited.get input.action).slots.get ⟨16, by decide⟩).alphaEq]
        exact (beta_wide_alpha_bounds _
          ((credited.get input.action).slots.get ⟨16, by decide⟩).beta.legal.1
          (le_trans hBetaInWide.1 hB.2.2.2.2.2.2.2.2.2.1)
          (le_trans hB.2.2.2.2.2.2.2.2.2.2.1 hBetaInWide.2)).1
      exact ⟨hAF, le_trans hALo'NN hB.2.2.2.2.2.2.2.2.2.2.2.1,
        le_trans hB.2.2.2.2.2.2.2.2.2.2.2.2 hAHi'Le⟩)
    (fun idx => by
      by_cases hLt : idx.val < 16
      · have hZ := hFirstLat input.action ⟨idx.val, hLt⟩
        rw [hZ.2.2.2.1, abs_zero]; dsimp only [Zb1]; linarith only [hZbNN]
      · have hIsLt := idx.isLt
        have h16 : idx = ⟨16, by decide⟩ := Fin.ext (show idx.val = 16 by omega)
        rw [h16]; exact (hFirstBias input.action).2.1)
    (fun idx => by
      by_cases hLt : idx.val < 16
      · have hZ := hFirstLat input.action ⟨idx.val, hLt⟩
        rw [hZ.2.2.2.2.2.2.2.2.2.2, abs_zero]; exact hWb1NN
      · have hIsLt := idx.isLt
        have h16 : idx = ⟨16, by decide⟩ := Fin.ext (show idx.val = 16 by omega)
        rw [h16]; exact (hFirstBias input.action).2.2.2.2.2.2.2.2.1)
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
        ⟨16, by decide⟩) := by
    rw [hSecSlot ⟨16, by decide⟩]
    have hB := secondLoopSlot_bounded _ (input.features.get ⟨16, by decide⟩)
      Wb1 Zb1 Hb1 Pb1 βLo' βHi' ALo' AHi' 1 hSec.2.2.1 hSec.2.2.2.1
      (hFB.2 ▸ binary32_one_finite) (by rw [hFB.2, binary32_one_numerical]; norm_num) (le_refl 1)
      _ (hFirstBias input.action) hZb1Le hHb1Le hPb1Le hBetaInWide hALo'NN hAHi'Le
    simpa only [mul_one] using hB
  have hSet : ∀ a : Fin 2,
      ((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a) =
      if a.val = input.action.val then
        ((credited.get input.action).secondLoopCosted input.features).val.1
      else credited.get a := fun a => by
    by_cases hE : a.val = input.action.val
    · simp only [hE, ↓reduceIte]; exact sarsa_vec_get_set_eq credited input.action a _ hE
    · simp only [hE, ↓reduceIte]; exact sarsa_vec_get_set_ne credited input.action a _ hE
  refine ⟨fun a j => ?_, fun a => ?_, ?_, ?_⟩
  · cases keepZeroLat with
    | true =>
      simp only [↓reduceIte]
      change ZeroSlot (((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a).slots.get ⟨j.val, by omega⟩)
      rw [hSet a]
      split
      · rw [hSecSlot ⟨j.val, by omega⟩,
          secondLoopSlot_zeroNum_eq _ _ _ _ _ (hFeats.1 j).1 (hFeats.1 j).2]
        exact hFirstLat input.action j
      · exact hFirstLat a j
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hIN := hInitInNext rfl
      change BoundedSlot _ _ _ _ _ _ _ _ (((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a).slots.get ⟨j.val, by omega⟩)
      rw [hSet a]
      split
      · rw [hSecSlot ⟨j.val, by omega⟩]
        have hB0 := zeroSlot_boundedSlot (W := 0) (Z := 0) (H := 0) (P := 0)
          (βLo := -(100 / 10)) (βHi := -(99 / 10)) (ALo := 1 / 35000) (AHi := 1 / 15000)
          (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) (le_refl _) (le_refl _)
          (le_refl _) (le_refl _) (hFirstLat input.action j)
        have hB := secondLoopSlot_bounded _ (input.features.get ⟨j.val, by omega⟩)
          0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) (1 / 16)
          hSec.2.2.1 hSec.2.2.2.1 (hFB.1 j).1 (hFB.1 j).2 (by norm_num) _ hB0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rcases hB with ⟨hw, hz, hzd, hzb, hh, hho, hht, hp, hdw, hbl, hbh, hal, hah⟩
        exact ⟨hw, by dsimp only [Zl2]; linarith only [hz],
          by dsimp only [Zl2]; linarith only [hzd], by dsimp only [Zl2]; linarith only [hzb],
          by linarith only [hh], by linarith only [hho], by linarith only [hht],
          by linarith only [hp], hdw, le_trans hIN.1 hbl, le_trans hbh hIN.2.1,
          le_trans hIN.2.2.1 hal, le_trans hah hIN.2.2.2⟩
      · exact zeroSlot_boundedSlot (le_refl 0) (by dsimp only [Zl2]; norm_num)
          (by norm_num) (by norm_num) hIN.1 hIN.2.1 hIN.2.2.1 hIN.2.2.2 (hFirstLat a j)
  · change BoundedSlot _ _ _ _ _ _ _ _ (((credited.set input.action.val
      ((credited.get input.action).secondLoopCosted input.features).val.1
      input.action.isLt).get a).slots.get ⟨16, by decide⟩)
    rw [hSet a]
    split
    · exact hSecBias
    · rcases hFirstBias a with ⟨hw, hz, hzd, hzb, hh, hho, hht, hp, hdw, hbl, hbh, hal, hah⟩
      exact ⟨hw, by dsimp only [Zb2]; nlinarith only [hz, hAHi'NN],
        by dsimp only [Zb2]; nlinarith only [hzd, hAHi'NN],
        by dsimp only [Zb2]; nlinarith only [hzb, hAHi'NN],
        by dsimp only [Hb2, Zb1]; nlinarith only [hh, hHb1NN, hZbNN, hAHi'NN],
        by dsimp only [Hb2, Zb1]; nlinarith only [hho, hHb1NN, hZbNN, hAHi'NN],
        by dsimp only [Hb2, Zb1]; nlinarith only [hht, hHb1NN, hZbNN, hAHi'NN],
        by dsimp only [Pb2]; nlinarith only [hp, hHb1NN],
        hdw, hbl, hbh, hal, hah⟩
  · have hP := hPred input.action
    change |numerical32 (Bounded32.projectSymmetric defaultControlConfig.valueBound _).value| ≤ _
    rw [projSym_id defaultControlConfig.valueBound _ hP.1
      (by rw [value1024_upper]; linarith only [hP.2, hWbLe])]
    linarith only [hP.2]
  · have hV2 := hSec.2.2.2.2
    have hV2Eq : ((credited.get input.action).secondLoopCosted input.features).val.2 =
        ((credited.get input.action).vDeltaDotCosted input.features).val := by
      unfold RealSwiftTdState.secondLoopCosted
      simp only [CostedWith.bind_val, CostedWith.op_val]
    change |numerical32 (Bounded32.projectSymmetric defaultControlConfig.valueBound
      ((credited.get input.action).secondLoopCosted input.features).val.2).value| ≤ _
    rw [hV2Eq, projSym_id defaultControlConfig.valueBound _ hV2.1
      (by rw [value1024_upper]; linarith only [hV2.2, hWb1Le])]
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
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.value| ≤ Wl := by
    intro a j; have hS := hInv.latSlots a j
    cases latZero
    · simp only [Bool.false_eq_true, ↓reduceIte] at hS; exact hS.1
    · simp only [↓reduceIte] at hS; rw [hS.1, abs_zero]; exact hWlNN
  have hLatZ : ∀ a : Fin 2, ∀ j : Fin 16,
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, by omega⟩).z.value| ≤ Zl ∧
      |numerical32 ((st.heads.get a).slots.get ⟨j.val, by omega⟩).zDelta.value| ≤ Zl := by
    intro a j; have hS := hInv.latSlots a j
    cases latZero
    · simp only [Bool.false_eq_true, ↓reduceIte] at hS; exact ⟨hS.2.1, hS.2.2.1⟩
    · simp only [↓reduceIte] at hS
      rw [hS.2.2.2.1, hS.2.2.2.2.1, abs_zero]; exact ⟨hZlNN, hZlNN⟩
  have hPred := sarsa_predictAll_bounds st input.features hFeats Wl Wb hWlNN hWbNN
    (by linarith only [hWlLe, hWbLe]) hLatW (fun a => (hInv.biasSlot a).1)
  let boot := maskedExpectedValue (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon
  have hBoot := maskedExpectedValue_bound (st.predictAllCosted input.features).val input.mask
    defaultSarsaConfig.targetEpsilon (Wl + Wb + 1 / 30000) (fun a => hPred a)
  have hTD := tdError_bounded input.reward input.gamma boot st.vOld.value R (Wl + Wb + 1 / 30000)
    VOld hRF hRB (by linarith only [hRLe]) hBoot.1 hBoot.2 (by linarith only [hWlLe, hWbLe])
    st.vOld.legal.1 hInv.vOldBound (by linarith only [hVOldLe])
  have hTD_D : |numerical32 (tdError input.reward input.gamma boot st.vOld.value)| ≤ D := by
    linarith only [hTD.2, hDGe]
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
        input.action.isLt).get a).slots.get ⟨j.val, by omega⟩).weight.value| ≤ _
    rw [hFinalW a ⟨j.val, by omega⟩, hCredWeight a ⟨j.val, by omega⟩]
    exact firstLoopSlot_weight_only_bound delta st.vDelta.value decay Wl Zl D VDel
      hTD.1 hTD_D hDLe st.vDelta.legal.1 hInv.vDeltaBound (by linarith only [hVDelLe]) _
      (hLatW a j) (by linarith only [hWlLe]) (hLatZ a j).1 (hLatZ a j).2 hZlLe
  · change |numerical32 (((credited.set input.action.val
        ((credited.get input.action).secondLoopCosted input.features).val.1
        input.action.isLt).get a).slots.get ⟨16, by decide⟩).weight.value| ≤ _
    rw [hFinalW a ⟨16, by decide⟩, hCredWeight a ⟨16, by decide⟩]
    exact firstLoopSlot_weight_only_bound delta st.vDelta.value decay Wb Zb D VDel
      hTD.1 hTD_D hDLe st.vDelta.legal.1 hInv.vDeltaBound (by linarith only [hVDelLe]) _
      (hInv.biasSlot a).1 (by linarith only [hWbLe]) (hInv.biasSlot a).2.1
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
  have hF := ((st.heads.get a).slots.get ⟨j.val, by omega⟩).weight.legal.1
  cases latZero
  · simp only [Bool.false_eq_true, ↓reduceIte] at hS
    exact ⟨hF, abs_nonpos_iff.mp hS.1⟩
  · simp only [↓reduceIte] at hS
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

private theorem sarsa_step0_inv
    (inp0 : ControlStepInput 17 ⟨2, by decide⟩)
    (hF0 : FeatsZeroLatent inp0.features)
    (hR0F : inp0.reward.Finite) (hR0 : |numerical32 inp0.reward| ≤ 0) :
    SarsaInv true 0 0 0 0 (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
      (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
      ((RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩).step inp0).1 := by
  have h1 := sarsa_step_from_zeroLatent _ inp0 true hF0
    0 0 0 0 (-(100 / 10)) (-(99 / 10)) (1 / 35000) (1 / 15000) 0 0
    0 (1 / 1000) (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000)
    sarsa_initial_inv hR0F hR0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_interval_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)
  exact sarsaInv_mono_true h1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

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
      |numerical32 ((st4.predictAllCosted feats).val.get a)| ≤ 8 / 1000) := by
  intro st0 st1 st2 st3 st4
  have h1 := sarsa_step0_inv inp0 hF0 hR0F hR0
  have h2Raw := sarsa_step_from_zeroLatent st1 inp1 true hF1
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
    (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
    32 33 (-(1004 / 100)) (-(986 / 100)) (1 / 35000) (1 / 15000)
    h1 hR1F hR1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_interval_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)
  have h2 : SarsaInv true 0 0 0 0 (27 / 10000) (16 / 100000) (27 / 10000) (27 / 10000)
      (-(1004 / 100)) (-(986 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (54 / 10000) st2 :=
    sarsaInv_mono_true h2Raw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h3Raw := sarsa_step_from_zeroLatent st2 inp2 false hF2
    (27 / 10000) (16 / 100000) (27 / 10000) (27 / 10000)
    (-(1004 / 100)) (-(986 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (54 / 10000)
    0 (3 / 1000) (-(1005 / 100)) (-(985 / 100)) (1 / 35000) (1 / 15000)
    h2 hR2F hR2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_interval_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
  have h3 : SarsaInv false 0 (1 / 100000) (1 / 100000) (5 / 1000000)
      (28 / 10000) (25 / 100000) (28 / 10000) (56 / 10000)
      (-(1005 / 100)) (-(985 / 100)) (1 / 35000) (1 / 15000) (28 / 10000) (55 / 10000) st3 :=
    sarsaInv_mono_false h3Raw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := sarsa_step_weights_only st3 inp3 hF3 false
    0 (1 / 100000) (1 / 100000) (5 / 1000000)
    (28 / 10000) (25 / 100000) (28 / 10000) (56 / 10000)
    (-(1005 / 100)) (-(985 / 100)) (1 / 35000) (1 / 15000) (28 / 10000) (55 / 10000) 16 17
    h3 hR3F hR3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro st hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact sarsaInv_zeroLatentWeights sarsa_initial_inv
    · exact sarsaInv_zeroLatentWeights h1
    · exact sarsaInv_zeroLatentWeights h2
    · exact sarsaInv_zeroLatentWeights h3
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st2 feats hFB 0 (27 / 10000) (by norm_num) (by norm_num)
      (by norm_num)
      (fun b j => by have := (sarsaInv_zeroLatentWeights h2 b j).2; rw [this, abs_zero])
      (fun b => (h2.biasSlot b).1) a
    exact ⟨hP.1, le_trans hP.2 (by norm_num)⟩
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st4 feats hFB (2 / 10000) (71 / 10000) (by norm_num)
      (by norm_num) (by norm_num)
      (fun b j => le_trans (h4.1 b j) (by norm_num))
      (fun b => le_trans (h4.2 b) (by norm_num)) a
    exact ⟨hP.1, le_trans hP.2 (by norm_num)⟩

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
      |numerical32 ((st6.predictAllCosted feats).val.get a)| ≤ 5 / 1000) := by
  intro st0 st1 st2 st3 st4 st5 st6
  have h1 := sarsa_step0_inv inp0 hF0 hR0F hR0
  have h2Raw := sarsa_step_from_zeroLatent st1 inp1 true hF1
    (5 / 1000000) (8 / 100000) (2 / 100000) (11 / 1000000)
    (-(1001 / 100)) (-(989 / 100)) (1 / 35000) (1 / 15000) (1 / 30000) (5 / 100000)
    1 2 (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000)
    h1 hR1F hR1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_interval_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)
  have h2 : SarsaInv true 0 0 0 0 (18 / 100000) (16 / 100000) (20 / 100000) (21 / 100000)
      (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (38 / 100000) st2 :=
    sarsaInv_mono_true h2Raw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h3Raw := sarsa_step_from_zeroLatent st2 inp2 true hF2
    (18 / 100000) (16 / 100000) (20 / 100000) (21 / 100000)
    (-(1002 / 100)) (-(988 / 100)) (1 / 35000) (1 / 15000) (4 / 100000) (38 / 100000)
    0 (1 / 1000) (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000)
    h2 hR2F hR2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_interval_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)
  have h3 : SarsaInv true 0 0 0 0 (19 / 100000) (24 / 100000) (22 / 100000) (43 / 100000)
      (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000) (22 / 100000) (41 / 100000) st3 :=
    sarsaInv_mono_true h3Raw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h4Raw := sarsa_step_from_zeroLatent st3 inp3 true hF3
    (19 / 100000) (24 / 100000) (22 / 100000) (43 / 100000)
    (-(1003 / 100)) (-(987 / 100)) (1 / 35000) (1 / 15000) (22 / 100000) (41 / 100000)
    16 17 (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000)
    h3 hR3F hR3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_wide_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)
  have h4 : SarsaInv true 0 0 0 0 (43 / 10000) (38 / 100000) (44 / 10000) (48 / 10000)
      (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000) (23 / 100000) (86 / 10000) st4 :=
    sarsaInv_mono_true h4Raw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h5Raw := sarsa_step_from_zeroLatent st4 inp4 true hF4
    (43 / 10000) (38 / 100000) (44 / 10000) (48 / 10000)
    (-(1063 / 100)) (-(927 / 100)) (1 / 66000) (1 / 8000) (23 / 100000) (86 / 10000)
    0 (1 / 100) (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000)
    h4 hR4F hR4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (fun b hbF hLo hHi =>
      let h := beta_wide_alpha_bounds b hbF (by linarith only [hLo]) (by linarith only [hHi])
      ⟨h.2.1, h.2.2⟩)
    (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)
  have h5 : SarsaInv true 0 0 0 0 (44 / 10000) (52 / 100000) (45 / 10000) (93 / 10000)
      (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000) (44 / 10000) (87 / 10000) st5 :=
    sarsaInv_mono_true h5Raw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h6 := sarsa_step_weights_only st5 inp5 (featsZeroLatent_bounded hF5) true
    0 0 0 0 (44 / 10000) (52 / 100000) (45 / 10000) (93 / 10000)
    (-(1064 / 100)) (-(926 / 100)) (1 / 66000) (1 / 8000) (44 / 10000) (87 / 10000)
    0 (1 / 100) h5 hR5F hR5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro st hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sarsaInv_zeroLatentWeights sarsa_initial_inv
    · exact sarsaInv_zeroLatentWeights h1
    · exact sarsaInv_zeroLatentWeights h2
    · exact sarsaInv_zeroLatentWeights h3
    · exact sarsaInv_zeroLatentWeights h4
    · exact sarsaInv_zeroLatentWeights h5
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st2 feats hFB 0 (18 / 100000) (by norm_num) (by norm_num)
      (by norm_num)
      (fun b j => by have := (sarsaInv_zeroLatentWeights h2 b j).2; rw [this, abs_zero])
      (fun b => (h2.biasSlot b).1) a
    exact ⟨hP.1, le_trans hP.2 (by norm_num)⟩
  · intro feats hFB a
    have hP := sarsa_predictAll_bounds st6 feats hFB (1 / 50000) (45 / 10000) (by norm_num)
      (by norm_num) (by norm_num)
      (fun b j => le_trans (h6.1 b j) (by norm_num))
      (fun b => le_trans (h6.2 b) (by norm_num)) a
    exact ⟨hP.1, le_trans hP.2 (by norm_num)⟩

theorem zeroBiasFeatures_featsZeroLatent : FeatsZeroLatent (zeroBiasFeatures probeCfg) :=
  ⟨fun j => by
    have h0 := zeroBiasFeatures_latent_zero probeCfg j
    refine ⟨h0.symm ▸ (by decide : Binary32.zero.Finite), ?_⟩
    change numerical32
      ((zeroBiasFeatures probeCfg).get ⟨j.val, by change j.val < 17; omega⟩) = 0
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
        ⟨i.val, by change i.val < 17; omega⟩) =
      buildControlFeatures probeCfg (encodeAndForwardCosted probeCfg s obs).val.zLatent := by
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]; rfl
  rwa [hEq] at hB

theorem sarsa_step_eps_eq {cfg : RealSwiftSarsaConfig} {d : Nat} {maxA : Word.Count}
    (s : RealSwiftSarsaState cfg d maxA) (inp : ControlStepInput d maxA) :
    (s.step inp).1.epsilon = s.epsilon := by
  simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
    CostedWith.bind_val, CostedWith.op_val]

end AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
