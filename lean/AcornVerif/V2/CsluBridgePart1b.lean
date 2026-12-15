module

public import AcornVerif.V2.CsluBridgePart1a2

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

theorem csluInit_actRng (w : WireInterface) (seed : UInt64) :
    (Acorn.Cslu.csluWireFactory.init w seed).actRng =
      Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) := by
  rw [Acorn.Cslu.csluWireFactory_init_eq]; rfl

theorem initBalancedCol_bound_aux (mat : Array Binary32)
    (stride col actCount : Nat) (hActPos : 1 ≤ actCount) (hActLe : actCount ≤ 4096)
    (hColLt : col < stride) (hMatSz : mat.size = actCount * stride)
    (hMat : ∀ idx, (getB32 mat idx).Finite ∧ |numerical32 (getB32 mat idx)| ≤ 18 / 100)
    (rng : Rng.Xoshiro256) :
    let res := (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps mat stride col actCount
      Acorn.Cslu.defaultWmScale rng).1
    res.size = actCount * stride ∧
    (∀ idx, (getB32 res idx).Finite ∧ |numerical32 (getB32 res idx)| ≤ 18 / 100) ∧
    (∀ a j, j < stride → j ≠ col →
      getB32 res (a * stride + j) = getB32 mat (a * stride + j)) := by
  have hSc := defaultWmScale_bound
  have hLoop1 : ∀ rem start (arr : Array Binary32) (s : Binary64) (r : Rng.Xoshiro256),
      start + rem = actCount →
      arr.size = actCount * stride →
      s.Finite →
      |numerical64 s| ≤ (start : ℚ) * (891 / 10000) →
      (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 18 / 100) →
      (∀ a, a < start → (getB32 arr (a * stride + col)).Finite ∧
        |numerical32 (getB32 arr (a * stride + col))| ≤ 8901 / 100000) →
      (∀ a j, j < stride → j ≠ col →
        getB32 arr (a * stride + j) = getB32 mat (a * stride + j)) →
      let out := foldNatRec rem start (arr, s, r) fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale r
        (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)
      out.1.size = actCount * stride ∧
      out.2.1.Finite ∧
      |numerical64 out.2.1| ≤ (actCount : ℚ) * (891 / 10000) ∧
      (∀ idx, (getB32 out.1 idx).Finite ∧ |numerical32 (getB32 out.1 idx)| ≤ 18 / 100) ∧
      (∀ a, a < actCount → (getB32 out.1 (a * stride + col)).Finite ∧
        |numerical32 (getB32 out.1 (a * stride + col))| ≤ 8901 / 100000) ∧
      (∀ a j, j < stride → j ≠ col →
        getB32 out.1 (a * stride + j) = getB32 mat (a * stride + j)) := by
    intro rem; induction rem with
    | zero =>
      intro start arr s r hSum hSz hSF hSB hAll hCol hOth
      have hEq : start = actCount := by omega
      subst hEq
      exact ⟨hSz, hSF, hSB, hAll, hCol, hOth⟩
    | succ rem ih =>
      intro start arr s r hSum hSz hSF hSB hAll hCol hOth
      unfold foldNatRec; dsimp only
      have hv := unifWeight_default_bound Acorn.Cslu.defaultWmScale hSc.1 hSc.2.1
        (hSc.2.2.trans (by norm_num)) r
      set v := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale r).1
      set r1 := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale r).2
      have hvB : |numerical32 v| ≤ 8901 / 100000 := hv.2.trans (by linarith [hSc.2.2])
      have hWVF := Conversion.widen_finite v hv.1
      have hWVV := numerical_widen_exact v hv.1
      have hStLe : (start : ℚ) ≤ 4096 := by exact_mod_cast (by omega : start ≤ 4096)
      have hAddAbs : |numerical64 s + numerical64 (Conversion.widen v)| ≤ 65536 := by
        rw [hWVV]
        have hT := abs_add_le (numerical64 s) (numerical32 v)
        linarith
      have hAdd := binary64_add_finite_error s (Conversion.widen v) hSF hWVF hAddAbs
      have hAddB : |numerical64 (s.add (Conversion.widen v))| ≤
          ((start + 1 : Nat) : ℚ) * (891 / 10000) := by
        have hE := abs_le.mp hAdd.2; have hS := abs_le.mp hSB; have hV := abs_le.mp hvB
        rw [hWVV] at hE; push_cast; rw [abs_le]; constructor <;> linarith
      have hIdxLt : start * stride + col < arr.size := by
        rw [hSz]
        have h1 : (start + 1) * stride ≤ actCount * stride :=
          Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hAll' : ∀ idx, (getB32 (setB32 arr (start * stride + col) v) idx).Finite ∧
          |numerical32 (getB32 (setB32 arr (start * stride + col) v) idx)| ≤ 18 / 100 := by
        intro idx
        by_cases hE : idx = start * stride + col
        · subst hE; rw [getB32_setB32_eq arr _ v hIdxLt]
          exact ⟨hv.1, hvB.trans (by norm_num)⟩
        · rw [getB32_setB32_ne arr _ idx v hE]; exact hAll idx
      have hCol' : ∀ a, a < start + 1 →
          (getB32 (setB32 arr (start * stride + col) v) (a * stride + col)).Finite ∧
          |numerical32 (getB32 (setB32 arr (start * stride + col) v) (a * stride + col))| ≤
            8901 / 100000 := by
        intro a ha
        by_cases hE : a = start
        · subst hE; rw [getB32_setB32_eq arr _ v hIdxLt]; exact ⟨hv.1, hvB⟩
        · have hNe : a * stride + col ≠ start * stride + col := fun h => by
            have hM : a * stride = start * stride := by omega
            exact hE (Nat.eq_of_mul_eq_mul_right (by omega : 0 < stride) hM)
          rw [getB32_setB32_ne arr _ _ v hNe]; exact hCol a (by omega)
      have hOth' : ∀ a j, j < stride → j ≠ col →
          getB32 (setB32 arr (start * stride + col) v) (a * stride + j) =
            getB32 mat (a * stride + j) := by
        intro a j hj hNeC
        have hNe : a * stride + j ≠ start * stride + col := fun h => by
          have hMod := congrArg (· % stride) h
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hColLt] at hMod
          exact hNeC hMod
        rw [getB32_setB32_ne arr _ _ v hNe]; exact hOth a j hj hNeC
      exact ih (start + 1) _ _ r1 (by omega) (setB32_size_eq arr _ v ▸ hSz)
        hAdd.1 hAddB hAll' hCol' hOth'
  unfold Acorn.Cslu.initBalancedCol foldNat
  dsimp only
  obtain ⟨hSz1, hSumF, hSumB, hAll1, hCol1, hOth1⟩ := hLoop1 actCount 0 mat PortableTrig.zero64 rng
    (Nat.zero_add actCount) hMatSz AcornVerif.Intent.CsluImplementation.Internal.zero64_finite
    (by rw [AcornVerif.Intent.CsluImplementation.Internal.zero64_val, abs_zero]; norm_num)
    hMat (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ _ _ => rfl)
  set p1 := foldNatRec actCount 0 (mat, PortableTrig.zero64, rng) fun (arr, s, r) a =>
    let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale r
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
      numerical64 (Binary64.ofUInt64 (max 1 actCount).toUInt64)| ≤ 891 / 10000 := by
    rw [hDenV, abs_div, abs_of_pos hActPosQ, div_le_iff₀ hActPosQ]; linarith [hSumB]
  have hMean := binary64_div_finite_error p1.2.1 (Binary64.ofUInt64 (max 1 actCount).toUInt64)
    hSumF hDenF (by rw [hDenV]; exact ne_of_gt hActPosQ) (hDivAbs.trans (by norm_num))
  set mean64 := p1.2.1.div (Binary64.ofUInt64 (max 1 actCount).toUInt64)
  have hMeanB : |numerical64 mean64| ≤ 892 / 10000 := by
    have hE := abs_le.mp hMean.2; have hD := abs_le.mp hDivAbs
    rw [abs_le]; constructor <;> linarith
  have hLoop2 : ∀ rem start (arr : Array Binary32),
      start + rem = actCount →
      arr.size = actCount * stride →
      (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 18 / 100) →
      (∀ a, start ≤ a → a < actCount → (getB32 arr (a * stride + col)).Finite ∧
        |numerical32 (getB32 arr (a * stride + col))| ≤ 8901 / 100000) →
      (∀ a j, j < stride → j ≠ col →
        getB32 arr (a * stride + j) = getB32 mat (a * stride + j)) →
      let out := foldNatRec rem start arr fun arr a =>
        let idx := a * stride + col
        let v := Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub mean64)
        setB32 arr idx (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
      out.size = actCount * stride ∧
      (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 18 / 100) ∧
      (∀ a j, j < stride → j ≠ col →
        getB32 out (a * stride + j) = getB32 mat (a * stride + j)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ hSz hAll _ hOth; exact ⟨hSz, hAll, hOth⟩
    | succ rem ih =>
      intro start arr hSum hSz hAll hRem hOth
      unfold foldNatRec; dsimp only
      have hCur := hRem start le_rfl (by omega)
      have hWF := Conversion.widen_finite _ hCur.1
      have hWV := numerical_widen_exact _ hCur.1
      have hSubAbs : |numerical64 (Conversion.widen (getB32 arr (start * stride + col))) -
          numerical64 mean64| ≤ 1783 / 10000 := by
        rw [hWV]
        have := abs_sub (numerical32 (getB32 arr (start * stride + col))) (numerical64 mean64)
        linarith [hCur.2, hMeanB]
      have hSub := binary64_sub_finite_error _ mean64 hWF hMean.1 (hSubAbs.trans (by norm_num))
      have hSubB : |numerical64 ((Conversion.widen (getB32 arr (start * stride + col))).sub
          mean64)| ≤ 179 / 1000 := by
        have hE := abs_le.mp hSub.2; have hA := abs_le.mp hSubAbs
        rw [abs_le]; constructor <;> linarith
      have hNar := narrow_finite_err_of_le _ hSub.1 1 (1 / 4000000) (by decide) (by decide)
        (by norm_num) (hSubB.trans (by norm_num))
      have hAdEq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64)) =
          Conversion.narrow ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64) :=
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1
      rw [hAdEq]
      set vNew := Conversion.narrow
        ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64)
      have hvNewB : |numerical32 vNew| ≤ 18 / 100 := by
        have hNE := abs_le.mp hNar.2
        have hSR := abs_le.mp hSubB
        rw [abs_le]; constructor <;> linarith [hNE.1, hNE.2, hSR.1, hSR.2]
      have hIdxLt : start * stride + col < arr.size := by
        rw [hSz]
        have h1 : (start + 1) * stride ≤ actCount * stride :=
          Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hAll' : ∀ idx, (getB32 (setB32 arr (start * stride + col) vNew) idx).Finite ∧
          |numerical32 (getB32 (setB32 arr (start * stride + col) vNew) idx)| ≤ 18 / 100 := by
        intro idx
        by_cases hE : idx = start * stride + col
        · subst hE; rw [getB32_setB32_eq arr _ vNew hIdxLt]; exact ⟨hNar.1, hvNewB⟩
        · rw [getB32_setB32_ne arr _ idx vNew hE]; exact hAll idx
      have hRem' : ∀ a, start + 1 ≤ a → a < actCount →
          (getB32 (setB32 arr (start * stride + col) vNew) (a * stride + col)).Finite ∧
          |numerical32 (getB32 (setB32 arr (start * stride + col) vNew) (a * stride + col))| ≤
            8901 / 100000 := by
        intro a ha1 ha2
        have hNe : a * stride + col ≠ start * stride + col := fun h => by
          have hM : a * stride = start * stride := by omega
          have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < stride) hM; omega
        rw [getB32_setB32_ne arr _ _ vNew hNe]; exact hRem a (by omega) ha2
      have hOth' : ∀ a j, j < stride → j ≠ col →
          getB32 (setB32 arr (start * stride + col) vNew) (a * stride + j) =
            getB32 mat (a * stride + j) := by
        intro a j hj hNeC
        have hNe : a * stride + j ≠ start * stride + col := fun h => by
          have hMod := congrArg (· % stride) h
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hColLt] at hMod
          exact hNeC hMod
        rw [getB32_setB32_ne arr _ _ vNew hNe]; exact hOth a j hj hNeC
      exact ih (start + 1) _ (by omega) (setB32_size_eq arr _ vNew ▸ hSz) hAll' hRem' hOth'
  exact hLoop2 actCount 0 p1.1 (Nat.zero_add actCount) hSz1 hAll1
    (fun a _ ha => hCol1 a ha) hOth1

theorem unitAct32_value_abs_le_small (x : Binary32) (hx : x.Finite)
    (hxB : |numerical32 x| ≤ 502 / 10000) :
    |numerical32 (Acorn.Cslu.unitAct32 .value x)| ≤ 53 / 1000 := by
  have hU := AcornVerif.Intent.CsluImplementation.unitAct32_props x
  have hErr := hU.2.2.2.2.2.2.2.2 hx
  have hB : (|numerical32 x| : ℝ) ≤ (502 / 10000 : ℝ) := by
    have hC := Rat.cast_le (K := ℝ).mpr hxB; simpa using hC
  have hRealTanhB : |realTanh (numerical32 x : ℝ)| ≤ 502 / 9498 := by
    have hPos : ∀ t : ℝ, 0 ≤ t → t ≤ 502 / 10000 → realTanh t ≤ 502 / 9498 := by
      intro t ht0 htB
      have hMono : realTanh t ≤ realTanh (502 / 10000) := realTanh_strictMono.monotone htB
      refine hMono.trans ?_
      rw [realTanh_eq_neg_exp]
      have hExp : 1 - 2 * (502 / 10000 : ℝ) ≤ Real.exp (-(2 * (502 / 10000))) := by
        have h := Real.add_one_le_exp (-(2 * (502 / 10000 : ℝ))); linarith
      have hDenPos : (0 : ℝ) < 1 + Real.exp (-(2 * (502 / 10000))) := by
        linarith [Real.exp_pos (-(2 * (502 / 10000 : ℝ)))]
      rw [div_le_iff₀ hDenPos]; linarith
    by_cases h0 : (0 : ℝ) ≤ (numerical32 x : ℝ)
    · rw [abs_of_nonneg (realTanh_nonneg_of_nonneg h0)]
      exact hPos _ h0 (by rwa [abs_of_nonneg h0] at hB)
    · push Not at h0
      have hNeg : realTanh (numerical32 x : ℝ) = -realTanh (-(numerical32 x : ℝ)) := by
        rw [realTanh_odd, neg_neg]
      rw [hNeg, abs_neg, abs_of_nonneg (realTanh_nonneg_of_nonneg (by linarith))]
      exact hPos _ (by linarith) (by rw [abs_of_neg h0] at hB; linarith)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs]
  have hE := abs_le.mp (hErr.trans (by norm_num : _ ≤ (1 / 4000000 : ℝ)))
  have hT := abs_le.mp hRealTanhB
  push_cast; rw [abs_le]; constructor <;> linarith [hE.1, hE.2, hT.1, hT.2]

theorem dotWide_preserves_of_zero_xs (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (hInitF : init64.Finite) (hInitB : |numerical64 init64| ≤ 512)
    (hWs : ∀ i, i < count → (getB32 ws (base + i)).Finite)
    (hXs : ∀ i, i < count → IsZero32 (getB32 xs i)) :
    let out := (Acorn.Cslu.dotWideCosted ws xs count base init64).val
    out.Finite ∧ numerical64 out = numerical64 init64 := by
  unfold Acorn.Cslu.dotWideCosted foldNatCosted
  have hRec : ∀ rem start (s : Binary64), start + rem = count →
      s.Finite → numerical64 s = numerical64 init64 →
      let out := (foldNatRecCosted rem start s fun acc i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then acc
          else acc.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val
      out.Finite ∧ numerical64 out = numerical64 init64 := by
    intro rem; induction rem with
    | zero =>
      intro _ s _ hSF hSV; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSF, hSV⟩
    | succ rem ih =>
      intro start s hSum hSF hSV
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      split
      · exact ih (start + 1) s (by omega) hSF hSV
      · have hW := Conversion.widen_finite _ (hWs start (by omega))
        have hX := widen_of_isZero32 (hXs start (by omega))
        have hM := mul64_zero_right hW hX
        have hA := add64_zero_right hSF hM (by rw [hSV]; exact hInitB.trans (by norm_num))
        exact ih (start + 1) _ (by omega) hA.1 (hA.2.trans hSV)
  exact hRec count 0 init64 (Nat.zero_add count) hInitF rfl

theorem dotWide_bound_sum (ws xs : Array Binary32) (count base : Nat) (init64 : Binary64)
    (bnd : Nat → ℚ)
    (hInitF : init64.Finite) (hInitB : |numerical64 init64| ≤ 16)
    (hWs : ∀ i, i < count → (getB32 ws (base + i)).Finite ∧
      |numerical32 (getB32 ws (base + i))| ≤ 16)
    (hXs : ∀ i, i < count → (getB32 xs i).Finite ∧ |numerical32 (getB32 xs i)| ≤ 16)
    (hProd : ∀ i, i < count →
      |numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)| ≤ bnd i)
    (hSumLe : ((List.range count).map bnd).sum ≤ 16)
    (hCountLe : count ≤ 64) :
    let out := (Acorn.Cslu.dotWideCosted ws xs count base init64).val
    out.Finite ∧
    |numerical64 out - numerical64 init64| ≤
      ((List.range count).map bnd).sum + (count : ℚ) * (1 / 100000000) := by
  have hBndNn : ∀ i, i < count → 0 ≤ bnd i := fun i hi => (abs_nonneg _).trans (hProd i hi)
  have hRec : ∀ rem start (s : Binary64), start + rem = count →
      s.Finite →
      |numerical64 s - numerical64 init64| ≤
        ((List.range start).map bnd).sum + (start : ℚ) * (1 / 100000000) →
      let out := (foldNatRecCosted rem start s fun acc i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then acc
          else acc.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val
      out.Finite ∧
      |numerical64 out - numerical64 init64| ≤
        ((List.range count).map bnd).sum + (count : ℚ) * (1 / 100000000) := by
    intro rem; induction rem with
    | zero =>
      intro start s hSum hSF hSB
      have hEq : start = count := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hSF, hSB⟩
    | succ rem ih =>
      intro start s hSum hSF hSB
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hRangeSucc : ((List.range (start + 1)).map bnd).sum =
          ((List.range start).map bnd).sum + bnd start := by
        rw [List.range_succ, List.map_append, List.sum_append]; simp
      have hPreLe : ((List.range start).map bnd).sum ≤ ((List.range count).map bnd).sum := by
        have hSplit : ((List.range count).map bnd).sum =
            ((List.range start).map bnd).sum +
              ((List.range (rem + 1)).map (fun k => bnd (start + k))).sum := by
          rw [← hSum, List.range_add, List.map_append, List.sum_append, List.map_map]; rfl
        have hTailNn : 0 ≤ ((List.range (rem + 1)).map (fun k => bnd (start + k))).sum := by
          apply List.sum_nonneg; intro x hx; rw [List.mem_map] at hx
          rcases hx with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk; exact hBndNn _ (by omega)
        linarith
      have hStLeQ : (start : ℚ) ≤ 64 := by exact_mod_cast (by omega : start ≤ 64)
      split
      · apply ih (start + 1) s (by omega) hSF
        rw [hRangeSucc]; push_cast; linarith [hBndNn start (by omega)]
      · have hW := hWs start (by omega)
        have hX := hXs start (by omega)
        have hWF := Conversion.widen_finite _ hW.1
        have hXF := Conversion.widen_finite _ hX.1
        have hWV := numerical_widen_exact _ hW.1
        have hXV := numerical_widen_exact _ hX.1
        have hM := binary64_mul_finite_error _ _ hWF hXF (by
          rw [hWV, hXV, abs_mul]
          nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start))),
            abs_nonneg (numerical32 (getB32 xs start))])
        have hMB : |numerical64 ((Conversion.widen (getB32 ws (base + start))).mul
            (Conversion.widen (getB32 xs start)))| ≤ bnd start + 1 / 1000000000 := by
          have hE := abs_le.mp hM.2; rw [hWV, hXV] at hE
          have hP := abs_le.mp (hProd start (by omega))
          rw [abs_le]; constructor <;> linarith
        have hSBnd : |numerical64 s| ≤ 33 := by
          have hT := abs_sub_abs_le_abs_sub (numerical64 s) (numerical64 init64)
          linarith [hSB, hInitB, hPreLe, hSumLe, hStLeQ]
        have hPBound : bnd start ≤ 16 := by
          have hMem : bnd start ∈ (List.range count).map bnd :=
            List.mem_map.mpr ⟨start, List.mem_range.mpr (by omega), rfl⟩
          exact (List.single_le_sum (fun x hx => by
            rw [List.mem_map] at hx; rcases hx with ⟨k, hk, rfl⟩
            rw [List.mem_range] at hk; exact hBndNn k hk) _ hMem).trans hSumLe
        have hA := binary64_add_finite_error s _ hSF hM.1 (by
          have hT := abs_add_le (numerical64 s)
            (numerical64 ((Conversion.widen (getB32 ws (base + start))).mul
              (Conversion.widen (getB32 xs start))))
          linarith [hSBnd, hMB, hPBound])
        apply ih (start + 1) _ (by omega) hA.1
        rw [hRangeSucc]; push_cast
        have hAE := abs_le.mp hA.2; have hS := abs_le.mp hSB; have hM' := abs_le.mp hMB
        rw [abs_le]; constructor <;> linarith
  unfold Acorn.Cslu.dotWideCosted foldNatCosted
  exact hRec count 0 init64 (Nat.zero_add count) hInitF
    (by simp only [sub_self, abs_zero, List.range_zero, List.map_nil, List.sum_nil,
      Nat.cast_zero, zero_mul, add_zero, le_rfl])

end AcornVerif.V2.CsluBridge
