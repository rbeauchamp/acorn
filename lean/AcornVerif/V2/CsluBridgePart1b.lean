module

public import AcornVerif.V2.CsluBridgePart1a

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

theorem csluInit_actRng (w : WireInterface) (seed : UInt64) :
    (Acorn.Cslu.csluWireFactory.init w seed).actRng =
      Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) := by
  rw [Acorn.Cslu.csluWireFactory_init_eq]; rfl

theorem unifWeight_default_bound (scale : Binary32) (hSF : scale.Finite)
    (hS0 : 0 ≤ numerical32 scale) (hS1 : numerical32 scale ≤ 1) (rng : Rng.Xoshiro256) :
    let v := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale rng).1
    v.Finite ∧ |numerical32 v| ≤ numerical32 scale + 1 / 1000000 := by
  unfold Acorn.Cslu.unifWeight Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
  dsimp only
  let u := rng.nextF64.1
  have huF : u.Finite := fraction_finite (Rng.Fraction53.ofWord rng.next.1)
  have huB : 0 ≤ numerical64 u ∧ numerical64 u < 1 := by
    have hLt := fraction_word_lt_one (Rng.Fraction53.ofWord rng.next.1)
    change u.bits.toNat < 0x3ff0000000000000 at hLt
    have hSign0 : u.bits &&& 0x8000000000000000 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [word64_sign_exact]
      have hDiv : u.bits.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hDiv, Nat.zero_mul]; rfl
    have huMag : u.magnitude = u.bits.toNat := by
      unfold Binary64.magnitude
      rw [UInt64.toNat_and, show (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have huKey : u.key = (u.bits.toNat : Int) := by
      unfold Binary64.key; rw [hSign0, huMag]; rfl
    have hZ64F : (⟨0⟩ : Binary64).Finite := by decide
    have hZ64N : numerical64 ⟨0⟩ = 0 := by decide
    have hZ64K : (⟨0⟩ : Binary64).key = 0 := by decide
    have hO64F : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide
    have hO64N : numerical64 ⟨0x3ff0000000000000⟩ = 1 := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
    have hO64K : (⟨0x3ff0000000000000⟩ : Binary64).key = 0x3ff0000000000000 := by decide
    refine ⟨?_, ?_⟩
    · rw [← hZ64N]
      exact (numerical64_order ⟨0⟩ u hZ64F huF).mpr (by rw [hZ64K, huKey]; omega)
    · rw [← hO64N]
      have hLe := (numerical64_order u ⟨0x3ff0000000000000⟩ huF hO64F).mpr
        (by rw [huKey, hO64K]; omega)
      have hNe : numerical64 u ≠ numerical64 ⟨0x3ff0000000000000⟩ := fun hEq => by
        have hGe := (numerical64_order ⟨0x3ff0000000000000⟩ u hO64F huF).mp (le_of_eq hEq.symm)
        rw [huKey, hO64K] at hGe; omega
      exact lt_of_le_of_ne hLe hNe
  have h2F := AcornVerif.Intent.CsluImplementation.Internal.two64_finite
  have h2V := AcornVerif.Intent.CsluImplementation.Internal.two64_val
  have h1F := AcornVerif.Intent.CsluImplementation.Internal.one64_finite
  have h1V := AcornVerif.Intent.CsluImplementation.Internal.one64_val
  have hMul2 := binary64_mul_finite_error PortableTrig.two64 u h2F huF (by
    rw [h2V, abs_le]; constructor <;> linarith [huB.1, huB.2])
  have hMul2B : -1 / 1000000000 ≤ numerical64 (PortableTrig.two64.mul u) ∧
      numerical64 (PortableTrig.two64.mul u) ≤ 2 + 1 / 1000000000 := by
    have hE := abs_le.mp hMul2.2; rw [h2V] at hE
    constructor <;> linarith [huB.1, huB.2, hE.1, hE.2]
  have hSub := binary64_sub_finite_error _ PortableTrig.one64 hMul2.1 h1F (by
    rw [h1V, abs_le]; constructor <;> linarith [hMul2B.1, hMul2B.2])
  have hCentB : |numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64)| ≤
      1 + 1 / 100000000 := by
    have hE := abs_le.mp hSub.2; rw [h1V] at hE
    rw [abs_le]; constructor <;> linarith [hMul2B.1, hMul2B.2, hE.1, hE.2]
  have hAdS : (⟨admitWord32 scale.bits⟩ : Binary32) = scale :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite scale hSF
  rw [hAdS]
  have hWSF := Conversion.widen_finite scale hSF
  have hWSV := numerical_widen_exact scale hSF
  have hProdAbs : |numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64) *
      numerical64 (Conversion.widen scale)| ≤ (1 + 1 / 100000000) * numerical32 scale := by
    rw [hWSV, abs_mul, abs_of_nonneg hS0]
    exact mul_le_mul_of_nonneg_right hCentB hS0
  have hSc := binary64_mul_finite_error _ _ hSub.1 hWSF (hProdAbs.trans (by nlinarith))
  have hScB : |numerical64 (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
      (Conversion.widen scale))| ≤ numerical32 scale + 1 / 10000000 := by
    have hE := abs_le.mp hSc.2
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale)))
      (numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64) *
        numerical64 (Conversion.widen scale))
    nlinarith [hProdAbs, hE.1, hE.2, hT]
  have hNar := narrow_finite_err_of_le _ hSc.1 1 (1 / 4000000) (by decide) (by decide)
    (by norm_num) (hScB.trans (by norm_num; linarith))
  have hAdNar : (⟨admitWord32 (Conversion.narrow
      (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale))).bits⟩ : Binary32) =
      Conversion.narrow (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale)) :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1
  rw [hAdNar]
  refine ⟨hNar.1, ?_⟩
  have hNarErr := abs_le.mp hNar.2
  have hScR := abs_le.mp hScB
  rw [abs_le]; constructor <;> linarith [hNarErr.1, hNarErr.2, hScR.1, hScR.2]

theorem defaultWmScale_bound :
    Acorn.Cslu.defaultWmScale.Finite ∧
    0 ≤ numerical32 Acorn.Cslu.defaultWmScale ∧
    numerical32 Acorn.Cslu.defaultWmScale ≤ 89 / 1000 := by
  have hV : numerical32 Acorn.Cslu.defaultWmScale = 11863283 / 134217728 := by
    change (1 : ℚ) * 11863283 * (2 : ℚ) ^ (-27 : Int) = 11863283 / 134217728; norm_num
  refine ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩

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

def initGateUpper (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 64 / 128
  | 1 => 36 / 128
  | 2 => 20 / 128
  | 3 => 12 / 128
  | 4 => 6 / 128
  | 5 => 4 / 128
  | 6 => 2 / 128
  | _ => 1 / 128

private def initGateUpper32 (i : Nat) : Binary32 :=
  match i / 2 with
  | 0 => ⟨0x3f000000⟩
  | 1 => ⟨0x3e900000⟩
  | 2 => ⟨0x3e200000⟩
  | 3 => ⟨0x3dc00000⟩
  | 4 => ⟨0x3d400000⟩
  | 5 => ⟨0x3d000000⟩
  | 6 => ⟨0x3c800000⟩
  | _ => ⟨0x3c000000⟩

set_option maxRecDepth 16384 in
private theorem initGateUpper32_spec (k : Nat) (hk : k < 8) :
    ((initGateUpper32 (2 * k)).Finite ∧
      numerical32 (initGateUpper32 (2 * k)) = initGateUpper (2 * k) ∧
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))).less
        (initGateUpper32 (2 * k)) = true) ∨
    Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k)) =
      initGateUpper32 (2 * k) := by
  have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; decide
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-25 : Int) = 36 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-26 : Int) = 20 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) = 12 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-28 : Int) = 6 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-28 : Int) = 4 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-29 : Int) = 2 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = 1 / 128; norm_num

theorem initBgForUnit_gate_le (k : Nat) (hk : k < 8) :
    numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))) ≤
      initGateUpper (2 * k) := by
  have hG := (AcornVerif.Intent.CsluImplementation.unitAct32_props
    (Acorn.Cslu.initBgForUnit (2 * k))).1
  rcases initGateUpper32_spec k hk with ⟨hUF, hUV, hLt⟩ | hEq
  · rw [← hUV]
    rw [numerical32_less _ _ hG hUF] at hLt
    exact le_of_lt (of_decide_eq_true hLt)
  · rw [hEq]
    have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) ≤ 64 / 128; norm_num
    · change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-25 : Int) ≤ 36 / 128; norm_num
    · change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-26 : Int) ≤ 20 / 128; norm_num
    · change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) ≤ 12 / 128; norm_num
    · change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-28 : Int) ≤ 6 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-28 : Int) ≤ 4 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-29 : Int) ≤ 2 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) ≤ 1 / 128; norm_num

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
