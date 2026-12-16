module

public import AcornVerif.V2.CsluPerceivingDynPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

theorem recForward_perc_zeroObs (rec : Acorn.Cslu.RecState) (obs : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hBg : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      |numerical32 (getB32 rec.params.bg i)| ≤ 8)
    (hBv : ∀ i, i < 16 → (getB32 rec.params.bv i).Finite ∧
      |numerical32 (getB32 rec.params.bv i)| ≤ 4) :
    let out := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs).val
    ∀ i, i < 16 →
      let g := Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i)
      let v := Acorn.Cslu.unitAct32 .value (getB32 rec.params.bv i)
      getB32 out.1 i = g ∧ getB32 out.2.1 i = v ∧
      getB32 out.2.2 i = Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i) g v := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  have hSF : cfg.sparseFanIn = 16 := by rw [← hCfgDef]; rfl
  have hUnit : ∀ i, i < 16 →
      let g := Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i)
      let v := Acorn.Cslu.unitAct32 .value (getB32 rec.params.bv i)
      (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val =
        (g, v, Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i) g v) := by
    intro i hi
    unfold Acorn.Cslu.recForwardUnitCosted
    simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val]
    rw [hSF]
    have hLoop : ∀ rem start (p : Binary64 × Binary64),
        foldNatRec rem start p (fun q k =>
          let idx := i * 16 + k
          let ch := getNat rec.wiring.inIdx idx
          let xk := getB32 obs ch
          if xk == .zero then q
          else
            let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
            let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 rec.params.wg idx))
            let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 rec.params.wv idx))
            (q.1.add (wg64.mul x64), q.2.add (wv64.mul x64))) = p := by
      intro rem; induction rem with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro start p; unfold foldNatRec; dsimp only
        rw [hObs]; simp only [beq_self_eq_true, ↓reduceIte]; exact ih (start + 1) p
    unfold foldNat; rw [hLoop]; dsimp only
    have hAdG : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rec.params.bg i) =
        getB32 rec.params.bg i := admit32_of_finite _ (hBg i hi).1
    have hAdV : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rec.params.bv i) =
        getB32 rec.params.bv i := admit32_of_finite _ (hBv i hi).1
    have hNw : ∀ (x : Binary32), x.Finite → |numerical32 x| ≤ 8 →
        Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (Conversion.widen x))) = Acorn.Cslu.unitAct32 .gate x ∧
        Acorn.Cslu.unitAct32 .value (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (Conversion.widen x))) = Acorn.Cslu.unitAct32 .value x := by
      intro x hx hB
      have hW := widen_fin_val x hx
      have hN := narrow_eq_of_val hW.1 hx (hB.trans (by norm_num)) hW.2
      rw [admitCsluOp_default, admit32_of_finite _ hN.1]
      by_cases hNz : numerical32 x = 0
      · rcases zero_or_negZero_of_numerical_eq_zero x hx hNz with rfl | rfl
        · rcases zero_or_negZero_of_numerical_eq_zero _ hN.1 (hN.2.trans hNz) with hZ | hZ
          · rw [hZ]; exact ⟨rfl, rfl⟩
          · rw [hZ, unitAct32_gate_negZero, unitAct32_value_negZero, unitAct32_value_zero]
            exact ⟨rfl, rfl⟩
        · rcases zero_or_negZero_of_numerical_eq_zero _ hN.1 (hN.2.trans hNz) with hZ | hZ
          · rw [hZ, unitAct32_gate_negZero, unitAct32_value_negZero, unitAct32_value_zero]
            exact ⟨rfl, rfl⟩
          · rw [hZ]; exact ⟨rfl, rfl⟩
      · rw [eq_of_numerical32_eq_ne_zero _ _ hN.1 hx hN.2 hNz]; exact ⟨rfl, rfl⟩
    rw [hAdG, hAdV]
    have hG := (hNw _ (hBg i hi).1 (hBg i hi).2).1
    have hV := (hNw _ (hBv i hi).1 ((hBv i hi).2.trans (by norm_num))).2
    change (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (Conversion.widen (getB32 rec.params.bg i)))),
      Acorn.Cslu.unitAct32 .value (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (Conversion.widen (getB32 rec.params.bv i)))),
      Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (Conversion.widen (getB32 rec.params.bg i)))))
        (Acorn.Cslu.unitAct32 .value (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (Conversion.widen (getB32 rec.params.bv i)))))) = _
    rw [hG, hV]
  intro i hi
  have hG := recForwardCosted_get cfg rec obs hMU i hi
  dsimp only at hG
  rw [hUnit i hi] at hG
  exact hG

private theorem recForward_perc_t5_unit (rec : Acorn.Cslu.RecState) (obs : Array Binary32)
    (cPos : Bool) (i : Nat) (hi : i < 16)
    (hObs : ∀ j, getB32 obs j =
      if 32 ≤ j ∧ j < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ j ∧ j < 52 then cPos32 else .zero)
    (hInIdx : ∀ u k, u < 16 → k < 16 →
      getNat rec.wiring.inIdx (u * 16 + k) = Acorn.Cslu.slotChannel 64 8 u k)
    (hBg : ∀ j, j < 16 → (getB32 rec.params.bg j).Finite ∧
      |numerical32 (getB32 rec.params.bg j)| ≤ 8)
    (hBv : ∀ j, j < 16 → (getB32 rec.params.bv j).Finite ∧
      |numerical32 (getB32 rec.params.bv j)| ≤ 1)
    (hWg : ∀ idx, getB32 rec.params.wg idx = .zero)
    (hWv : ∀ j k, j < 16 → k < 16 →
      (getB32 rec.params.wv (j * 16 + k)).Finite ∧
      |numerical32 (getB32 rec.params.wv (j * 16 + k))| ≤ 1 ∧
      (percSlotKind j k = 0 → getB32 rec.params.wv (j * 16 + k) = .zero)) :
    ∃ zv : Binary32,
      let g := Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i)
      let v := Acorn.Cslu.unitAct32 .value zv
      zv.Finite ∧
      |numerical32 zv - (numerical32 (getB32 rec.params.bv i) +
        ∑ k ∈ Finset.range 16,
          numerical32 (getB32 rec.params.wv (i * 16 + k)) *
            numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))| ≤ 1 / 100000 ∧
      (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs i).val =
        (g, v, Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i) g v) := by
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hSF : cfg.sparseFanIn = 16 := by rw [← hCfgDef]; rfl
  have hObsFB : ∀ j, (getB32 obs j).Finite ∧ |numerical32 (getB32 obs j)| ≤ 1 := fun j => by
    rw [hObs j]; split
    · cases cPos
      · exact ⟨cNeg32_fin, by simp [cNeg32_num]; norm_num⟩
      · exact ⟨cPos32_fin, by simp [cPos32_num]; norm_num⟩
    · split
      · exact ⟨cPos32_fin, by rw [cPos32_num]; norm_num⟩
      · exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  unfold Acorn.Cslu.recForwardUnitCosted
  simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val]
  rw [hSF]
  have hAdG : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rec.params.bg i) =
      getB32 rec.params.bg i := admit32_of_finite _ (hBg i hi).1
  have hAdV : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 rec.params.bv i) =
      getB32 rec.params.bv i := admit32_of_finite _ (hBv i hi).1
  have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  rw [hAdG, hAdV]
  have hWG := widen_fin_val _ (hBg i hi).1
  have hWV := widen_fin_val _ (hBv i hi).1
  let innerStep := fun (p : Binary64 × Binary64) (k : Nat) =>
    let idx := i * 16 + k
    let ch := getNat rec.wiring.inIdx idx
    let xk := getB32 obs ch
    if xk == .zero then p
    else
      let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
      let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 rec.params.wg idx))
      let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 rec.params.wv idx))
      (p.1.add (wg64.mul x64), p.2.add (wv64.mul x64))
  have hLoop : ∀ rem start (zg zv : Binary64), start + rem = 16 →
      zg.Finite → numerical64 zg = numerical32 (getB32 rec.params.bg i) →
      zv.Finite →
      |numerical64 zv - (numerical32 (getB32 rec.params.bv i) +
        ∑ k ∈ Finset.range start,
          numerical32 (getB32 rec.params.wv (i * 16 + k)) *
            numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))| ≤
        (start : ℚ) * (1 / 100000000) →
      let p := foldNatRec rem start (zg, zv) innerStep
      p.1.Finite ∧ numerical64 p.1 = numerical32 (getB32 rec.params.bg i) ∧ p.2.Finite ∧
      |numerical64 p.2 - (numerical32 (getB32 rec.params.bv i) +
        ∑ k ∈ Finset.range 16,
          numerical32 (getB32 rec.params.wv (i * 16 + k)) *
            numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))| ≤
        16 * (1 / 100000000) := by
    intro rem; induction rem with
    | zero =>
      intro start zg zv hS hZgF hZgV hZvF hZvE
      unfold foldNatRec; dsimp only
      have : start = 16 := by omega
      subst this; exact ⟨hZgF, hZgV, hZvF, by simpa using hZvE⟩
    | succ rem ih =>
      intro start zg zv hS hZgF hZgV hZvF hZvE
      unfold foldNatRec; dsimp only [innerStep]
      have hCh : getNat rec.wiring.inIdx (i * 16 + start) =
          Acorn.Cslu.slotChannel 64 8 i start := hInIdx i start hi (by omega)
      rw [hCh]
      have hSumStep : ∑ k ∈ Finset.range (start + 1),
          numerical32 (getB32 rec.params.wv (i * 16 + k)) *
            numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)) =
          (∑ k ∈ Finset.range start,
            numerical32 (getB32 rec.params.wv (i * 16 + k)) *
              numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))) +
          numerical32 (getB32 rec.params.wv (i * 16 + start)) *
            numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i start)) :=
        Finset.sum_range_succ _ start
      by_cases hX0 : (getB32 obs (Acorn.Cslu.slotChannel 64 8 i start) == .zero) = true
      · rw [ite_eq_left hX0]
        have hX0Eq : getB32 obs (Acorn.Cslu.slotChannel 64 8 i start) = .zero := beq_iff_eq.mp hX0
        refine ih (start + 1) zg zv (by omega) hZgF hZgV hZvF ?_
        rw [hSumStep, hX0Eq, b32_zero_num, mul_zero, add_zero]
        have hCast : ((start + 1 : Nat) : ℚ) = (start : ℚ) + 1 := by push_cast; ring
        rw [hCast]; linarith
      · rw [ite_eq_right hX0, hWg, hAd0, hW0]
        have hXF := hObsFB (Acorn.Cslu.slotChannel 64 8 i start)
        have hWVF := hWv i start hi (by omega)
        rw [admitCsluOp_default, admitCsluOp_default,
          admit32_of_finite _ hXF.1, admit32_of_finite _ hWVF.1]
        have hWX := widen_fin_val _ hXF.1
        have hWWv := widen_fin_val _ hWVF.1
        have hMZ := mul64_zero_left isZero64_zero hWX.1
        have hZg' := add64_zero_right hZgF hMZ (by
          rw [hZgV]; exact (hBg i hi).2.trans (by norm_num))
        have hProd := binary64_mul_finite_error _ _ hWWv.1 hWX.1 (by
          rw [hWWv.2, hWX.2, abs_mul]
          nlinarith [hWVF.2.1, hXF.2,
            abs_nonneg (numerical32 (getB32 rec.params.wv (i * 16 + start))),
            abs_nonneg (numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i start)))])
        have hSumB : |∑ k ∈ Finset.range start,
            numerical32 (getB32 rec.params.wv (i * 16 + k)) *
              numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))| ≤ 16 := by
          have hT := Finset.abs_sum_le_sum_abs
            (fun k => numerical32 (getB32 rec.params.wv (i * 16 + k)) *
              numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))) (Finset.range start)
          have hEach : ∑ k ∈ Finset.range start,
              |numerical32 (getB32 rec.params.wv (i * 16 + k)) *
                numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))| ≤
              ∑ _k ∈ Finset.range start, (1 : ℚ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkl : k < start := Finset.mem_range.mp hk
            rw [abs_mul]
            have h1 := (hWv i k hi (by omega)).2.1
            have h2 := (hObsFB (Acorn.Cslu.slotChannel 64 8 i k)).2
            nlinarith [abs_nonneg (numerical32 (getB32 rec.params.wv (i * 16 + k))),
              abs_nonneg (numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hEach
          have hStLe : (start : ℚ) ≤ 16 := by exact_mod_cast (by omega : start ≤ 16)
          linarith
        have hZvB : |numerical64 zv| ≤ 18 := by
          have h1 := abs_le.mp hZvE; have h2 := abs_le.mp (hBv i hi).2; have h3 := abs_le.mp hSumB
          have hStLe : (start : ℚ) ≤ 16 := by exact_mod_cast (by omega : start ≤ 16)
          rw [abs_le]; constructor <;> linarith
        have hProdB : |numerical64 ((Conversion.widen (getB32 rec.params.wv
            (i * 16 + start))).mul (Conversion.widen (getB32 obs
            (Acorn.Cslu.slotChannel 64 8 i start))))| ≤ 2 := by
          have h1 := abs_le.mp hProd.2; rw [hWWv.2, hWX.2] at h1
          have hM : |numerical32 (getB32 rec.params.wv (i * 16 + start)) *
              numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i start))| ≤ 1 := by
            rw [abs_mul]
            nlinarith [hWVF.2.1, hXF.2,
              abs_nonneg (numerical32 (getB32 rec.params.wv (i * 16 + start))),
              abs_nonneg (numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i start)))]
          have hM' := abs_le.mp hM; rw [abs_le]; constructor <;> linarith
        have hZv' := binary64_add_finite_error zv _ hZvF hProd.1 (by
          have hTri := abs_add_le (numerical64 zv)
            (numerical64 ((Conversion.widen (getB32 rec.params.wv (i * 16 + start))).mul
              (Conversion.widen (getB32 obs (Acorn.Cslu.slotChannel 64 8 i start)))))
          linarith)
        refine ih (start + 1) _ _ (by omega) hZg'.1 (hZg'.2.trans hZgV) hZv'.1 ?_
        rw [hSumStep]
        have h1 := abs_le.mp hZv'.2; have h2 := abs_le.mp hProd.2; have h3 := abs_le.mp hZvE
        rw [hWWv.2, hWX.2] at h2
        have hCast : ((start + 1 : Nat) : ℚ) = (start : ℚ) + 1 := by push_cast; ring
        rw [hCast, abs_le]; constructor <;> linarith
  unfold foldNat
  have hL := hLoop 16 0 (Conversion.widen (getB32 rec.params.bg i))
    (Conversion.widen (getB32 rec.params.bv i)) rfl hWG.1 hWG.2 hWV.1 (by rw [hWV.2]; simp)
  change (∃ zv : Binary32, _)
  generalize hPDef : foldNatRec 16 0
    (Conversion.widen (getB32 rec.params.bg i), Conversion.widen (getB32 rec.params.bv i))
    innerStep = p at hL ⊢
  have hNarG := narrow_eq_of_val hL.1 (hBg i hi).1 ((hBg i hi).2.trans (by norm_num)) hL.2.1
  have hGEq : Acorn.Cslu.unitAct32 .gate
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.1)) =
      Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i) := by
    rw [admitCsluOp_default, admit32_of_finite _ hNarG.1]
    by_cases hNz : numerical32 (getB32 rec.params.bg i) = 0
    · rcases zero_or_negZero_of_numerical_eq_zero _ (hBg i hi).1 hNz with hZ | hZ
      · rw [hZ]
        rcases zero_or_negZero_of_numerical_eq_zero _ hNarG.1 (hNarG.2.trans hNz) with hN | hN
        · rw [hN]
        · rw [hN, unitAct32_gate_negZero]
      · rw [hZ]
        rcases zero_or_negZero_of_numerical_eq_zero _ hNarG.1 (hNarG.2.trans hNz) with hN | hN
        · rw [hN, unitAct32_gate_negZero]
        · rw [hN]
    · rw [eq_of_numerical32_eq_ne_zero _ _ hNarG.1 (hBg i hi).1 hNarG.2 hNz]
  have hSumB16 : |∑ k ∈ Finset.range 16,
      numerical32 (getB32 rec.params.wv (i * 16 + k)) *
        numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))| ≤ 16 := by
    have hT := Finset.abs_sum_le_sum_abs
      (fun k => numerical32 (getB32 rec.params.wv (i * 16 + k)) *
        numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))) (Finset.range 16)
    have hE : ∑ k ∈ Finset.range 16,
        |numerical32 (getB32 rec.params.wv (i * 16 + k)) *
          numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k))| ≤
        ∑ _k ∈ Finset.range 16, (1 : ℚ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkl : k < 16 := Finset.mem_range.mp hk
      rw [abs_mul]
      nlinarith [(hWv i k hi hkl).2.1, (hObsFB (Acorn.Cslu.slotChannel 64 8 i k)).2,
        abs_nonneg (numerical32 (getB32 rec.params.wv (i * 16 + k))),
        abs_nonneg (numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))]
    exact hT.trans (by simpa [Finset.sum_const, Finset.card_range] using hE)
  have hP2B : |numerical64 p.2| ≤ 18 := by
    have h1 := abs_le.mp hL.2.2.2; have h2 := abs_le.mp (hBv i hi).2
    have h3 := abs_le.mp hSumB16; rw [abs_le]; constructor <;> linarith
  have hNarV := narrow_err_le p.2 hL.2.2.1 5 (1 / 200000) (by decide) (by decide) (by norm_num)
    (by
      have h32 : (2 : ℚ) ^ (5 : Int) = 32 := by norm_num
      rw [h32]; linarith)
  have hAdNV : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.2) =
      Conversion.narrow p.2 := admit32_of_finite _ hNarV.1
  refine ⟨Conversion.narrow p.2, hNarV.1, ?_, ?_⟩
  · have h1 := abs_le.mp hNarV.2; have h2 := abs_le.mp hL.2.2.2
    rw [abs_le]; constructor <;> linarith
  · change (Acorn.Cslu.unitAct32 .gate
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.1)),
      Acorn.Cslu.unitAct32 .value
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.2)),
      Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i)
        (Acorn.Cslu.unitAct32 .gate
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.1)))
        (Acorn.Cslu.unitAct32 .value
          (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow p.2)))) = _
    rw [hGEq, hAdNV]

theorem recForward_perc_t5 (rec : Acorn.Cslu.RecState) (obs : Array Binary32) (cPos : Bool)
    (hObs : ∀ j, getB32 obs j =
      if 32 ≤ j ∧ j < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ j ∧ j < 52 then cPos32 else .zero)
    (hInIdx : ∀ u k, u < 16 → k < 16 →
      getNat rec.wiring.inIdx (u * 16 + k) = Acorn.Cslu.slotChannel 64 8 u k)
    (hBg : ∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      |numerical32 (getB32 rec.params.bg i)| ≤ 8)
    (hBv : ∀ i, i < 16 → (getB32 rec.params.bv i).Finite ∧
      |numerical32 (getB32 rec.params.bv i)| ≤ 1)
    (hWg : ∀ idx, getB32 rec.params.wg idx = .zero)
    (hWv : ∀ i k, i < 16 → k < 16 →
      (getB32 rec.params.wv (i * 16 + k)).Finite ∧
      |numerical32 (getB32 rec.params.wv (i * 16 + k))| ≤ 1 ∧
      (percSlotKind i k = 0 → getB32 rec.params.wv (i * 16 + k) = .zero)) :
    let out := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs).val
    ∀ i, i < 16 →
      ∃ zv : Binary32,
        let g := Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i)
        let v := Acorn.Cslu.unitAct32 .value zv
        zv.Finite ∧
        |numerical32 zv - (numerical32 (getB32 rec.params.bv i) +
          ∑ k ∈ Finset.range 16,
            numerical32 (getB32 rec.params.wv (i * 16 + k)) *
              numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))| ≤ 1 / 100000 ∧
        getB32 out.1 i = g ∧ getB32 out.2.1 i = v ∧
        getB32 out.2.2 i = Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i) g v := by
  dsimp only
  have hUnit : ∀ i, i < 16 →
      ∃ zv : Binary32,
        let g := Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i)
        let v := Acorn.Cslu.unitAct32 .value zv
        zv.Finite ∧
        |numerical32 zv - (numerical32 (getB32 rec.params.bv i) +
          ∑ k ∈ Finset.range 16,
            numerical32 (getB32 rec.params.wv (i * 16 + k)) *
              numerical32 (getB32 obs (Acorn.Cslu.slotChannel 64 8 i k)))| ≤ 1 / 100000 ∧
        (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) rec obs i).val =
          (g, v, Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i) g v) :=
    fun i hi => recForward_perc_t5_unit rec obs cPos i hi hObs hInIdx hBg hBv hWg hWv
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg at hUnit ⊢
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  intro i hi
  obtain ⟨zv, hZvF, hZvE, hU⟩ := hUnit i hi
  have hG := recForwardCosted_get cfg rec obs hMU i hi
  dsimp only at hG
  rw [hU] at hG
  exact ⟨zv, hZvF, hZvE, hG⟩


end AcornVerif.V2.CsluPerceiving
