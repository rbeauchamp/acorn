module

public import AcornVerif.V2.CsluPerceivingInv

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluZeroObs

theorem realTanh_small_bounds (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |realTanh x| ≤ |x| ∧
    |realTanh x - x| ≤ |x| ^ 3 / 2 ∧
    (∀ c L : ℝ, 0 ≤ L → -L ≤ c * x → -L ≤ c * realTanh x) := by
  have hNonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 →
      t - t ^ 3 / 2 ≤ realTanh t ∧ realTanh t ≤ t := by
    intro t ht0 htB
    have hU : |(2 * t : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hExp := Real.exp_bound (x := 2 * t) hU (n := 4) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
      pow_zero, pow_one] at hExp
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t)] at hExp
    have hE := abs_le.mp hExp
    have hDen : 0 < 1 + Real.exp (2 * t) := by linarith [Real.exp_pos (2 * t)]
    have hTanhEq : realTanh t = (Real.exp (2 * t) - 1) / (1 + Real.exp (2 * t)) := by
      rw [realTanh_eq_expm1]; congr 1; ring
    rw [hTanhEq]
    constructor
    · rw [le_div_iff₀ hDen]
      have hT4 : t ^ 4 ≤ t ^ 3 / 4 := by
        have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
        nlinarith only [h3, htB, show t ^ 4 = t ^ 3 * t by ring]
      have hT5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
      have hT6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
      have hT7 : t ^ 7 ≤ t ^ 3 / 256 := by
        have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
        have h4 : t ^ 4 ≤ 1 / 256 := by
          have h2 : t ^ 2 ≤ 1 / 16 := by nlinarith only [ht0, htB]
          have h20 : 0 ≤ t ^ 2 := sq_nonneg t
          nlinarith only [h2, h20, show t ^ 4 = t ^ 2 * t ^ 2 by ring]
        nlinarith only [h3, h4, show t ^ 7 = t ^ 3 * t ^ 4 by ring]
      have hLo : 1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 - (5 / 6) * t ^ 4 ≤ Real.exp (2 * t) := by
        linarith only [hE.1]
      have hCoef : 0 ≤ 1 - t + t ^ 3 / 2 := by
        have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3; linarith only [htB, h3]
      have hMul := mul_le_mul_of_nonneg_left hLo hCoef
      have hId : (1 - t + t ^ 3 / 2) * (1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 - (5 / 6) * t ^ 4) -
          (1 + t - t ^ 3 / 2) =
          (1 / 3) * t ^ 3 - (7 / 6) * t ^ 4 + (11 / 6) * t ^ 5 + (2 / 3) * t ^ 6 -
          (5 / 12) * t ^ 7 := by ring
      have hPos : 0 ≤ (1 - t + t ^ 3 / 2) *
          (1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 - (5 / 6) * t ^ 4) - (1 + t - t ^ 3 / 2) := by
        rw [hId]; linarith only [hT4, hT5, hT6, hT7, show 0 ≤ t ^ 3 from pow_nonneg ht0 3]
      linarith only [hMul, hPos]
    · rw [div_le_iff₀ hDen]
      have hHi : Real.exp (2 * t) ≤ 1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (5 / 6) * t ^ 4 := by
        linarith only [hE.2]
      have hCoef : 0 ≤ 1 - t := by linarith only [htB]
      have hMul := mul_le_mul_of_nonneg_left hHi hCoef
      have hId : (1 - t) * (1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (5 / 6) * t ^ 4) - (1 + t) =
          -(2 / 3) * t ^ 3 - (1 / 2) * t ^ 4 - (5 / 6) * t ^ 5 := by ring
      have hNeg : (1 - t) * (1 + 2 * t + 2 * t ^ 2 + (4 / 3) * t ^ 3 + (5 / 6) * t ^ 4) -
          (1 + t) ≤ 0 := by
        rw [hId]
        have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
        have h4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
        have h5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
        linarith only [h3, h4, h5]
      linarith only [hMul, hNeg]
  have hMain : |realTanh x| ≤ |x| ∧ |realTanh x - x| ≤ |x| ^ 3 / 2 := by
    by_cases hx0 : 0 ≤ x
    · have h := hNonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
      rw [abs_of_nonneg hx0, abs_of_nonneg (realTanh_nonneg_of_nonneg hx0)]
      exact ⟨h.2, abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2, pow_nonneg hx0 3]⟩⟩
    · push Not at hx0
      have hxN : 0 ≤ -x := by linarith
      have h := hNonneg (-x) hxN (by rwa [abs_of_neg hx0] at hx)
      have hOdd : realTanh (-x) = -realTanh x := realTanh_odd x
      rw [abs_of_neg hx0, show |realTanh x| = |-realTanh x| from (abs_neg _).symm, ← hOdd,
        abs_of_nonneg (realTanh_nonneg_of_nonneg hxN)]
      refine ⟨h.2, ?_⟩
      rw [show realTanh x - x = -(realTanh (-x) - (-x)) by linarith only [hOdd], abs_neg]
      exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2, pow_nonneg hxN 3]⟩
  refine ⟨hMain.1, hMain.2, fun c L hL hCX => ?_⟩
  by_cases hSign : 0 ≤ c * x
  · have hTS : 0 ≤ c * realTanh x := by
      by_cases hx0 : 0 ≤ x
      · have hT0 := realTanh_nonneg_of_nonneg hx0
        by_cases hc0 : 0 ≤ c
        · exact mul_nonneg hc0 hT0
        · have hxZ : x = 0 := by
            by_contra hNe
            have hxP : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hNe)
            nlinarith only [hxP, hc0, hSign]
          rw [hxZ, show realTanh 0 = 0 by rw [realTanh_eq_expm1]; norm_num, mul_zero]
      · push Not at hx0
        have hT0 : realTanh x ≤ 0 := by
          have h := realTanh_nonneg_of_nonneg (show 0 ≤ -x by linarith)
          rw [realTanh_odd] at h; linarith
        have hc0 : c ≤ 0 := by nlinarith only [hx0, hSign]
        exact mul_nonneg_of_nonpos_of_nonpos hc0 hT0
    linarith only [hL, hTS]
  · have hAbs : |c * realTanh x| ≤ |c * x| := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hMain.1 (abs_nonneg c)
    have hNeg : |c * x| = -(c * x) := abs_of_neg (lt_of_not_ge hSign)
    have hB := (abs_le.mp (hAbs.trans (le_of_eq hNeg))).1
    linarith only [hB, hCX]

theorem unitAct32_value_small_props (x : Binary32) (hx : x.Finite)
    (hxB : |numerical32 x| ≤ 1 / 4) :
    (Acorn.Cslu.unitAct32 .value x).Finite ∧
    |numerical32 (Acorn.Cslu.unitAct32 .value x)| ≤ |numerical32 x| + 1 / 4000000 ∧
    |numerical32 (Acorn.Cslu.unitAct32 .value x) - numerical32 x| ≤
      |numerical32 x| ^ 3 / 2 + 1 / 4000000 ∧
    (∀ c L : ℚ, 0 ≤ L → -L ≤ c * numerical32 x →
      -L - |c| / 4000000 ≤ c * numerical32 (Acorn.Cslu.unitAct32 .value x)) := by
  have hU := AcornVerif.Intent.CsluImplementation.unitAct32_props x
  have hErr : |(numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ) -
      realTanh (numerical32 x : ℝ)| ≤ 1 / 4000000 :=
    (hU.2.2.2.2.2.2.2.2 hx).trans (by norm_num)
  have hxR : |(numerical32 x : ℝ)| ≤ 1 / 4 := by
    have h := Rat.cast_le (K := ℝ).mpr hxB; simpa using h
  have hRT := realTanh_small_bounds (numerical32 x : ℝ) hxR
  refine ⟨hU.2.2.2.1, ?_, ?_, fun c L hL hCX => ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ)
      (realTanh (numerical32 x : ℝ))
    linarith only [h1, hErr, hRT.1]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hErr; have h2 := abs_le.mp hRT.2.1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hCXR : -(L : ℝ) ≤ (c : ℝ) * (numerical32 x : ℝ) := by exact_mod_cast hCX
    have hBase := hRT.2.2 (c : ℝ) (L : ℝ) hLR hCXR
    have hDiff : |(c : ℝ) * ((numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ) -
        realTanh (numerical32 x : ℝ))| ≤ |(c : ℝ)| / 4000000 := by
      rw [abs_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hErr) (abs_nonneg _)
    have hD := (abs_le.mp hDiff).1
    linarith only [hBase, hD]

theorem unitAct32_gate_eq_initBg (i : Nat) (hi : i < 16) (x : Binary32) (hx : x.Finite)
    (hVal : numerical32 x = numerical32 (Acorn.Cslu.initBgForUnit i)) :
    Acorn.Cslu.unitAct32 .gate x = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨ i / 2 = 5 ∨
      i / 2 = 6 ∨ i / 2 = 7 := by omega
  by_cases hI0 : i / 2 = 0
  · have hBgEq : Acorn.Cslu.initBgForUnit i = .zero := by
      unfold Acorn.Cslu.initBgForUnit; rw [hI0]; rfl
    rw [hBgEq] at hVal ⊢
    rcases zero_or_negZero_of_numerical_eq_zero x hx (hVal.trans b32_zero_num) with rfl | rfl
    · rfl
    · exact CsluPerceiving.unitAct32_gate_negZero
  · have hBgF : (Acorn.Cslu.initBgForUnit i).Finite := by
      unfold Acorn.Cslu.initBgForUnit
      rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hNZ : numerical32 (Acorn.Cslu.initBgForUnit i) ≠ 0 := by
      intro hZ
      rcases zero_or_negZero_of_numerical_eq_zero _ hBgF hZ with hEq | hEq <;>
        (unfold Acorn.Cslu.initBgForUnit at hEq
         rcases hC with h | h | h | h | h | h | h | h
         · exact absurd h hI0
         · rw [h] at hEq; cases hEq
         · rw [h] at hEq; cases hEq
         · rw [h] at hEq; cases hEq
         · rw [h] at hEq; cases hEq
         · rw [h] at hEq; cases hEq
         · rw [h] at hEq; cases hEq
         · rw [h] at hEq; cases hEq)
    rw [eq_of_numerical32_eq_ne_zero x (Acorn.Cslu.initBgForUnit i) hx hBgF hVal hNZ]


theorem csluStep32_zero_hPrev_approx (g v : Binary32) (hg : g.Finite) (hv : v.Finite)
    (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 1 / 2) (hvB : |numerical32 v| ≤ 1 / 4) :
    (Acorn.Cslu.csluStep32 .zero g v).Finite ∧
    |numerical32 (Acorn.Cslu.csluStep32 .zero g v) - numerical32 g * numerical32 v| ≤
      2 / 100000000 := by
  have hF := (AcornVerif.Intent.CsluImplementation.csluStep32_props .zero g v).1
  unfold Acorn.Cslu.csluStep32 at hF ⊢; dsimp only at hF ⊢
  rw [admit32_of_finite Binary32.zero b32_zero_fin, admit32_of_finite g hg, admit32_of_finite v hv]
    at hF ⊢
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  rw [hW0] at hF ⊢
  have hWG := Conversion.widen_finite g hg
  have hWV := Conversion.widen_finite v hv
  have hWGV := numerical_widen_exact g hg
  have hWVV := numerical_widen_exact v hv
  have hOm := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g) one64_finite hWG
    (by rw [one64_val, hWGV, abs_le]; constructor <;> linarith only [hg0, hg1])
  have hL0 := mul64_zero_right hOm.1 isZero64_zero
  have hProdB : |numerical32 g * numerical32 v| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hg0]; nlinarith only [hg0, hg1, hvB, abs_nonneg (numerical32 v)]
  have hR := binary64_mul_finite_error (Conversion.widen g) (Conversion.widen v) hWG hWV
    (by rw [hWGV, hWVV]; exact hProdB.trans (by norm_num))
  have hRB : |numerical64 ((Conversion.widen g).mul (Conversion.widen v))| ≤ 1 / 4 := by
    have h1 := abs_le.mp hR.2; rw [hWGV, hWVV] at h1
    have h2 := abs_le.mp hProdB; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hAdd := binary64_add_finite_error _ _ hL0.1 hR.1 (by
    rw [hL0.2, zero_add]; exact hRB.trans (by norm_num))
  set sum64 := ((PortableTrig.one64.sub (Conversion.widen g)).mul PortableTrig.zero64).add
    ((Conversion.widen g).mul (Conversion.widen v))
  have hAddB : |numerical64 sum64| ≤ 1 / 4 := by
    have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hR.2
    rw [hL0.2, zero_add] at h1; rw [hWGV, hWVV] at h2
    have h3 := abs_le.mp hProdB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hNar := narrow_err_le sum64 hAdd.1 (-2) (16 / 1000000000) (by decide) (by decide)
    (by norm_num) (by rw [show (2 : ℚ) ^ (-2 : Int) = 1 / 4 by norm_num]; exact hAddB)
  rw [admit32_of_finite _ hNar.1]
  refine ⟨hNar.1, ?_⟩
  have h1 := abs_le.mp hNar.2
  have h2 : |numerical64 sum64 - numerical32 g * numerical32 v| ≤ 1 / 1000000000 := by
    have ha := abs_le.mp hAdd.2; have hr := abs_le.mp hR.2
    rw [hL0.2, zero_add] at ha; rw [hWGV, hWVV] at hr
    rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hr.1, hr.2]
  have h2' := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2]

theorem forwardPool0Unit_zero_bias_exact (sp : SparseParams) (obs : Array Binary32)
    (u : Nat) (hObs : ∀ i, getB32 obs i = .zero)
    (hValB : getB32 sp.valB u = .zero) (hGateB : getB32 sp.gateB u = .zero) :
    let res := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp obs u).val
    (res.1 = .zero ∨ res.1 = ⟨0x80000000⟩) ∧ res.2.1 = .zero ∧ res.2.2 = .zero := by
  have hE := forwardPool0Unit_empty_exact sp obs u hObs
    ⟨by rw [hValB]; exact b32_zero_fin, fun _ => hValB,
      by rw [hValB, b32_zero_num, abs_zero]; norm_num⟩
    ⟨by rw [hGateB]; exact b32_zero_fin, fun _ => hGateB,
      by rw [hGateB, b32_zero_num, abs_zero]; norm_num⟩
  dsimp only at hE ⊢
  by_cases hEv : u % 2 = 0
  · have h := hE.2.2.2.1 hEv; exact ⟨Or.inl h.1, h.2.1, h.2.2⟩
  · unfold Acorn.Cslu.forwardPool0UnitCosted foldNatCosted
    dsimp only; rw [costedBind_val, CostedWith.op_val]
    have hLoop : ∀ rem start (acc : Binary64 × Binary64),
        (foldNatRecCosted rem start acc fun (ps, qs) k =>
          let idxP := (u * 17 + k * 5) %
            max 1 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim
          let idxQ := (u * 17 +
            ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2 + k) * 5) %
            max 1 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim
          let xp := getB32 obs idxP
          let xq := getB32 obs idxQ
          let ps' := if xp == .zero then ps
            else ps.add ((Conversion.widen (getB32 sp.valW
              (u * ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2) +
                k))).mul (Conversion.widen xp))
          let qs' := if xq == .zero then qs
            else qs.add ((Conversion.widen (getB32 sp.gateW
              (u * ((Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2) +
                k))).mul (Conversion.widen xq))
          CostedWith.op .sparseForward (ps', qs')).val = acc := by
      intro rem; induction rem with
      | zero => intro _ _; unfold foldNatRecCosted; rw [CostedWith.op_val]
      | succ rem ih =>
        intro start acc; unfold foldNatRecCosted
        rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]; dsimp only
        rw [hObs, hObs]; simp only [beq_self_eq_true, ↓reduceIte]; exact ih (start + 1) acc
    rw [hLoop, hValB, hGateB]
    have hZ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          Binary32.zero))) = .zero := by
      unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
    rw [hZ]
    have hSp : sparseUnit32 (unitKindOf u) .zero .zero = .zero ∨
        sparseUnit32 (unitKindOf u) .zero .zero = ⟨0x80000000⟩ := by
      unfold unitKindOf; simp only [hEv, beq_iff_eq, ↓reduceIte]
      unfold sparseUnit32; dsimp only
      rw [admit32_of_finite Binary32.zero b32_zero_fin, tanh_zero]
      have hM := b32_signedZero_mul .zero (Portable.sigmoid .zero) (Or.inl rfl)
        (sigmoid_finite .zero b32_zero_fin)
      rcases hM with h | h <;> rw [h]
      · left; decide
      · right; decide
    exact ⟨hSp, rfl, rfl⟩

theorem percW0_other_close (seed : UInt64) (a0 : Fin 2) (i : Nat) (hi : i < 16) :
    |percW0 seed a0 i| ≤ 885 / 10000 ∧
    |percW0 seed (otherFin2 a0) i| ≤ 885 / 10000 ∧
    |percW0 seed a0 i + percW0 seed (otherFin2 a0) i| ≤ 1 / 100000 := by
  have hI := cslu_init_perc_props seed
  by_cases hEv : i % 2 = 0
  · have hW := hI.wMem i hi hEv
    unfold percW0
    rcases a0 with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · have hO : (otherFin2 ⟨0, by decide⟩).val = 1 := rfl
      rw [hO]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2⟩
    · have hO : (otherFin2 ⟨1, by decide⟩).val = 0 := rfl
      rw [hO]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨hW.2.2.2.1, hW.2.2.1, by rw [add_comm]; exact hW.2.2.2.2⟩
  · have hZ0 : percW0 seed a0 i = 0 := by
      unfold percW0; rw [hI.wMemOdd a0 i hi (by omega), b32_zero_num]
    have hZ1 : percW0 seed (otherFin2 a0) i = 0 := by
      unfold percW0; rw [hI.wMemOdd (otherFin2 a0) i hi (by omega), b32_zero_num]
    rw [hZ0, hZ1, add_zero, abs_zero]; exact ⟨by norm_num, by norm_num, by norm_num⟩


end AcornVerif.V2.CsluPerceivingSteps
