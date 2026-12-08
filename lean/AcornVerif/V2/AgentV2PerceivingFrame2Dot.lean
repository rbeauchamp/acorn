module

public import AcornVerif.V2.AgentV2PerceivingFrame2Rms
public import AcornVerif.V2.AgentV2SensitivityTrunk

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Dot

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.CompactTrunk AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2SensitivityFloat AcornVerif.V2.AgentV2SensitivityTrunk
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn AcornVerif.V2.AgentV2PerceivingFrame2Rtu
open AcornVerif.V2.AgentV2PerceivingFrame2Trunk AcornVerif.V2.AgentV2PerceivingFrame2Rms
open Float.Model (Format)

private abbrev probe2Cfg : AgentConfig := AgentConfig.default ⟨2, by decide⟩ (by decide)

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem f2d_r_consts :
    (1 / 1000000 : ℝ) ≤ 9 / 100 ∧
    (1 / 1000000 : ℝ) + 2 / 1000 ≤ 3 / 1000 ∧
    (1 / 1000000 : ℝ) ≤ 1 / 100000 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := q_le_to_r (by decide +kernel : (1 / 1000000 : ℚ) ≤ 9 / 100)
    rwa [Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofNat,
      Rat.cast_ofNat] at h
  · have h := q_le_to_r (by decide +kernel : (1 / 1000000 : ℚ) + 2 / 1000 ≤ 3 / 1000)
    rwa [Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat] at h
  · have h := q_le_to_r (by decide +kernel : (1 / 1000000 : ℚ) ≤ 1 / 100000)
    rwa [Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofNat] at h

private theorem r_tanh_q_cube {lo x : ℚ} (hx : 0 ≤ x) (h : lo ≤ x - x ^ 3 / 3) :
    (lo : ℝ) ≤ realTanh (x : ℝ) := by
  have h1 : (lo : ℝ) ≤ (x : ℝ) - (x : ℝ) ^ 3 / 3 := by
    have hq := q_le_to_r h
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hq
    exact hq
  exact h1.trans (realTanh_ge_sub_cube (Rat.cast_nonneg.mpr hx))

private theorem realTanh_10_ge : (9 / 100 : ℝ) ≤ realTanh (1 / 10 : ℝ) := by
  have h := r_tanh_q_cube (lo := 9 / 100) (x := 1 / 10) (by decide +kernel) (by decide +kernel)
  rwa [Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofNat,
    Rat.cast_ofNat] at h

private theorem portableTanh_sign_of_ge_tenth (x : Binary32) (hx : x.Finite) :
    (1 / 10 ≤ numerical32 x → 0 ≤ numerical32 (Portable.tanh x)) ∧
    (numerical32 x ≤ -(1 / 10) → numerical32 (Portable.tanh x) ≤ 0) := by
  have hT := portableTanh_err_1e6 hx
  constructor
  · intro hGe
    have hR : (1 / 10 : ℝ) ≤ (numerical32 x : ℝ) := by
      have h := q_le_to_r hGe
      rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    have hM := realTanh_10_ge.trans (realTanh_mono hR)
    have h1 := le_sub_iff_add_le.mp (abs_le.mp hT.2).1
    have hC : (0 : ℝ) ≤ -(1 / 1000000 : ℝ) + 9 / 100 := by
      rw [neg_add_eq_sub, sub_nonneg]
      exact f2d_r_consts.1
    exact Rat.cast_le (K := ℝ).mp (by
      rw [Rat.cast_zero]
      exact hC.trans ((add_le_add le_rfl hM).trans h1))
  · intro hLe
    have hR : (1 / 10 : ℝ) ≤ -(numerical32 x : ℝ) := by
      have h := q_le_to_r (le_neg.mpr hLe)
      rwa [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    have hM := realTanh_10_ge.trans (realTanh_mono hR)
    rw [realTanh_odd] at hM
    have hC : (1 / 1000000 : ℝ) + -(9 / 100 : ℝ) ≤ 0 := by
      rw [← sub_eq_add_neg, sub_nonpos]
      exact f2d_r_consts.1
    exact Rat.cast_le (K := ℝ).mp (by
      rw [Rat.cast_zero]
      exact (sub_le_iff_le_add.mp (abs_le.mp hT.2).2).trans
        ((add_le_add le_rfl (le_neg.mp hM)).trans hC))

private theorem perceiving_tanh_layer_step (sg : ℚ) (hSg : |sg| = 1) (u1 u2 : ℚ)
    (hProd : 0 ≤ u1 * u2) (a1 a2 : Binary32) (ha1F : a1.Finite) (ha2F : a2.Finite)
    (e1 e2 : ℚ) (hE1 : |numerical32 a1 - sg * u1| ≤ e1)
    (hE2 : |numerical32 a2 - sg * u2| ≤ e2)
    (m1 m2 : ℚ) (hm1 : e1 + 1 / 10 ≤ m1) (hm2 : e2 + 1 / 10 ≤ m2)
    (hu1 : m1 ≤ |u1|) (hu2 : m2 ≤ |u2|) :
    0 ≤ numerical32 (Portable.tanh a1) * numerical32 (Portable.tanh a2) ∧
    realTanh ((|u1| - e1 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 (Portable.tanh a1) : ℝ)| ∧
    realTanh ((|u2| - e2 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 (Portable.tanh a2) : ℝ)| := by
  have hT1 := portableTanh_err_1e6 ha1F; have hT2 := portableTanh_err_1e6 ha2F
  have hSgnCase : sg = 1 ∨ sg = -1 := abs_eq zero_le_one |>.mp hSg
  have hProdSg : 0 ≤ (sg * u1) * (sg * u2) := by
    rcases hSgnCase with rfl | rfl
    · rw [one_mul, one_mul]; exact hProd
    · rw [neg_one_mul, neg_one_mul, neg_mul_neg]; exact hProd
  have ha1Abs : |u1| - e1 ≤ |numerical32 a1| :=
    q_abs_ge_of_sub hE1 (by rw [abs_mul, hSg, one_mul])
  have ha2Abs : |u2| - e2 ≤ |numerical32 a2| :=
    q_abs_ge_of_sub hE2 (by rw [abs_mul, hSg, one_mul])
  have hT1Lo : realTanh ((|u1| - e1 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 (Portable.tanh a1) : ℝ)| :=
    r_abs_ge_of_sub hT1.2 (by
      rw [realTanh_abs_eq]
      exact realTanh_mono (by rw [← Rat.cast_abs]; exact q_le_to_r ha1Abs))
  have hT2Lo : realTanh ((|u2| - e2 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 (Portable.tanh a2) : ℝ)| :=
    r_abs_ge_of_sub hT2.2 (by
      rw [realTanh_abs_eq]
      exact realTanh_mono (by rw [← Rat.cast_abs]; exact q_le_to_r ha2Abs))
  have hSameSign : 0 ≤ numerical32 (Portable.tanh a1) * numerical32 (Portable.tanh a2) := by
    have h1Pos : 1 / 10 ≤ |sg * u1| - e1 := by
      rw [abs_mul, hSg, one_mul]
      exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hm1.trans hu1)
    have h2Pos : 1 / 10 ≤ |sg * u2| - e2 := by
      rw [abs_mul, hSg, one_mul]
      exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hm2.trans hu2)
    have h1E := abs_le.mp hE1; have h2E := abs_le.mp hE2
    rcases le_or_gt 0 (sg * u1) with hp | hn
    · rw [abs_of_nonneg hp] at h1Pos
      have hPos1 : 0 < sg * u1 :=
        lt_of_lt_of_le (by decide +kernel)
          (h1Pos.trans (sub_le_self _ ((abs_nonneg _).trans hE1)))
      have hp2 : 0 ≤ sg * u2 :=
        not_lt.mp fun hLt => not_lt_of_ge hProdSg (mul_neg_of_pos_of_neg hPos1 hLt)
      rw [abs_of_nonneg hp2] at h2Pos
      have hGePos : ∀ {a u e : ℚ}, -e ≤ a - u → 1 / 10 ≤ u - e → 1 / 10 ≤ a := fun hE hP =>
        hP.trans (by rw [sub_eq_add_neg, add_comm]; exact le_sub_iff_add_le.mp hE)
      exact mul_nonneg ((portableTanh_sign_of_ge_tenth a1 ha1F).1 (hGePos h1E.1 h1Pos))
        ((portableTanh_sign_of_ge_tenth a2 ha2F).1 (hGePos h2E.1 h2Pos))
    · rw [abs_of_neg hn] at h1Pos
      have hn2 : sg * u2 ≤ 0 :=
        not_lt.mp fun hGt => not_lt_of_ge hProdSg (mul_neg_of_neg_of_pos hn hGt)
      rw [abs_of_nonpos hn2] at h2Pos
      have hLeNeg : ∀ {a u e : ℚ}, a - u ≤ e → 1 / 10 ≤ -u - e → a ≤ -(1 / 10) :=
        fun {_ _ e} hE hP => by
          have h1 := add_le_add (le_neg.mp (le_sub_iff_add_le.mp hP)) (le_refl e)
          have hEq : -(1 / 10 + e) + e = -(1 / 10) := by
            rw [neg_add, add_assoc, neg_add_cancel, add_zero]
          exact (sub_le_iff_le_add'.mp hE).trans (hEq ▸ h1)
      exact mul_nonneg_of_nonpos_of_nonpos
        ((portableTanh_sign_of_ge_tenth a1 ha1F).2 (hLeNeg h1E.2 h1Pos))
        ((portableTanh_sign_of_ge_tenth a2 ha2F).2 (hLeNeg h2E.2 h2Pos))
  exact ⟨hSameSign, hT1Lo, hT2Lo⟩

private theorem trunk_dot_narrow_err (d : Binary64) (s x eps dBound outBound : ℚ)
    (hdF : d.Finite) (hsAbs : |s| = 1) (hxLe : |x| ≤ outBound)
    (hDErr : |numerical64 d - s * x| ≤ eps)
    (hdB : outBound + eps ≤ 5) (hTot : eps + 1 / 1048576 ≤ dBound) :
    let pre := Conversion.narrow (d.add (Conversion.widen CompactTrunk.zeroWeight.value))
    pre.Finite ∧ |numerical32 pre - s * x| ≤ dBound := by
  have hSX : |s * x| ≤ outBound := by rw [abs_mul, hsAbs, one_mul]; exact hxLe
  have hDotB : |numerical64 d| ≤ 5 := (q_abs_le_of_sub hDErr hSX).trans hdB
  have hAdd := b64_add_zero_r d (Conversion.widen CompactTrunk.zeroWeight.value)
    hdF widenZeroWeight_fin widenZeroWeight_num (hDotB.trans (by decide +kernel))
  have hN := narrow_error_of_abs_le (d.add (Conversion.widen CompactTrunk.zeroWeight.value))
    hAdd.1 (by rw [hAdd.2]; exact hDotB.trans (by decide +kernel))
  refine ⟨hN.1, ?_⟩
  have hTri := abs_add_le
    (numerical32 (Conversion.narrow (d.add (Conversion.widen CompactTrunk.zeroWeight.value))) -
      numerical64 d)
    (numerical64 d - s * x)
  rw [sub_add_sub_cancel] at hTri
  have hN2 := hN.2; rw [hAdd.2] at hN2
  exact le_trans hTri (le_trans (add_le_add hN2 hDErr) (by rw [add_comm]; exact hTot))

private theorem forwardWithCache_hidden_get {shape : Shape} (cfg : CompactTrunk.Config)
    (trunk : TrunkState shape) (x : Vector Binary32 shape.inputDim) (k : Fin shape.hiddenDim) :
    (forwardWithCache cfg trunk x).hidden.get k =
      cfg.activation.apply (Conversion.narrow
        ((dot64 (trunk.wIn.get k) (rmsNorm x shape.inputPos cfg.rmsEps)).add
          (Conversion.widen (trunk.bHidden.get k).value))) := by
  unfold forwardWithCache; exact Vector.getElem_ofFn k.isLt

private theorem forwardWithCache_output_get {shape : Shape} (cfg : CompactTrunk.Config)
    (trunk : TrunkState shape) (x : Vector Binary32 shape.inputDim) (k : Fin shape.outputDim) :
    (forwardWithCache cfg trunk x).output.get k =
      Conversion.narrow ((dot64 (trunk.wOut.get k) (forwardWithCache cfg trunk x).hidden).add
        (Conversion.widen (trunk.bOut.get k).value)) := by
  unfold forwardWithCache; exact Vector.getElem_ofFn k.isLt

private theorem perceiving_trunk_hidden_bound (seed : UInt64)
    (trunk : TrunkState probe2Cfg.trunkShape)
    (hWIn : trunk.wIn = (State.initial probe2Cfg seed).trunk.wIn)
    (hBH : trunk.bHidden = Vector.replicate 16 CompactTrunk.zeroWeight)
    (x2 x4 : Vector Binary32 16)
    (hxN2Each : ∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      (ch.na0 : ℚ) / 1000 ≤
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        (ch.nbEnd : ℚ) / 1000 ∧
      |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        239 / 100)
    (hxN4Each : ∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      0 ≤ numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) *
        numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) ∧
      (ch.rM : ℚ) / 1000 *
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        76 / 25)
    (k : Fin 16) :
    let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let h2k := (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden.get k
    let h4k := (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden.get k
    0 ≤ numerical32 h2k * numerical32 h4k ∧
      realTanh ((|numerical32 (xN2.get k)| - 38 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
        |(numerical32 h2k : ℝ)| ∧
      realTanh ((|numerical32 (xN4.get k)| - 47 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
        |(numerical32 h4k : ℝ)| := by
  let s0 := State.initial probe2Cfg seed
  let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  let xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  let u := unitOfFin16 k
  let ch := v2TanhUnitChain u
  have hWInDiag : |numerical32 ((trunk.wIn.get k).get k).value| = 1 := by
    rw [hWIn]; obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry probe2Cfg seed k k
    rw [beq_self_eq_true, ite_eq_left rfl] at hw
    have hw' : ((s0.trunk.wIn.get k).get k) = v2DiagTrunkWeight w := hw
    rw [hw']; exact v2DiagTrunkWeight_abs w
  have hWInOff : ∀ j : Fin 16, j ≠ k →
      |numerical32 ((trunk.wIn.get k).get j).value| ≤ 1 / 1024 := fun j hNe => by
    rw [hWIn]; obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry probe2Cfg seed k j
    have hNeV : (k.val == j.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
    rw [hNeV, ite_eq_right Bool.false_ne_true] at hw
    have hw' : ((s0.trunk.wIn.get k).get j) = v2OffDiagInWeight w := hw
    rw [hw']; exact v2OffDiagInWeight_abs w
  have hDotIn2 := dot64_diag_dom_rowk (le_refl 16) k (trunk.wIn.get k) xN2 (1 / 1024) (239 / 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hWInDiag hWInOff
    (fun j => ⟨(hxN2Each j).1, (hxN2Each j).2.2.2⟩)
  have hDotIn4 := dot64_diag_dom_rowk (le_refl 16) k (trunk.wIn.get k) xN4 (1 / 1024) (76 / 25)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hWInDiag hWInOff
    (fun j => ⟨(hxN4Each j).1, (hxN4Each j).2.2.2⟩)
  have hBHk : trunk.bHidden.get k = CompactTrunk.zeroWeight := by
    rw [hBH]; exact Vector.getElem_replicate k.isLt
  let sIn : ℚ := numerical32 ((trunk.wIn.get k).get k).value
  let dIn2 := dot64 (trunk.wIn.get k) xN2
  let dIn4 := dot64 (trunk.wIn.get k) xN4
  let pre2 := Conversion.narrow (dIn2.add (Conversion.widen CompactTrunk.zeroWeight.value))
  let pre4 := Conversion.narrow (dIn4.add (Conversion.widen CompactTrunk.zeroWeight.value))
  have hPreIn2 := trunk_dot_narrow_err dIn2 sIn (numerical32 (xN2.get k)) (36 / 1000) (38 / 1000)
    (239 / 100) hDotIn2.1 hWInDiag (hxN2Each k).2.2.2 (hDotIn2.2.trans (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have hPreIn4 := trunk_dot_narrow_err dIn4 sIn (numerical32 (xN4.get k)) (45 / 1000) (47 / 1000)
    (76 / 25) hDotIn4.1 hWInDiag (hxN4Each k).2.2.2 (hDotIn4.2.trans (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have hHid2Eq : (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden.get k =
      Portable.tanh pre2 := by
    have h := forwardWithCache_hidden_get probe2Cfg.trunkCfg trunk x2 k
    change _ = _ at h; rw [hBHk] at h; exact h
  have hHid4Eq : (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden.get k =
      Portable.tanh pre4 := by
    have h := forwardWithCache_hidden_get probe2Cfg.trunkCfg trunk x4 k
    change _ = _ at h; rw [hBHk] at h; exact h
  have hm1Ok : (38 / 1000 : ℚ) + 1 / 10 ≤ (ch.na0 : ℚ) / 1000 := by
    dsimp only [ch]; generalize u = u'; fin_cases u' <;> decide +kernel
  have hm2Ok : (47 / 1000 : ℚ) + 1 / 10 ≤ ((ch.rM : ℚ) / 1000) * ((ch.na0 : ℚ) / 1000) := by
    dsimp only [ch]; generalize u = u'; fin_cases u' <;> decide +kernel
  have hrMNN : (0 : ℚ) ≤ (ch.rM : ℚ) / 1000 := by
    dsimp only [ch]; generalize u = u'; fin_cases u' <;> decide +kernel
  rw [hHid2Eq, hHid4Eq]
  exact perceiving_tanh_layer_step sIn hWInDiag (numerical32 (xN2.get k)) (numerical32 (xN4.get k))
    (hxN4Each k).2.1 pre2 pre4 hPreIn2.1 hPreIn4.1 (38 / 1000) (47 / 1000) hPreIn2.2 hPreIn4.2
    ((ch.na0 : ℚ) / 1000) (((ch.rM : ℚ) / 1000) * ((ch.na0 : ℚ) / 1000))
    hm1Ok hm2Ok (hxN2Each k).2.1
    ((mul_le_mul_of_nonneg_left (hxN2Each k).2.1 hrMNN).trans (hxN4Each k).2.2.1)

private theorem perceiving_trunk_out_err (row : Vector CompactTrunk.Weight32 16)
    (hid : Vector Binary32 16) (k : Fin 16) (out : Binary32)
    (hOut : out = Conversion.narrow ((dot64 row hid).add
      (Conversion.widen CompactTrunk.zeroWeight.value)))
    (hDiag : |numerical32 (row.get k).value| = 1)
    (hOff : ∀ i : Fin 16, i ≠ k → |numerical32 (row.get i).value| ≤ 1 / 8192)
    (hHid : ∀ i : Fin 16, (hid.get i).Finite ∧ |numerical32 (hid.get i)| ≤ 1) :
    out.Finite ∧
      |numerical32 out - numerical32 (row.get k).value * numerical32 (hid.get k)| ≤ 2 / 1000 := by
  have hDot := dot64_diag_dom_rowk (le_refl 16) k row hid (1 / 8192) 1
    (by decide +kernel) zero_le_one (by decide +kernel) (by decide +kernel) hDiag hOff hHid
  rw [hOut]
  exact trunk_dot_narrow_err (dot64 row hid) (numerical32 (row.get k).value)
    (numerical32 (hid.get k)) (19 / 10000) (2 / 1000) 1 hDot.1 hDiag (hHid k).2
    (hDot.2.trans (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private theorem perceiving_trunk_combine_tanh (u : Fin 8) (xN2k xN4k h2k h4k o2k o4k : Binary32)
    (sOut : ℚ) (hSOut : |sOut| = 1)
    (hxN2Lo : ((v2TanhUnitChain u).na0 : ℚ) / 1000 ≤ |numerical32 xN2k|)
    (hxN2Hi : |numerical32 xN2k| ≤ ((v2TanhUnitChain u).nbEnd : ℚ) / 1000)
    (hxN4Ge : ((v2TanhUnitChain u).rM : ℚ) / 1000 * |numerical32 xN2k| ≤ |numerical32 xN4k|)
    (hHidProd : 0 ≤ numerical32 h2k * numerical32 h4k)
    (hHid2 : realTanh ((|numerical32 xN2k| - 38 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 h2k : ℝ)|)
    (hHid4 : realTanh ((|numerical32 xN4k| - 47 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 h4k : ℝ)|)
    (ho2F : o2k.Finite) (ho4F : o4k.Finite)
    (ho2Err : |numerical32 o2k - sOut * numerical32 h2k| ≤ 2 / 1000)
    (ho4Err : |numerical32 o4k - sOut * numerical32 h4k| ≤ 2 / 1000) :
    let ch := v2TanhUnitChain u
    let z2k := Portable.tanh o2k
    let z4k := Portable.tanh o4k
    z2k.Finite ∧ z4k.Finite ∧
      (ch.aM : ℚ) / 1000 + (75 / 1000 : ℚ) * numerical32 xN2k ^ 2 ≤
        numerical32 z2k * numerical32 z4k ∧
      ((ch.v1First - 1 : Nat) : ℚ) / 1000 ≤ |numerical32 z2k| ∧ |numerical32 z2k| ≤ 1 := by
  let ch := v2TanhUnitChain u
  have hFirst := v2TanhUnit_first_bounds u
  dsimp only at hFirst
  have hxN2kLoR : (ch.na0 : ℝ) / 1000 ≤ |(numerical32 xN2k : ℝ)| := by
    have hR := q_le_to_r hxN2Lo
    rwa [Rat.cast_abs, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hR
  have hxN2kHiR : |(numerical32 xN2k : ℝ)| ≤ (ch.nbEnd : ℝ) / 1000 := by
    have hR := q_le_to_r hxN2Hi
    rwa [Rat.cast_abs, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hR
  have hrMNNR : (0 : ℝ) ≤ (ch.rM : ℝ) / 1000 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hTanhM1 : (ch.m1First : ℝ) / 1000 ≤ realTanh (|(numerical32 xN2k : ℝ)| - 38 / 1000) :=
    hFirst.1.trans (realTanh_mono (sub_le_sub_right hxN2kLoR _))
  have hTanhM2 : (ch.m2First : ℝ) / 1000 ≤
      realTanh (((ch.rM : ℝ) / 1000) * |(numerical32 xN2k : ℝ)| - 47 / 1000) :=
    hFirst.2.2.1.trans
      (realTanh_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left hxN2kLoR hrMNNR) _))
  have hArg4 : ((ch.rM : ℝ) / 1000) * |(numerical32 xN2k : ℝ)| - 47 / 1000 ≤
      ((|numerical32 xN4k| - 47 / 1000 : ℚ) : ℝ) := by
    have hR := q_le_to_r hxN4Ge
    rw [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_abs, Rat.cast_abs] at hR
    rw [Rat.cast_sub, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    exact sub_le_sub_right hR _
  rw [Rat.cast_sub, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hHid2
  have hHid2Lo : ((ch.m1First - 1 : Nat) : ℚ) / 1000 ≤ |numerical32 h2k| := by
    have hC : ((ch.m1First - 1 : Nat) : ℚ) / 1000 ≤
        (ch.m1First : ℚ) / 1000 - 1 / 1000000 := by
      dsimp only [ch]; fin_cases u <;> decide +kernel
    have hCR := q_le_to_r hC
    push_cast at hCR
    exact Rat.cast_le (K := ℝ).mp (by
      push_cast
      exact hCR.trans ((sub_le_sub_right hTanhM1 _).trans hHid2))
  have hHid4Lo : ((ch.m2First - 1 : Nat) : ℚ) / 1000 ≤ |numerical32 h4k| := by
    have hC : ((ch.m2First - 1 : Nat) : ℚ) / 1000 ≤
        (ch.m2First : ℚ) / 1000 - 1 / 1000000 := by
      dsimp only [ch]; fin_cases u <;> decide +kernel
    have hCR := q_le_to_r hC
    push_cast at hCR
    exact Rat.cast_le (K := ℝ).mp (by
      push_cast
      exact hCR.trans ((sub_le_sub_right (hTanhM2.trans (realTanh_mono hArg4)) _).trans hHid4))
  have hm1L2 : (2 / 1000 : ℚ) + 1 / 10 ≤ ((ch.m1First - 1 : Nat) : ℚ) / 1000 := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hm2L2 : (2 / 1000 : ℚ) + 1 / 10 ≤ ((ch.m2First - 1 : Nat) : ℚ) / 1000 := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hL2 := perceiving_tanh_layer_step sOut hSOut (numerical32 h2k) (numerical32 h4k)
    hHidProd o2k o4k ho2F ho4F (2 / 1000) (2 / 1000) ho2Err ho4Err
    (((ch.m1First - 1 : Nat) : ℚ) / 1000) (((ch.m2First - 1 : Nat) : ℚ) / 1000)
    hm1L2 hm2L2 hHid2Lo hHid4Lo
  have h1e6_2e3 := f2d_r_consts.2.1
  have h1e6_1e5 := f2d_r_consts.2.2
  have hz2Ge : realTanh (realTanh (|(numerical32 xN2k : ℝ)| - 38 / 1000) - 3 / 1000) -
      1 / 100000 ≤ |(numerical32 (Portable.tanh o2k) : ℝ)| := by
    have hArg : realTanh (|(numerical32 xN2k : ℝ)| - 38 / 1000) - 3 / 1000 ≤
        ((|numerical32 h2k| - 2 / 1000 : ℚ) : ℝ) := by
      rw [Rat.cast_sub, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      have h1 := sub_le_sub_right hHid2 (2 / 1000 : ℝ)
      rw [sub_sub] at h1
      exact (sub_le_sub_left h1e6_2e3 _).trans h1
    exact (sub_le_sub (realTanh_mono hArg) h1e6_1e5).trans hL2.2.1
  have hz4Ge : realTanh (realTanh (((ch.rM : ℝ) / 1000) * |(numerical32 xN2k : ℝ)| - 47 / 1000) -
      3 / 1000) - 1 / 100000 ≤ |(numerical32 (Portable.tanh o4k) : ℝ)| := by
    have hArg2 : realTanh (((ch.rM : ℝ) / 1000) * |(numerical32 xN2k : ℝ)| - 47 / 1000) -
        3 / 1000 ≤ ((|numerical32 h4k| - 2 / 1000 : ℚ) : ℝ) := by
      have hm := sub_le_sub_right ((sub_le_sub_right (realTanh_mono hArg4) _).trans hHid4)
        (2 / 1000 : ℝ)
      rw [Rat.cast_sub, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      rw [sub_sub] at hm
      exact (sub_le_sub_left h1e6_2e3 _).trans hm
    exact (sub_le_sub (realTanh_mono hArg2) h1e6_1e5).trans hL2.2.2
  have hPw := piecewise_tanh_prod_lower_v2 u hxN2kLoR hxN2kHiR
  have hProdEq : |numerical32 (Portable.tanh o2k)| * |numerical32 (Portable.tanh o4k)| =
      numerical32 (Portable.tanh o2k) * numerical32 (Portable.tanh o4k) := by
    rw [← abs_mul, abs_of_nonneg hL2.1]
  have hB2 : (ch.v1First : ℝ) / 1000 ≤
      realTanh (realTanh (|(numerical32 xN2k : ℝ)| - 38 / 1000) - 3 / 1000) :=
    hFirst.2.1.trans (realTanh_mono (sub_le_sub_right hTanhM1 _))
  have hB4 : (ch.v2First : ℝ) / 1000 ≤
      realTanh (realTanh (((ch.rM : ℝ) / 1000) * |(numerical32 xN2k : ℝ)| - 47 / 1000) -
        3 / 1000) :=
    hFirst.2.2.2.trans (realTanh_mono (sub_le_sub_right hTanhM2 _))
  have hv1Ge : ((ch.v1First - 1 : Nat) : ℝ) / 1000 ≤
      (ch.v1First : ℝ) / 1000 - 1 / 100000 := by
    have hC : ((ch.v1First - 1 : Nat) : ℚ) / 1000 ≤
        (ch.v1First : ℚ) / 1000 - 1 / 100000 := by
      dsimp only [ch]; fin_cases u <;> decide +kernel
    have hCR := q_le_to_r hC
    push_cast at hCR
    exact hCR
  have hv2Pos : (0 : ℝ) ≤ (ch.v2First : ℝ) / 1000 - 1 / 100000 := by
    have hC : (0 : ℚ) ≤ (ch.v2First : ℚ) / 1000 - 1 / 100000 := by
      dsimp only [ch]; fin_cases u <;> decide +kernel
    have hCR := q_le_to_r hC
    push_cast at hCR
    exact hCR
  have hz2Pos : (0 : ℝ) ≤
      realTanh (realTanh (|(numerical32 xN2k : ℝ)| - 38 / 1000) - 3 / 1000) - 1 / 100000 := by
    have h0 : (0 : ℝ) ≤ ((ch.v1First - 1 : Nat) : ℝ) / 1000 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact (h0.trans hv1Ge).trans (sub_le_sub_right hB2 _)
  have hz4Pos : (0 : ℝ) ≤
      realTanh (realTanh (((ch.rM : ℝ) / 1000) * |(numerical32 xN2k : ℝ)| - 47 / 1000) -
        3 / 1000) - 1 / 100000 :=
    hv2Pos.trans (sub_le_sub_right hB4 _)
  have hTB2 := tanh_bounds _ ho2F
  refine ⟨tanh_finite _ ho2F, tanh_finite _ ho4F, ?_, ?_, abs_le.mpr ⟨hTB2.1, hTB2.2⟩⟩
  · exact Rat.cast_le (K := ℝ).mp (by
      rw [← hProdEq, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_abs,
        Rat.cast_abs, Rat.cast_div, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      have hMul := mul_le_mul hz2Ge hz4Ge hz4Pos (hz2Pos.trans hz2Ge)
      rw [sq_abs] at hPw
      exact hPw.trans hMul)
  · exact Rat.cast_le (K := ℝ).mp (by
      push_cast
      exact hv1Ge.trans ((sub_le_sub_right hB2 _).trans hz2Ge))

private theorem perceiving_trunk_entry_bound (seed : UInt64)
    (trunk : TrunkState probe2Cfg.trunkShape)
    (hWIn : trunk.wIn = (State.initial probe2Cfg seed).trunk.wIn)
    (hWOut : trunk.wOut = (State.initial probe2Cfg seed).trunk.wOut)
    (hBH : trunk.bHidden = Vector.replicate 16 CompactTrunk.zeroWeight)
    (hBO : trunk.bOut = Vector.replicate 16 CompactTrunk.zeroWeight)
    (x2 x4 : Vector Binary32 16)
    (hx2F : ∀ j : Fin 16, (x2.get j).Finite) (hx4F : ∀ j : Fin 16, (x4.get j).Finite)
    (hxN2Each : ∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      (ch.na0 : ℚ) / 1000 ≤
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        (ch.nbEnd : ℚ) / 1000 ∧
      |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        239 / 100)
    (hxN4Each : ∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      0 ≤ numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) *
        numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) ∧
      (ch.rM : ℚ) / 1000 *
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        76 / 25)
    (k : Fin 16) :
    let ch := v2TanhUnitChain (unitOfFin16 k)
    let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let z2k := Portable.tanh ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k)
    let z4k := Portable.tanh ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k)
    z2k.Finite ∧ z4k.Finite ∧
      (ch.aM : ℚ) / 1000 + (75 / 1000 : ℚ) * numerical32 (xN2.get k) ^ 2 ≤
        numerical32 z2k * numerical32 z4k ∧
      ((ch.v1First - 1 : Nat) : ℚ) / 1000 ≤ |numerical32 z2k| ∧ |numerical32 z2k| ≤ 1 := by
  let s0 := State.initial probe2Cfg seed
  let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  let xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hL1 := perceiving_trunk_hidden_bound seed trunk hWIn hBH x2 x4 hxN2Each hxN4Each k
  have hWOutDiag : |numerical32 ((trunk.wOut.get k).get k).value| = 1 := by
    rw [hWOut]; obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry probe2Cfg seed k k
    rw [beq_self_eq_true, ite_eq_left rfl] at hw
    have hw' : ((s0.trunk.wOut.get k).get k) = v2DiagTrunkWeight w := hw
    rw [hw']; exact v2DiagTrunkWeight_abs w
  have hWOutOff : ∀ i : Fin 16, i ≠ k →
      |numerical32 ((trunk.wOut.get k).get i).value| ≤ 1 / 8192 := fun i hNe => by
    rw [hWOut]; obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry probe2Cfg seed k i
    have hNeV : (k.val == i.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
    rw [hNeV, ite_eq_right Bool.false_ne_true] at hw
    have hw' : ((s0.trunk.wOut.get k).get i) = v2OffDiagOutWeight w := hw
    rw [hw']; exact v2OffDiagOutWeight_abs w
  have hBOk : trunk.bOut.get k = CompactTrunk.zeroWeight := by
    rw [hBO]; exact Vector.getElem_replicate k.isLt
  have hOut2Eq : (forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k =
      Conversion.narrow ((dot64 (trunk.wOut.get k)
        (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden).add
        (Conversion.widen CompactTrunk.zeroWeight.value)) := by
    have h := forwardWithCache_output_get probe2Cfg.trunkCfg trunk x2 k
    change _ = _ at h; rw [hBOk] at h; exact h
  have hOut4Eq : (forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k =
      Conversion.narrow ((dot64 (trunk.wOut.get k)
        (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden).add
        (Conversion.widen CompactTrunk.zeroWeight.value)) := by
    have h := forwardWithCache_output_get probe2Cfg.trunkCfg trunk x4 k
    change _ = _ at h; rw [hBOk] at h; exact h
  have hHid2Fin := (compactTrunk_forwardWithCache_finite probe2Cfg.trunkCfg trunk x2 hx2F).2.1
  have hHid4Fin := (compactTrunk_forwardWithCache_finite probe2Cfg.trunkCfg trunk x4 hx4F).2.1
  have hO2 := perceiving_trunk_out_err (trunk.wOut.get k)
    (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden k
    ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k) hOut2Eq hWOutDiag hWOutOff
    hHid2Fin
  have hO4 := perceiving_trunk_out_err (trunk.wOut.get k)
    (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden k
    ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k) hOut4Eq hWOutDiag hWOutOff
    hHid4Fin
  exact perceiving_trunk_combine_tanh (unitOfFin16 k) (xN2.get k) (xN4.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k)
    (numerical32 ((trunk.wOut.get k).get k).value) hWOutDiag
    (hxN2Each k).2.1 (hxN2Each k).2.2.1 (hxN4Each k).2.2.1
    hL1.1 hL1.2.1 hL1.2.2 hO2.1 hO4.1 hO2.2 hO4.2

private theorem rtu_linearStep_proj_get {α : Type} (units obsDim : Nat)
    (proj : Acorn.DiagonalRtu.LinearUnitResult obsDim → α)
    (params : Acorn.DiagonalRtu.Params units obsDim)
    (st : Acorn.DiagonalRtu.LinearState units obsDim)
    (obs32 : Vector Binary32 obsDim) (u : Fin units) :
    (Vector.map proj (Vector.ofFn fun index =>
      (Acorn.DiagonalRtu.linearUnitStepCosted .tanh params st obs32 index).val)).get u =
      proj (Acorn.DiagonalRtu.linearUnitStepCosted .tanh params st obs32 u).val := by
  change (Vector.map proj _)[u.val]'u.isLt = _
  rw [Vector.getElem_map, Vector.getElem_ofFn, Fin.eta]

private theorem rtu_linearStep_unit_eq (units obsDim : Nat)
    (params : Acorn.DiagonalRtu.Params units obsDim)
    (st : Acorn.DiagonalRtu.LinearState units obsDim)
    (obs32 : Vector Binary32 obsDim) (u : Fin units)
    (nuLog : NuLogParam)
    (hNu : params.nuLog.get u = nuLog)
    (hTh : params.thetaLog.get u = ThetaLogParam.default) :
    let dyn := UnitDynamics.compute nuLog ThetaLogParam.default
    let step := (Acorn.DiagonalRtu.linearStepCosted .tanh params st obs32).val
    let p1 := linearPre1 dyn (Conversion.widen (st.h1.get u).value)
      (Conversion.widen (st.h2.get u).value)
      (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) obs32)
    let p2 := linearPre2 dyn (Conversion.widen (st.h1.get u).value)
      (Conversion.widen (st.h2.get u).value)
      (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) obs32)
    let n1 := Acorn.DiagonalRtu.Finite32.orFallback (st.h1.get u) (Conversion.narrow p1)
    let n2 := Acorn.DiagonalRtu.Finite32.orFallback (st.h2.get u) (Conversion.narrow p2)
    step.2.h1.get u = n1 ∧ step.2.h2.get u = n2 ∧
    step.1.out1.get u =
      Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n1.value)) ∧
    step.1.out2.get u =
      Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n2.value)) := by
  dsimp only
  have hU :
      let res := (Acorn.DiagonalRtu.linearUnitStepCosted .tanh params st obs32 u).val
      let dyn := UnitDynamics.compute nuLog ThetaLogParam.default
      let p1 := linearPre1 dyn (Conversion.widen (st.h1.get u).value)
        (Conversion.widen (st.h2.get u).value)
        (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) obs32)
      let p2 := linearPre2 dyn (Conversion.widen (st.h1.get u).value)
        (Conversion.widen (st.h2.get u).value)
        (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) obs32)
      let n1 := Acorn.DiagonalRtu.Finite32.orFallback (st.h1.get u) (Conversion.narrow p1)
      let n2 := Acorn.DiagonalRtu.Finite32.orFallback (st.h2.get u) (Conversion.narrow p2)
      res.h1 = n1 ∧ res.h2 = n2 ∧
      res.out1 = Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n1.value)) ∧
      res.out2 = Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n2.value)) := by
    simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val, hNu, hTh]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hStep :
      let results := Vector.ofFn fun index =>
        (Acorn.DiagonalRtu.linearUnitStepCosted .tanh params st obs32 index).val
      (Acorn.DiagonalRtu.linearStepCosted .tanh params st obs32).val.2.h1 =
        results.map (·.h1) ∧
      (Acorn.DiagonalRtu.linearStepCosted .tanh params st obs32).val.2.h2 =
        results.map (·.h2) ∧
      (Acorn.DiagonalRtu.linearStepCosted .tanh params st obs32).val.1.out1 =
        results.map (·.out1) ∧
      (Acorn.DiagonalRtu.linearStepCosted .tanh params st obs32).val.1.out2 =
        results.map (·.out2) := by
    simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
    exact ⟨trivial, trivial, trivial, trivial⟩
  rw [hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2]
  exact ⟨(rtu_linearStep_proj_get units obsDim (·.h1) params st obs32 u).trans hU.1,
    (rtu_linearStep_proj_get units obsDim (·.h2) params st obs32 u).trans hU.2.1,
    (rtu_linearStep_proj_get units obsDim (·.out1) params st obs32 u).trans hU.2.2.1,
    (rtu_linearStep_proj_get units obsDim (·.out2) params st obs32 u).trans hU.2.2.2⟩

private theorem rtu_feats_get_lo {maxTokens maxScalars : Nat}
    (st : State probe2Cfg) (obs : StructuredObs maxTokens maxScalars) (u : Fin 8) :
    (encodeAndRtuCosted probe2Cfg st obs).val.1.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩ =
      (Acorn.DiagonalRtu.linearStepCosted .tanh st.rtuParams st.rtuState
        (unitScalarVecToBinary32 (encodeObs probe2Cfg obs))).val.1.out1.get u := by
  have hG := encodeAndRtu_feats_get probe2Cfg st obs ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩
  rw [hG]; dsimp only; rw [dite_eq_left (show u.val < probe2Cfg.rtuUnits from u.isLt)]; rfl

private theorem rtu_feats_get_hi {maxTokens maxScalars : Nat}
    (st : State probe2Cfg) (obs : StructuredObs maxTokens maxScalars) (u : Fin 8) :
    (encodeAndRtuCosted probe2Cfg st obs).val.1.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩ =
      (Acorn.DiagonalRtu.linearStepCosted .tanh st.rtuParams st.rtuState
        (unitScalarVecToBinary32 (encodeObs probe2Cfg obs))).val.1.out2.get u := by
  have hG := encodeAndRtu_feats_get probe2Cfg st obs ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩
  have hN : ¬ (8 + u.val < probe2Cfg.rtuUnits) := Nat.not_lt.mpr (Nat.le_add_right 8 u.val)
  rw [hG]; dsimp only; rw [dite_eq_right hN]
  exact congrArg (Vector.get _) (Fin.ext (Nat.add_sub_cancel_left 8 u.val))

theorem perceiving_3step_latent_dot_lower {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hCfg : cfg = AgentConfig.default ⟨2, by decide⟩ (by decide))
    (seed : UInt64) (hTok : 0 < maxTokens) (word : Features.SensorWord)
    (rtu0 : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (hRtu0 : RtuZeroHidden rtu0)
    (trunk : TrunkState cfg.trunkShape)
    (hWIn : trunk.wIn = (State.initial cfg seed).trunk.wIn)
    (hWOut : trunk.wOut = (State.initial cfg seed).trunk.wOut)
    (hBH : trunk.bHidden = Vector.replicate cfg.trunkShape.hiddenDim CompactTrunk.zeroWeight)
    (hBO : trunk.bOut = Vector.replicate cfg.trunkShape.outputDim CompactTrunk.zeroWeight) :
    let obs := singleTokenObs (maxScalars := maxScalars) hTok word
    let s2 : State cfg := { State.initial cfg seed with rtuState := rtu0, trunk := trunk }
    let fwd2 := (encodeAndForwardCosted cfg s2 obs).val
    let s3 : State cfg := { s2 with rtuState := fwd2.nextRtuState }
    let fwd3 := (encodeAndForwardCosted cfg s3 obs).val
    let s4 : State cfg := { s2 with rtuState := fwd3.nextRtuState }
    let fwd4 := (encodeAndForwardCosted cfg s4 obs).val
    (220 / 100 : ℚ) ≤ ((List.finRange cfg.latentDim).map fun k =>
        numerical32 (fwd2.zLatent.get k).value * numerical32 (fwd4.zLatent.get k).value).sum ∧
      (2 : ℚ) ≤ ((List.finRange cfg.latentDim).map fun k =>
        numerical32 (fwd2.zLatent.get k).value ^ 2).sum ∧
      ((List.finRange cfg.latentDim).map fun k =>
        numerical32 (fwd2.zLatent.get k).value ^ 2).sum ≤ 16 := by
  subst hCfg
  let obs := singleTokenObs (maxScalars := maxScalars) hTok word
  let s0 := State.initial probe2Cfg seed
  let s2 : State probe2Cfg := { s0 with rtuState := rtu0, trunk := trunk }
  let fwd2 := (encodeAndForwardCosted probe2Cfg s2 obs).val
  let s3 : State probe2Cfg := { s2 with rtuState := fwd2.nextRtuState }
  let fwd3 := (encodeAndForwardCosted probe2Cfg s3 obs).val
  let s4 : State probe2Cfg := { s2 with rtuState := fwd3.nextRtuState }
  let fwd4 := (encodeAndForwardCosted probe2Cfg s4 obs).val
  let bt := tokenBucket probe2Cfg.tokenBuckets probe2Cfg.tokenBucketsPos word
  let b : Fin probe2Cfg.obsDim := ⟨bt.val, Nat.lt_of_lt_of_le bt.isLt (by decide)⟩
  let obs32 := unitScalarVecToBinary32 (encodeObs probe2Cfg obs)
  have hObsE := perceiving_obs32_bounds (maxScalars := maxScalars) probe2Cfg hTok word
  let x2 : Vector Binary32 16 := (encodeAndRtuCosted probe2Cfg s2 obs).val.1
  let x4 : Vector Binary32 16 := (encodeAndRtuCosted probe2Cfg s4 obs).val.1
  let obsAbs : ℚ := |numerical32 (obs32.get b)|
  have hUnitRtu : ∀ u : Fin 8,
      let sp := v2RtuUnitSpec u
      let f1_2 := x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩
      let f2_2 := x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩
      let f1_4 := x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩
      let f2_4 := x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩
      f1_2.Finite ∧ f2_2.Finite ∧ f1_4.Finite ∧ f2_4.Finite ∧
      sp.lo2 * obsAbs ≤ |numerical32 f1_2| ∧ |numerical32 f1_2| ≤ sp.hi2 * obsAbs ∧
      sp.lo2 * obsAbs ≤ |numerical32 f2_2| ∧ |numerical32 f2_2| ≤ sp.hi2 * obsAbs ∧
      0 ≤ numerical32 f1_2 * numerical32 f1_4 ∧ 0 ≤ numerical32 f2_2 * numerical32 f2_4 ∧
      sp.mr * |numerical32 f1_2| ≤ |numerical32 f1_4| ∧
      sp.mr * |numerical32 f2_2| ≤ |numerical32 f2_4| ∧
      |numerical32 f1_4| ≤ sp.hi4 * obsAbs ∧ |numerical32 f2_4| ≤ sp.hi4 * obsAbs ∧
      numerical32 f1_4 ^ 2 + numerical32 f2_4 ^ 2 ≤
        sp.rot * (numerical32 f1_2 ^ 2 + numerical32 f2_2 ^ 2) := fun u => by
    have hNu : s0.rtuParams.nuLog.get u = v2InitialNuLog u.val :=
      State.initial_rtuParams_nuLog probe2Cfg seed u
    have hTh : s0.rtuParams.thetaLog.get u = ThetaLogParam.default :=
      State.initial_rtuParams_thetaLog probe2Cfg seed u
    have hUnit := rtu_3step_unit_v2 u obs32 b ⟨hObsE.2.1, hObsE.1.1, hObsE.1.2⟩ hObsE.2.2
      (rtu0.h1.get u) (rtu0.h2.get u) (hRtu0.1 u) (hRtu0.2 u)
      (s0.rtuParams.wx1.get u) (s0.rtuParams.wx2.get u)
      (State.initial_rtuParams_wx1_entry probe2Cfg seed u b)
      (State.initial_rtuParams_wx2_entry probe2Cfg seed u b)
    have hNext2 : fwd2.nextRtuState =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.2 := by
      rw [encodeAndForward_nextRtuState_eq, encodeAndRtu_nextRtuState_eq]
    have hNext3 : fwd3.nextRtuState =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams fwd2.nextRtuState obs32).val.2 := by
      rw [encodeAndForward_nextRtuState_eq, encodeAndRtu_nextRtuState_eq]
    have hS2Eq :=
      rtu_linearStep_unit_eq probe2Cfg.rtuUnits probe2Cfg.obsDim s0.rtuParams rtu0 obs32 u
        (v2InitialNuLog u.val) hNu hTh
    have hS3Eq :=
      rtu_linearStep_unit_eq probe2Cfg.rtuUnits probe2Cfg.obsDim s0.rtuParams fwd2.nextRtuState
        obs32 u (v2InitialNuLog u.val) hNu hTh
    have hS4Eq :=
      rtu_linearStep_unit_eq probe2Cfg.rtuUnits probe2Cfg.obsDim s0.rtuParams fwd3.nextRtuState
        obs32 u (v2InitialNuLog u.val) hNu hTh
    have hx2_1 : x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out1.get u :=
      rtu_feats_get_lo s2 obs u
    have hx2_2 : x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out2.get u :=
      rtu_feats_get_hi s2 obs u
    have hx4_1 : x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
          fwd3.nextRtuState obs32).val.1.out1.get u :=
      rtu_feats_get_lo s4 obs u
    have hx4_2 : x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
          fwd3.nextRtuState obs32).val.1.out2.get u :=
      rtu_feats_get_hi s4 obs u
    dsimp only at hS2Eq hS3Eq hS4Eq
    have hH2_1 := hS2Eq.1; rw [← hNext2] at hH2_1
    have hH2_2 := hS2Eq.2.1; rw [← hNext2] at hH2_2
    have hH3_1 := hS3Eq.1; rw [← hNext3, hH2_1, hH2_2] at hH3_1
    have hH3_2 := hS3Eq.2.1; rw [← hNext3, hH2_1, hH2_2] at hH3_2
    dsimp only
    rw [hx2_1, hx2_2, hx4_1, hx4_2, hS2Eq.2.2.1, hS2Eq.2.2.2, hS4Eq.2.2.1, hS4Eq.2.2.2,
      hH3_1, hH3_2]
    exact hUnit
  have hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 * obsAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi2 * obsAbs := fun j => by
    by_cases hj : j.val < 8
    · have hU := hUnitRtu ⟨j.val, hj⟩
      have hx2Eq : x2.get j = x2.get ⟨j.val, Nat.lt_trans hj (by decide)⟩ :=
        congrArg x2.get (Fin.ext rfl)
      have hMod : unitOfFin16 j = ⟨j.val, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hMod, hx2Eq]
      exact ⟨hU.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1⟩
    · have hj8 : 8 ≤ j.val := Nat.not_lt.mp hj
      have hjLt : j.val - 8 < 8 := Nat.sub_lt_left_of_lt_add hj8 j.isLt
      have hU := hUnitRtu ⟨j.val - 8, hjLt⟩
      have hx2Eq : x2.get j = x2.get ⟨8 + (j.val - 8), Nat.add_lt_add_left hjLt 8⟩ :=
        congrArg x2.get (Fin.ext (Nat.add_sub_of_le hj8).symm)
      have hMod : unitOfFin16 j = ⟨j.val - 8, hjLt⟩ := by
        apply Fin.ext
        calc j.val % 8 = (8 + (j.val - 8)) % 8 := congrArg (· % 8) (Nat.add_sub_of_le hj8).symm
          _ = (j.val - 8) % 8 := Nat.add_mod_left 8 (j.val - 8)
          _ = j.val - 8 := Nat.mod_eq_of_lt hjLt
      rw [hMod, hx2Eq]
      exact ⟨hU.2.1, hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.1⟩
  have hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (v2RtuUnitSpec (unitOfFin16 j)).mr * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi4 * obsAbs := fun j => by
    by_cases hj : j.val < 8
    · have hU := hUnitRtu ⟨j.val, hj⟩
      have hx2Eq : x2.get j = x2.get ⟨j.val, Nat.lt_trans hj (by decide)⟩ :=
        congrArg x2.get (Fin.ext rfl)
      have hx4Eq : x4.get j = x4.get ⟨j.val, Nat.lt_trans hj (by decide)⟩ :=
        congrArg x4.get (Fin.ext rfl)
      have hMod : unitOfFin16 j = ⟨j.val, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hMod, hx2Eq, hx4Eq]
      exact ⟨hU.2.2.1, hU.2.2.2.2.2.2.2.2.1,
        hU.2.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · have hj8 : 8 ≤ j.val := Nat.not_lt.mp hj
      have hjLt : j.val - 8 < 8 := Nat.sub_lt_left_of_lt_add hj8 j.isLt
      have hU := hUnitRtu ⟨j.val - 8, hjLt⟩
      have hx2Eq : x2.get j = x2.get ⟨8 + (j.val - 8), Nat.add_lt_add_left hjLt 8⟩ :=
        congrArg x2.get (Fin.ext (Nat.add_sub_of_le hj8).symm)
      have hx4Eq : x4.get j = x4.get ⟨8 + (j.val - 8), Nat.add_lt_add_left hjLt 8⟩ :=
        congrArg x4.get (Fin.ext (Nat.add_sub_of_le hj8).symm)
      have hMod : unitOfFin16 j = ⟨j.val - 8, hjLt⟩ := by
        apply Fin.ext
        calc j.val % 8 = (8 + (j.val - 8)) % 8 := congrArg (· % 8) (Nat.add_sub_of_le hj8).symm
          _ = (j.val - 8) % 8 := Nat.add_mod_left 8 (j.val - 8)
          _ = j.val - 8 := Nat.mod_eq_of_lt hjLt
      rw [hMod, hx2Eq, hx4Eq]
      exact ⟨hU.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.1,
        hU.2.2.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hPairRot : ∀ u : Fin 8,
      numerical32 (x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
        numerical32 (x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2 ≤
        (v2RtuUnitSpec u).rot *
          (numerical32 (x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
            numerical32 (x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2) := fun u =>
    (hUnitRtu u).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hxN2Each, hxN4Each, hSumXN2⟩ :=
    perceiving_rmsNorm_pair_bounds x2 x4 obsAbs hObsE.1.1 hObsE.1.2 hx2Each hx4Each hPairRot
  let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hOut4FinAll := (compactTrunk_forwardWithCache_finite probe2Cfg.trunkCfg trunk x4
    (fun j => (hx4Each j).1)).2.2
  have hTrunkEntry : ∀ k : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 k)
      (ch.aM : ℚ) / 1000 + (75 / 1000 : ℚ) * numerical32 (xN2.get k) ^ 2 ≤
        numerical32 (fwd2.zLatent.get k).value * numerical32 (fwd4.zLatent.get k).value ∧
      ((ch.v1First - 1 : Nat) : ℚ) / 1000 ≤ |numerical32 (fwd2.zLatent.get k).value| ∧
      |numerical32 (fwd2.zLatent.get k).value| ≤ 1 := fun k => by
    have hE := perceiving_trunk_entry_bound seed trunk hWIn hWOut hBH hBO x2 x4
      (fun j => (hx2Each j).1) (fun j => (hx4Each j).1) hxN2Each hxN4Each k
    have hZ2Val : (fwd2.zLatent.get k).value =
        Portable.tanh ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k) := by
      have hG := encodeAndForward_zLatent_get probe2Cfg s2 obs k
      change (fwd2.zLatent.get k).value = _
      rw [hG]
      have hTB := hE.2.2.2.2
      have hCont := unitSigned_contains_of_bounds _ hE.1 (abs_le.mp hTB).1 (abs_le.mp hTB).2
      exact unitSigned.saturate_identity _ hCont
    have hZ4Val : (fwd4.zLatent.get k).value =
        Portable.tanh ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k) := by
      have hG := encodeAndForward_zLatent_get probe2Cfg s4 obs k
      change (fwd4.zLatent.get k).value = _
      rw [hG]
      have hOF : ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k).Finite :=
        (hOut4FinAll k).1
      have hTB := tanh_bounds _ hOF
      have hCont := unitSigned_contains_of_bounds _ hE.2.1 hTB.1 hTB.2
      exact unitSigned.saturate_identity _ hCont
    rw [hZ2Val, hZ4Val]
    exact ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hSum := list_sum_le_sum (List.finRange 16)
      (fun k => ((v2TanhUnitChain (unitOfFin16 k)).aM : ℚ) / 1000 +
        (75 / 1000 : ℚ) * numerical32 (xN2.get k) ^ 2)
      (fun k => numerical32 (fwd2.zLatent.get k).value * numerical32 (fwd4.zLatent.get k).value)
      (fun k _ => (hTrunkEntry k).1)
    rw [list_sum_add, list_sum_mul_left] at hSum
    have hSumXN2' : (1578 / 100 : ℚ) ≤
        ((List.finRange 16).map fun k : Fin 16 => numerical32 (xN2.get k) ^ 2).sum := hSumXN2
    exact ((by decide +kernel :
        (220 / 100 : ℚ) ≤
          ((List.finRange 16).map fun k : Fin 16 =>
            ((v2TanhUnitChain (unitOfFin16 k)).aM : ℚ) / 1000).sum +
          (75 / 1000) * (1578 / 100)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSumXN2' (by decide +kernel)))).trans hSum
  · have hSum := list_sum_le_sum (List.finRange 16)
      (fun k => ((((v2TanhUnitChain (unitOfFin16 k)).v1First - 1 : Nat) : ℚ) / 1000) ^ 2)
      (fun k => numerical32 (fwd2.zLatent.get k).value ^ 2) (fun k _ => by
        have hNN : (0 : ℚ) ≤
            (((v2TanhUnitChain (unitOfFin16 k)).v1First - 1 : Nat) : ℚ) / 1000 :=
          div_nonneg (Nat.cast_nonneg _) (by decide +kernel)
        have h := pow_le_pow_left₀ hNN (hTrunkEntry k).2.1 2
        rwa [sq_abs] at h)
    exact (by decide +kernel :
      (2 : ℚ) ≤ ((List.finRange 16).map fun k : Fin 16 =>
        ((((v2TanhUnitChain (unitOfFin16 k)).v1First - 1 : Nat) : ℚ) / 1000) ^ 2).sum).trans hSum
  · have hSum := list_sum_le_sum (List.finRange 16)
      (fun k => numerical32 (fwd2.zLatent.get k).value ^ 2) (fun _ => (1 : ℚ)) (fun k _ => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hTrunkEntry k).2.2 2
        rwa [sq_abs, one_pow] at h)
    rw [list_sum_const, List.length_finRange] at hSum
    exact hSum.trans (by decide +kernel)

end AcornVerif.V2.AgentV2PerceivingFrame2Dot
