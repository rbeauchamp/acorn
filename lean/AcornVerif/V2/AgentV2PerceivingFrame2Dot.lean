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
  have hSgnCase : sg = 1 ∨ sg = -1 := abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hSg
  have hProdSg : 0 ≤ (sg * u1) * (sg * u2) := by
    rcases hSgnCase with rfl | rfl <;>
      [simpa using hProd; simpa [neg_mul, mul_neg] using hProd]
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
      rw [abs_mul, hSg, one_mul]; linarith only [hm1, hu1]
    have h2Pos : 1 / 10 ≤ |sg * u2| - e2 := by
      rw [abs_mul, hSg, one_mul]; linarith only [hm2, hu2]
    have h1E := abs_le.mp hE1; have h2E := abs_le.mp hE2
    have hT10 : (9 / 100 : ℝ) ≤ realTanh (1 / 10 : ℝ) :=
      le_trans (by norm_num) (realTanh_ge_sub_cube (by norm_num))
    have hTanSign : ∀ (x : Binary32), x.Finite →
        (1 / 10 ≤ numerical32 x → 0 ≤ numerical32 (Portable.tanh x)) ∧
        (numerical32 x ≤ -(1 / 10) → numerical32 (Portable.tanh x) ≤ 0) := fun x hx => by
      have hT := portableTanh_err_1e6 hx
      constructor
      · intro hGe
        have hR : (1 / 10 : ℝ) ≤ (numerical32 x : ℝ) := by
          have h := q_le_to_r hGe; push_cast at h; exact h
        have hM := le_trans hT10 (realTanh_mono hR)
        exact Rat.cast_le (K := ℝ).mp (by push_cast; linarith only [(abs_le.mp hT.2).1, hM])
      · intro hLe
        have hR : (1 / 10 : ℝ) ≤ -(numerical32 x : ℝ) := by
          have hQ : (1 / 10 : ℚ) ≤ -numerical32 x := by linarith only [hLe]
          have h := q_le_to_r hQ; push_cast at h; exact h
        have hM := le_trans hT10 (realTanh_mono hR)
        rw [realTanh_odd] at hM
        exact Rat.cast_le (K := ℝ).mp (by push_cast; linarith only [(abs_le.mp hT.2).2, hM])
    rcases le_or_gt 0 (sg * u1) with hp | hn
    · rw [abs_of_nonneg hp] at h1Pos
      have hp2 : 0 ≤ sg * u2 := by
        by_contra hLt; push Not at hLt
        have hPos1 : 0 < sg * u1 := by
          linarith only [h1Pos, hp, show (0 : ℚ) ≤ e1 from le_trans (abs_nonneg _) hE1]
        linarith only [hProdSg, mul_neg_of_pos_of_neg hPos1 hLt]
      rw [abs_of_nonneg hp2] at h2Pos
      exact mul_nonneg ((hTanSign a1 ha1F).1 (by linarith only [h1E.1, h1Pos]))
        ((hTanSign a2 ha2F).1 (by linarith only [h2E.1, h2Pos]))
    · rw [abs_of_neg hn] at h1Pos
      have hn2 : sg * u2 ≤ 0 := by
        by_contra hGt; push Not at hGt
        linarith only [hProdSg, mul_neg_of_neg_of_pos hn hGt]
      rw [abs_of_nonpos hn2] at h2Pos
      exact mul_nonneg_of_nonpos_of_nonpos
        ((hTanSign a1 ha1F).2 (by linarith only [h1E.2, h1Pos]))
        ((hTanSign a2 ha2F).2 (by linarith only [h2E.2, h2Pos]))
  exact ⟨hSameSign, hT1Lo, hT2Lo⟩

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
      ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      (475 / 1000 : ℚ) ≤
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        210 / 100)
    (hxN4Each : ∀ j : Fin 16,
      ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      0 ≤ numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) *
        numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) ∧
      (60 / 100 : ℚ) *
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        380 / 100)
    (k : Fin 16) :
    let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let h2k := (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden.get k
    let h4k := (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden.get k
    0 ≤ numerical32 h2k * numerical32 h4k ∧
      realTanh ((|numerical32 (xN2.get k)| - 34 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
        |(numerical32 h2k : ℝ)| ∧
      realTanh ((|numerical32 (xN4.get k)| - 60 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
        |(numerical32 h4k : ℝ)| := by
  set s0 := State.initial probe2Cfg seed
  set xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  set xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hWInDiag : |numerical32 ((trunk.wIn.get k).get k).value| = 1 := by
    rw [hWIn]; obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry probe2Cfg seed k k
    simp only [beq_self_eq_true, ↓reduceIte] at hw
    have hw' : ((s0.trunk.wIn.get k).get k) = v2DiagTrunkWeight w := hw
    rw [hw']; exact v2DiagTrunkWeight_abs w
  have hWInOff : ∀ j : Fin 16, j ≠ k →
      |numerical32 ((trunk.wIn.get k).get j).value| ≤ 1 / 1024 := fun j hNe => by
    rw [hWIn]; obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry probe2Cfg seed k j
    have hNeV : (k.val == j.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
    simp only [hNeV, Bool.false_eq_true, ↓reduceIte] at hw
    have hw' : ((s0.trunk.wIn.get k).get j) = v2OffDiagInWeight w := hw
    rw [hw']; exact v2OffDiagInWeight_abs w
  have hDotIn2 := dot64_diag_dom_rowk (le_refl 16) k (trunk.wIn.get k) xN2 (1 / 1024) (210 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWInDiag hWInOff
    (fun j => ⟨(hxN2Each j).1, (hxN2Each j).2.2⟩)
  have hDotIn4 := dot64_diag_dom_rowk (le_refl 16) k (trunk.wIn.get k) xN4 (1 / 1024) (380 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWInDiag hWInOff
    (fun j => ⟨(hxN4Each j).1, (hxN4Each j).2.2.2⟩)
  have hBHk : trunk.bHidden.get k = CompactTrunk.zeroWeight := by
    rw [hBH]; exact Vector.getElem_replicate k.isLt
  set sIn : ℚ := numerical32 ((trunk.wIn.get k).get k).value
  set dIn2 := dot64 (trunk.wIn.get k) xN2
  set dIn4 := dot64 (trunk.wIn.get k) xN4
  set pre2 := Conversion.narrow (dIn2.add (Conversion.widen CompactTrunk.zeroWeight.value))
  set pre4 := Conversion.narrow (dIn4.add (Conversion.widen CompactTrunk.zeroWeight.value))
  have hPreIn2 : pre2.Finite ∧
      |numerical32 pre2 - sIn * numerical32 (xN2.get k)| ≤ 34 / 1000 := by
    have hD2 : |numerical64 dIn2 - sIn * numerical32 (xN2.get k)| ≤ 32 / 1000 :=
      le_trans hDotIn2.2 (by norm_num)
    have hDotB : |numerical64 dIn2| ≤ 3 := by
      have h1 := q_abs_le_of_sub hD2
        (show |sIn * numerical32 (xN2.get k)| ≤ 210 / 100 by
          rw [abs_mul, hWInDiag, one_mul]; exact (hxN2Each k).2.2)
      linarith only [h1]
    have hAdd := b64_add_zero_r dIn2 (Conversion.widen CompactTrunk.zeroWeight.value)
      hDotIn2.1 widenZeroWeight_fin widenZeroWeight_num (by linarith only [hDotB])
    have hN := narrow_error_of_abs_le (dIn2.add (Conversion.widen CompactTrunk.zeroWeight.value))
      hAdd.1 (by rw [hAdd.2]; linarith only [hDotB])
    refine ⟨hN.1, ?_⟩
    have hTri := abs_add_le (numerical32 pre2 - numerical64 dIn2)
      (numerical64 dIn2 - sIn * numerical32 (xN2.get k))
    rw [sub_add_sub_cancel] at hTri
    have hN2 : |numerical32 pre2 - numerical64 dIn2| ≤ 1 / 1048576 := by
      have h := hN.2; rw [hAdd.2] at h; exact h
    linarith only [hTri, hN2, hD2]
  have hPreIn4 : pre4.Finite ∧
      |numerical32 pre4 - sIn * numerical32 (xN4.get k)| ≤ 60 / 1000 := by
    have hD4 : |numerical64 dIn4 - sIn * numerical32 (xN4.get k)| ≤ 57 / 1000 :=
      le_trans hDotIn4.2 (by norm_num)
    have hDotB : |numerical64 dIn4| ≤ 5 := by
      have h1 := q_abs_le_of_sub hD4
        (show |sIn * numerical32 (xN4.get k)| ≤ 380 / 100 by
          rw [abs_mul, hWInDiag, one_mul]; exact (hxN4Each k).2.2.2)
      linarith only [h1]
    have hAdd := b64_add_zero_r dIn4 (Conversion.widen CompactTrunk.zeroWeight.value)
      hDotIn4.1 widenZeroWeight_fin widenZeroWeight_num (by linarith only [hDotB])
    have hN := narrow_error_of_abs_le (dIn4.add (Conversion.widen CompactTrunk.zeroWeight.value))
      hAdd.1 (by rw [hAdd.2]; linarith only [hDotB])
    refine ⟨hN.1, ?_⟩
    have hTri := abs_add_le (numerical32 pre4 - numerical64 dIn4)
      (numerical64 dIn4 - sIn * numerical32 (xN4.get k))
    rw [sub_add_sub_cancel] at hTri
    have hN2 : |numerical32 pre4 - numerical64 dIn4| ≤ 1 / 1048576 := by
      have h := hN.2; rw [hAdd.2] at h; exact h
    linarith only [hTri, hN2, hD4]
  have hHid2Eq : (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden.get k =
      Portable.tanh pre2 := by
    have h := forwardWithCache_hidden_get probe2Cfg.trunkCfg trunk x2 k
    change _ = _ at h; rw [hBHk] at h; exact h
  have hHid4Eq : (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden.get k =
      Portable.tanh pre4 := by
    have h := forwardWithCache_hidden_get probe2Cfg.trunkCfg trunk x4 k
    change _ = _ at h; rw [hBHk] at h; exact h
  rw [hHid2Eq, hHid4Eq]
  exact perceiving_tanh_layer_step sIn hWInDiag (numerical32 (xN2.get k)) (numerical32 (xN4.get k))
    (hxN4Each k).2.1 pre2 pre4 hPreIn2.1 hPreIn4.1 (34 / 1000) (60 / 1000) hPreIn2.2 hPreIn4.2
    (475 / 1000) (285 / 1000) (by norm_num) (by norm_num) (hxN2Each k).2.1
    (by linarith only [(hxN4Each k).2.2.1, (hxN2Each k).2.1])

private theorem realTanh_426_ge : (400 / 1000 : ℝ) ≤ realTanh (46 / 100 - 34 / 1000) :=
  realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)

private theorem realTanh_214_ge :
    (210 / 1000 : ℝ) ≤ realTanh (60 / 100 * (46 / 100) - 62 / 1000) :=
  realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)

private theorem realTanh_397_ge : (377 / 1000 : ℝ) ≤ realTanh (397 / 1000) :=
  realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)

private theorem realTanh_207_ge : (204 / 1000 : ℝ) ≤ realTanh (207 / 1000) :=
  realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)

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
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hDiag hOff hHid
  set d := dot64 row hid
  set s := numerical32 (row.get k).value
  have hD2 : |numerical64 d - s * numerical32 (hid.get k)| ≤ 19 / 10000 :=
    le_trans hDot.2 (by norm_num)
  have hDotB : |numerical64 d| ≤ 2 := by
    have h1 := q_abs_le_of_sub hD2 (show |s * numerical32 (hid.get k)| ≤ 1 by
      rw [abs_mul, hDiag, one_mul]; exact (hHid k).2)
    linarith only [h1]
  have hAdd := b64_add_zero_r d (Conversion.widen CompactTrunk.zeroWeight.value)
    hDot.1 widenZeroWeight_fin widenZeroWeight_num (by linarith only [hDotB])
  have hN := narrow_error_of_abs_le (d.add (Conversion.widen CompactTrunk.zeroWeight.value))
    hAdd.1 (by rw [hAdd.2]; linarith only [hDotB])
  rw [hOut]
  refine ⟨hN.1, ?_⟩
  have hTri := abs_add_le
    (numerical32 (Conversion.narrow (d.add (Conversion.widen CompactTrunk.zeroWeight.value))) -
      numerical64 d)
    (numerical64 d - s * numerical32 (hid.get k))
  rw [sub_add_sub_cancel] at hTri
  have hN2 := hN.2; rw [hAdd.2] at hN2
  linarith only [hTri, hN2, hD2]

private theorem perceiving_trunk_combine_tanh (xN2k xN4k h2k h4k o2k o4k : Binary32)
    (sOut : ℚ) (hSOut : |sOut| = 1)
    (hxN2Lo : (475 / 1000 : ℚ) ≤ |numerical32 xN2k|)
    (hxN2Hi : |numerical32 xN2k| ≤ 210 / 100)
    (hxN4Ge : (60 / 100 : ℚ) * |numerical32 xN2k| ≤ |numerical32 xN4k|)
    (hHidProd : 0 ≤ numerical32 h2k * numerical32 h4k)
    (hHid2 : realTanh ((|numerical32 xN2k| - 34 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 h2k : ℝ)|)
    (hHid4 : realTanh ((|numerical32 xN4k| - 60 / 1000 : ℚ) : ℝ) - 1 / 1000000 ≤
      |(numerical32 h4k : ℝ)|)
    (ho2F : o2k.Finite) (ho4F : o4k.Finite)
    (ho2Err : |numerical32 o2k - sOut * numerical32 h2k| ≤ 2 / 1000)
    (ho4Err : |numerical32 o4k - sOut * numerical32 h4k| ≤ 2 / 1000) :
    let z2k := Portable.tanh o2k
    let z4k := Portable.tanh o4k
    z2k.Finite ∧ z4k.Finite ∧
      (45 / 1000 : ℚ) + (95 / 1000 : ℚ) * numerical32 xN2k ^ 2 ≤
        numerical32 z2k * numerical32 z4k ∧
      (37 / 100 : ℚ) ≤ |numerical32 z2k| ∧ |numerical32 z2k| ≤ 1 := by
  have hxN2kLoR : (46 / 100 : ℝ) ≤ |(numerical32 xN2k : ℝ)| := by
    have hQ : (46 / 100 : ℚ) ≤ |numerical32 xN2k| := by linarith only [hxN2Lo]
    have hR := q_le_to_r hQ; rw [Rat.cast_abs] at hR; push_cast at hR; exact hR
  have hxN2kHiR : |(numerical32 xN2k : ℝ)| ≤ 215 / 100 := by
    have hQ : |numerical32 xN2k| ≤ 215 / 100 := by linarith only [hxN2Hi]
    have hR := q_le_to_r hQ; rw [Rat.cast_abs] at hR; push_cast at hR; exact hR
  have hTanh400 : (400 / 1000 : ℝ) ≤ realTanh (|(numerical32 xN2k : ℝ)| - 34 / 1000) :=
    le_trans realTanh_426_ge (realTanh_mono (by linarith only [hxN2kLoR]))
  have hTanh210 : (210 / 1000 : ℝ) ≤
      realTanh (60 / 100 * |(numerical32 xN2k : ℝ)| - 62 / 1000) :=
    le_trans realTanh_214_ge (realTanh_mono (by linarith only [hxN2kLoR]))
  have hArg4 : 60 / 100 * |(numerical32 xN2k : ℝ)| - 62 / 1000 ≤
      ((|numerical32 xN4k| - 60 / 1000 : ℚ) : ℝ) := by
    have hR := q_le_to_r hxN4Ge
    rw [Rat.cast_mul, Rat.cast_abs, Rat.cast_abs] at hR
    rw [Rat.cast_sub, Rat.cast_abs]; push_cast at hR ⊢; linarith only [hR]
  have hHid2Lo : (39 / 100 : ℚ) ≤ |numerical32 h2k| := Rat.cast_le (K := ℝ).mp (by
    have h1 := hHid2; rw [Rat.cast_sub, Rat.cast_abs] at h1; push_cast at h1
    rw [Rat.cast_abs]; push_cast; linarith only [h1, hTanh400])
  have hHid4Lo : (20 / 100 : ℚ) ≤ |numerical32 h4k| := Rat.cast_le (K := ℝ).mp (by
    have h1 := le_trans hTanh210 (realTanh_mono hArg4)
    rw [Rat.cast_abs]; push_cast; linarith only [hHid4, h1])
  have hL2 := perceiving_tanh_layer_step sOut hSOut (numerical32 h2k) (numerical32 h4k)
    hHidProd o2k o4k ho2F ho4F (2 / 1000) (2 / 1000) ho2Err ho4Err
    (39 / 100) (20 / 100) (by norm_num) (by norm_num) hHid2Lo hHid4Lo
  have hz2Ge : realTanh (realTanh (|(numerical32 xN2k : ℝ)| - 34 / 1000) - 3 / 1000) -
      1 / 100000 ≤ |(numerical32 (Portable.tanh o2k) : ℝ)| := by
    have hArg : realTanh (|(numerical32 xN2k : ℝ)| - 34 / 1000) - 3 / 1000 ≤
        ((|numerical32 h2k| - 2 / 1000 : ℚ) : ℝ) := by
      have h := hHid2; rw [Rat.cast_sub, Rat.cast_abs] at h ⊢; push_cast at h ⊢
      linarith only [h]
    linarith only [hL2.2.1, realTanh_mono hArg]
  have hz4Ge : realTanh (realTanh (60 / 100 * |(numerical32 xN2k : ℝ)| - 62 / 1000) -
      3 / 1000) - 1 / 100000 ≤ |(numerical32 (Portable.tanh o4k) : ℝ)| := by
    have hArg2 : realTanh (60 / 100 * |(numerical32 xN2k : ℝ)| - 62 / 1000) - 3 / 1000 ≤
        ((|numerical32 h4k| - 2 / 1000 : ℚ) : ℝ) := by
      have hm := realTanh_mono hArg4
      rw [Rat.cast_sub, Rat.cast_abs]; push_cast; linarith only [hHid4, hm]
    linarith only [hL2.2.2, realTanh_mono hArg2]
  have hPw := piecewise_tanh_prod_lower hxN2kLoR hxN2kHiR
  have hProdEq : |numerical32 (Portable.tanh o2k)| * |numerical32 (Portable.tanh o4k)| =
      numerical32 (Portable.tanh o2k) * numerical32 (Portable.tanh o4k) := by
    rw [← abs_mul, abs_of_nonneg hL2.1]
  have hB2 : (377 / 1000 : ℝ) ≤
      realTanh (realTanh (|(numerical32 xN2k : ℝ)| - 34 / 1000) - 3 / 1000) :=
    le_trans realTanh_397_ge (realTanh_mono (by linarith only [hTanh400]))
  have hB4 : (204 / 1000 : ℝ) ≤
      realTanh (realTanh (60 / 100 * |(numerical32 xN2k : ℝ)| - 62 / 1000) - 3 / 1000) :=
    le_trans realTanh_207_ge (realTanh_mono (by linarith only [hTanh210]))
  have hz2Pos : (0 : ℝ) ≤
      realTanh (realTanh (|(numerical32 xN2k : ℝ)| - 34 / 1000) - 3 / 1000) - 1 / 100000 := by
    linarith only [hB2]
  have hz4Pos : (0 : ℝ) ≤
      realTanh (realTanh (60 / 100 * |(numerical32 xN2k : ℝ)| - 62 / 1000) - 3 / 1000) -
        1 / 100000 := by
    linarith only [hB4]
  have hTB2 := tanh_bounds _ ho2F
  refine ⟨tanh_finite _ ho2F, tanh_finite _ ho4F, ?_, ?_, abs_le.mpr ⟨hTB2.1, hTB2.2⟩⟩
  · exact Rat.cast_le (K := ℝ).mp (by
      rw [← hProdEq]; push_cast
      have hMul := mul_le_mul hz2Ge hz4Ge hz4Pos (le_trans hz2Pos hz2Ge)
      have hSqAbs : |(numerical32 xN2k : ℝ)| ^ 2 = (numerical32 xN2k : ℝ) ^ 2 := sq_abs _
      rw [hSqAbs] at hPw
      exact le_trans hPw hMul)
  · exact Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_abs]; push_cast; linarith only [hz2Ge, hB2])

private theorem perceiving_trunk_entry_bound (seed : UInt64)
    (trunk : TrunkState probe2Cfg.trunkShape)
    (hWIn : trunk.wIn = (State.initial probe2Cfg seed).trunk.wIn)
    (hWOut : trunk.wOut = (State.initial probe2Cfg seed).trunk.wOut)
    (hBH : trunk.bHidden = Vector.replicate 16 CompactTrunk.zeroWeight)
    (hBO : trunk.bOut = Vector.replicate 16 CompactTrunk.zeroWeight)
    (x2 x4 : Vector Binary32 16)
    (hx2F : ∀ j : Fin 16, (x2.get j).Finite) (hx4F : ∀ j : Fin 16, (x4.get j).Finite)
    (hxN2Each : ∀ j : Fin 16,
      ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      (475 / 1000 : ℚ) ≤
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        210 / 100)
    (hxN4Each : ∀ j : Fin 16,
      ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j).Finite ∧
      0 ≤ numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) *
        numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j) ∧
      (60 / 100 : ℚ) *
        |numerical32 ((rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ∧
      |numerical32 ((rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps).get j)| ≤
        380 / 100)
    (k : Fin 16) :
    let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let z2k := Portable.tanh ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k)
    let z4k := Portable.tanh ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k)
    z2k.Finite ∧ z4k.Finite ∧
      (45 / 1000 : ℚ) + (95 / 1000 : ℚ) * numerical32 (xN2.get k) ^ 2 ≤
        numerical32 z2k * numerical32 z4k ∧
      (37 / 100 : ℚ) ≤ |numerical32 z2k| ∧ |numerical32 z2k| ≤ 1 := by
  set s0 := State.initial probe2Cfg seed
  set xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  set xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hL1 := perceiving_trunk_hidden_bound seed trunk hWIn hBH x2 x4 hxN2Each hxN4Each k
  have hWOutDiag : |numerical32 ((trunk.wOut.get k).get k).value| = 1 := by
    rw [hWOut]; obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry probe2Cfg seed k k
    simp only [beq_self_eq_true, ↓reduceIte] at hw
    have hw' : ((s0.trunk.wOut.get k).get k) = v2DiagTrunkWeight w := hw
    rw [hw']; exact v2DiagTrunkWeight_abs w
  have hWOutOff : ∀ i : Fin 16, i ≠ k →
      |numerical32 ((trunk.wOut.get k).get i).value| ≤ 1 / 8192 := fun i hNe => by
    rw [hWOut]; obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry probe2Cfg seed k i
    have hNeV : (k.val == i.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
    simp only [hNeV, Bool.false_eq_true, ↓reduceIte] at hw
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
  have hO2 := perceiving_trunk_out_err (trunk.wOut.get k)
    (forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden k
    ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k) hOut2Eq hWOutDiag hWOutOff
    (fun i => (compactTrunk_forwardWithCache_finite probe2Cfg.trunkCfg trunk x2 hx2F).2.1 i)
  have hO4 := perceiving_trunk_out_err (trunk.wOut.get k)
    (forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden k
    ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k) hOut4Eq hWOutDiag hWOutOff
    (fun i => (compactTrunk_forwardWithCache_finite probe2Cfg.trunkCfg trunk x4 hx4F).2.1 i)
  exact perceiving_trunk_combine_tanh (xN2.get k) (xN4.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x2).hidden.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x4).hidden.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x2).output.get k)
    ((forwardWithCache probe2Cfg.trunkCfg trunk x4).output.get k)
    (numerical32 ((trunk.wOut.get k).get k).value) hWOutDiag
    (hxN2Each k).2.1 (hxN2Each k).2.2 (hxN4Each k).2.2.1
    hL1.1 hL1.2.1 hL1.2.2 hO2.1 hO4.1 hO2.2 hO4.2

private theorem rtu_linearStep_unit_eq (units obsDim : Nat)
    (params : Acorn.DiagonalRtu.Params units obsDim)
    (st : Acorn.DiagonalRtu.LinearState units obsDim)
    (obs32 : Vector Binary32 obsDim) (u : Fin units)
    (hNu : params.nuLog.get u = NuLogParam.default)
    (hTh : params.thetaLog.get u = ThetaLogParam.default) :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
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
  have hDot1 : (Acorn.DiagonalRtu.dotProduct64Costed (params.wx1.get u) obs32).val =
      Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) obs32 := rfl
  have hDot2 : (Acorn.DiagonalRtu.dotProduct64Costed (params.wx2.get u) obs32).val =
      Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) obs32 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
    change (Vector.map (fun item : Acorn.DiagonalRtu.LinearUnitResult obsDim => item.h1)
      (Vector.ofFn fun index => (Acorn.DiagonalRtu.linearUnitStepCosted .tanh
        params st obs32 index).val))[u.val]'u.isLt = _
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Fin.eta,
      Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val,
      hNu, hTh, hDot1]
  · simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
    change (Vector.map (fun item : Acorn.DiagonalRtu.LinearUnitResult obsDim => item.h2)
      (Vector.ofFn fun index => (Acorn.DiagonalRtu.linearUnitStepCosted .tanh
        params st obs32 index).val))[u.val]'u.isLt = _
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Fin.eta,
      Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val,
      hNu, hTh, hDot2]
  · simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
    change (Vector.map (fun item : Acorn.DiagonalRtu.LinearUnitResult obsDim => item.out1)
      (Vector.ofFn fun index => (Acorn.DiagonalRtu.linearUnitStepCosted .tanh
        params st obs32 index).val))[u.val]'u.isLt = _
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Fin.eta,
      Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val,
      hNu, hTh, hDot1]
  · simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
    change (Vector.map (fun item : Acorn.DiagonalRtu.LinearUnitResult obsDim => item.out2)
      (Vector.ofFn fun index => (Acorn.DiagonalRtu.linearUnitStepCosted .tanh
        params st obs32 index).val))[u.val]'u.isLt = _
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Fin.eta,
      Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val,
      hNu, hTh, hDot2]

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
  set obs := singleTokenObs (maxScalars := maxScalars) hTok word
  set s0 := State.initial probe2Cfg seed
  set s2 : State probe2Cfg := { s0 with rtuState := rtu0, trunk := trunk }
  set fwd2 := (encodeAndForwardCosted probe2Cfg s2 obs).val
  set s3 : State probe2Cfg := { s2 with rtuState := fwd2.nextRtuState }
  set fwd3 := (encodeAndForwardCosted probe2Cfg s3 obs).val
  set s4 : State probe2Cfg := { s2 with rtuState := fwd3.nextRtuState }
  set fwd4 := (encodeAndForwardCosted probe2Cfg s4 obs).val
  set bt := tokenBucket probe2Cfg.tokenBuckets probe2Cfg.tokenBucketsPos word
  set b : Fin probe2Cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  set obs32 := unitScalarVecToBinary32 (encodeObs probe2Cfg obs)
  have hObsE := perceiving_obs32_bounds (maxScalars := maxScalars) probe2Cfg hTok word
  set x2 : Vector Binary32 16 := (encodeAndRtuCosted probe2Cfg s2 obs).val.1
  set x4 : Vector Binary32 16 := (encodeAndRtuCosted probe2Cfg s4 obs).val.1
  set dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hUnitRtu : ∀ u : Fin 8,
      let f1_2 := x2.get ⟨u.val, by omega⟩; let f2_2 := x2.get ⟨8 + u.val, by omega⟩
      let f1_4 := x4.get ⟨u.val, by omega⟩; let f2_4 := x4.get ⟨8 + u.val, by omega⟩
      f1_2.Finite ∧ f2_2.Finite ∧ f1_4.Finite ∧ f2_4.Finite ∧
      (480 / 1000 : ℚ) * cAbs ≤ |numerical32 f1_2| ∧
      |numerical32 f1_2| ≤ (1001 / 1000 : ℚ) * cAbs ∧
      (480 / 1000 : ℚ) * cAbs ≤ |numerical32 f2_2| ∧
      |numerical32 f2_2| ≤ (1001 / 1000 : ℚ) * cAbs ∧
      (110 / 1000 : ℚ) ≤ cAbs ∧ cAbs ≤ 321 / 1000 ∧
      0 ≤ numerical32 f1_2 * numerical32 f1_4 ∧
      0 ≤ numerical32 f2_2 * numerical32 f2_4 ∧
      (184 / 100 : ℚ) * |numerical32 f1_2| ≤ |numerical32 f1_4| ∧
      (184 / 100 : ℚ) * |numerical32 f2_2| ≤ |numerical32 f2_4| ∧
      |numerical32 f1_4| ≤ (33 / 10 : ℚ) * cAbs ∧
      |numerical32 f2_4| ≤ (33 / 10 : ℚ) * cAbs ∧
      numerical32 f1_4 ^ 2 + numerical32 f2_4 ^ 2 ≤
        (905 / 100 : ℚ) * (numerical32 f1_2 ^ 2 + numerical32 f2_2 ^ 2) := fun u => by
    have hNu : s0.rtuParams.nuLog.get u = NuLogParam.default :=
      State.initial_rtuParams_nuLog probe2Cfg seed u
    have hTh : s0.rtuParams.thetaLog.get u = ThetaLogParam.default :=
      State.initial_rtuParams_thetaLog probe2Cfg seed u
    have hUnit := rtu_3step_unit obs32 b ⟨hObsE.2.1, hObsE.1.1, hObsE.1.2⟩ hObsE.2.2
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
      rtu_linearStep_unit_eq probe2Cfg.rtuUnits probe2Cfg.obsDim s0.rtuParams rtu0 obs32 u hNu hTh
    have hS3Eq :=
      rtu_linearStep_unit_eq probe2Cfg.rtuUnits probe2Cfg.obsDim s0.rtuParams fwd2.nextRtuState
        obs32 u hNu hTh
    have hS4Eq :=
      rtu_linearStep_unit_eq probe2Cfg.rtuUnits probe2Cfg.obsDim s0.rtuParams fwd3.nextRtuState
        obs32 u hNu hTh
    have hx2_1 : x2.get ⟨u.val, by omega⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out1.get u := by
      have hG : x2.get ⟨u.val, by omega⟩ =
          if h : u.val < probe2Cfg.rtuUnits then
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out1[u.val]'h
          else
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out2[
              u.val - probe2Cfg.rtuUnits]'(by change u.val - 8 < 8; omega) :=
        encodeAndRtu_feats_get probe2Cfg s2 obs ⟨u.val, by change u.val < 16; omega⟩
      rw [hG]; simp only [show u.val < probe2Cfg.rtuUnits from u.isLt, ↓reduceDIte]; rfl
    have hx2_2 : x2.get ⟨8 + u.val, by omega⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out2.get u := by
      have hG : x2.get ⟨8 + u.val, by omega⟩ =
          if h : 8 + u.val < probe2Cfg.rtuUnits then
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out1[
              8 + u.val]'h
          else
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out2[
              8 + u.val - probe2Cfg.rtuUnits]'(by change 8 + u.val - 8 < 8; omega) :=
        encodeAndRtu_feats_get probe2Cfg s2 obs ⟨8 + u.val, by change 8 + u.val < 16; omega⟩
      rw [hG]
      have hN : ¬ (8 + u.val < probe2Cfg.rtuUnits) := by change ¬ (8 + u.val < 8); omega
      simp only [hN, ↓reduceDIte]
      change (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams rtu0 obs32).val.1.out2[
        8 + u.val - 8]'(by change 8 + u.val - 8 < 8; omega) = _
      simp only [Nat.add_sub_cancel_left]; rfl
    have hx4_1 : x4.get ⟨u.val, by omega⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
          fwd3.nextRtuState obs32).val.1.out1.get u := by
      have hG : x4.get ⟨u.val, by omega⟩ =
          if h : u.val < probe2Cfg.rtuUnits then
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
              fwd3.nextRtuState obs32).val.1.out1[u.val]'h
          else
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
              fwd3.nextRtuState obs32).val.1.out2[
              u.val - probe2Cfg.rtuUnits]'(by change u.val - 8 < 8; omega) :=
        encodeAndRtu_feats_get probe2Cfg s4 obs ⟨u.val, by change u.val < 16; omega⟩
      rw [hG]; simp only [show u.val < probe2Cfg.rtuUnits from u.isLt, ↓reduceDIte]; rfl
    have hx4_2 : x4.get ⟨8 + u.val, by omega⟩ =
        (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
          fwd3.nextRtuState obs32).val.1.out2.get u := by
      have hG : x4.get ⟨8 + u.val, by omega⟩ =
          if h : 8 + u.val < probe2Cfg.rtuUnits then
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
              fwd3.nextRtuState obs32).val.1.out1[8 + u.val]'h
          else
            (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
              fwd3.nextRtuState obs32).val.1.out2[
              8 + u.val - probe2Cfg.rtuUnits]'(by change 8 + u.val - 8 < 8; omega) :=
        encodeAndRtu_feats_get probe2Cfg s4 obs ⟨8 + u.val, by change 8 + u.val < 16; omega⟩
      rw [hG]
      have hN : ¬ (8 + u.val < probe2Cfg.rtuUnits) := by change ¬ (8 + u.val < 8); omega
      simp only [hN, ↓reduceDIte]
      change (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams
        fwd3.nextRtuState obs32).val.1.out2[8 + u.val - 8]'(by change 8 + u.val - 8 < 8; omega) = _
      simp only [Nat.add_sub_cancel_left]; rfl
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
      (480 / 1000 : ℚ) * cAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (1001 / 1000 : ℚ) * cAbs := fun j => by
    by_cases hj : j.val < 8
    · have hU := hUnitRtu ⟨j.val, hj⟩
      have hEq : (⟨j.val, by omega⟩ : Fin 16) = j := Fin.ext rfl
      exact ⟨hEq ▸ hU.1, hEq ▸ hU.2.2.2.2.1, hEq ▸ hU.2.2.2.2.2.1⟩
    · have hU := hUnitRtu ⟨j.val - 8, by omega⟩
      have hEq : (⟨8 + (j.val - 8), by omega⟩ : Fin 16) = j := Fin.ext (by dsimp only; omega)
      exact ⟨hEq ▸ hU.2.1, hEq ▸ hU.2.2.2.2.2.2.1, hEq ▸ hU.2.2.2.2.2.2.2.1⟩
  have hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (184 / 100 : ℚ) * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (33 / 10 : ℚ) * cAbs := fun j => by
    by_cases hj : j.val < 8
    · have hU := hUnitRtu ⟨j.val, hj⟩
      have hEq : (⟨j.val, by omega⟩ : Fin 16) = j := Fin.ext rfl
      exact ⟨hEq ▸ hU.2.2.1, hEq ▸ hU.2.2.2.2.2.2.2.2.2.2.1,
        hEq ▸ hU.2.2.2.2.2.2.2.2.2.2.2.2.1, hEq ▸ hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · have hU := hUnitRtu ⟨j.val - 8, by omega⟩
      have hEq : (⟨8 + (j.val - 8), by omega⟩ : Fin 16) = j := Fin.ext (by dsimp only; omega)
      exact ⟨hEq ▸ hU.2.2.2.1, hEq ▸ hU.2.2.2.2.2.2.2.2.2.2.2.1,
        hEq ▸ hU.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEq ▸ hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hcB := (hUnitRtu ⟨0, by decide⟩).2.2.2.2.2.2.2.2
  have hPairSplit : ∀ (f : Fin 16 → ℚ),
      ((List.finRange 16).map f).sum =
        ((List.finRange 8).map fun u : Fin 8 =>
          f ⟨u.val, by omega⟩ + f ⟨8 + u.val, by omega⟩).sum := fun f => by
    have hL : List.finRange 16 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
         ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
         ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] := by
      decide
    have hR : List.finRange 8 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by
      decide
    rw [hL, hR]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hSum4Le : ((List.finRange 16).map fun j => numerical32 (x4.get j) ^ 2).sum ≤
      (905 / 100 : ℚ) * ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum := by
    rw [hPairSplit (fun j => numerical32 (x4.get j) ^ 2),
      hPairSplit (fun j => numerical32 (x2.get j) ^ 2),
      ← list_sum_mul_left]
    exact list_sum_le_sum (List.finRange 8) _ _ fun u _ =>
      (hUnitRtu u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hxN2Each, hxN4Each, hSumXN2⟩ :=
    perceiving_rmsNorm_pair_bounds x2 x4 cAbs hcB.1 hcB.2.1 hx2Each hx4Each hSum4Le
  set xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hTrunkEntry : ∀ k : Fin 16,
      (45 / 1000 : ℚ) + (95 / 1000 : ℚ) * numerical32 (xN2.get k) ^ 2 ≤
        numerical32 (fwd2.zLatent.get k).value * numerical32 (fwd4.zLatent.get k).value ∧
      (37 / 100 : ℚ) ≤ |numerical32 (fwd2.zLatent.get k).value| ∧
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
        ((compactTrunk_forwardWithCache_finite probe2Cfg.trunkCfg trunk x4
          (fun j => (hx4Each j).1)).2.2 k).1
      have hTB := tanh_bounds _ hOF
      have hCont := unitSigned_contains_of_bounds _ hE.2.1 hTB.1 hTB.2
      exact unitSigned.saturate_identity _ hCont
    rw [hZ2Val, hZ4Val]
    exact ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hSum := list_sum_le_sum (List.finRange 16)
      (fun k => (45 / 1000 : ℚ) + (95 / 1000 : ℚ) * numerical32 (xN2.get k) ^ 2)
      (fun k => numerical32 (fwd2.zLatent.get k).value * numerical32 (fwd4.zLatent.get k).value)
      (fun k _ => (hTrunkEntry k).1)
    rw [list_sum_add, list_sum_const, list_sum_mul_left, List.length_finRange] at hSum
    have hSumXN2' : (1578 / 100 : ℚ) ≤
        ((List.finRange 16).map fun k : Fin 16 => numerical32 (xN2.get k) ^ 2).sum := hSumXN2
    norm_num at hSum
    exact le_trans (by linarith only [hSumXN2']) hSum
  · have hSum := list_sum_le_sum (List.finRange 16) (fun _ => (37 / 100 : ℚ) ^ 2)
      (fun k => numerical32 (fwd2.zLatent.get k).value ^ 2) (fun k _ => by
        have h := pow_le_pow_left₀ (by norm_num) (hTrunkEntry k).2.1 2
        rwa [sq_abs] at h)
    rw [list_sum_const, List.length_finRange] at hSum; norm_num at hSum
    exact le_trans (by norm_num) hSum
  · have hSum := list_sum_le_sum (List.finRange 16)
      (fun k => numerical32 (fwd2.zLatent.get k).value ^ 2) (fun _ => (1 : ℚ)) (fun k _ => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hTrunkEntry k).2.2 2
        rwa [sq_abs, one_pow] at h)
    rw [list_sum_const, List.length_finRange] at hSum
    exact le_trans hSum (by norm_num)

end AcornVerif.V2.AgentV2PerceivingFrame2Dot
