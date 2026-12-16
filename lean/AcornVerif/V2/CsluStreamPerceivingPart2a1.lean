module

public import AcornVerif.V2.CsluStreamPerceivingPart1
public import AcornVerif.V2.CsluZeroObsPart1a
public import AcornVerif.V2.CsluZeroObsSeeds

@[expose] public section

namespace AcornVerif.V2.CsluStreamPerceiving

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.PortableErrorBase
open AcornVerif.Intent.CsluImplementation (unitAct32_props csluStep32_props
  capScale32_props)
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite admit32_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving

theorem perc_zeroObs_fwd_q_bound (s : Acorn.Cslu.CsluState percW)
    (p : PolyPercept percW.iface) (hInv : CsluZeroObsInv percW s)
    (hTok : p.obs.tokens = [])
    (hMask : ∀ j : Fin percW.iface.maxScalars, p.obs.scalarMask.get j = false)
    {dBg gScale bBv hScale hConst wMax : ℚ}
    (hgScale1 : 1 ≤ gScale) (hgScaleHi : gScale ≤ 2)
    (hExp : Real.exp (dBg : ℝ) ≤ (gScale : ℝ))
    (hbBv0 : 0 ≤ bBv) (hbBvHi : bBv ≤ 1 / 4)
    (hhScale0 : 0 ≤ hScale) (hhConst0 : 0 ≤ hConst)
    (hhLe : hScale / 2 + hConst ≤ 1 / 2)
    (hwMax0 : 0 ≤ wMax) (hwMax1 : wMax ≤ 1)
    (hBg : ∀ i, i < 16 → i % 2 = 0 → (getB32 s.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ dBg)
    (hBv : ∀ i, i < 16 → i % 2 = 0 → (getB32 s.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s.mem.params.bv i)| ≤ bBv)
    (hHCur : ∀ i, i < 16 → i % 2 = 0 → (getB32 s.mem.dyn.hCur i).Finite ∧
      |numerical32 (getB32 s.mem.dyn.hCur i)| ≤ hScale * initGateUpper i + hConst)
    (hBiasB : ∀ a : Fin 2, (getB32 s.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s.head.wBias a.val)| ≤ 10)
    (hWMemB : ∀ idx, |numerical32 (getB32 s.memHead.wMem idx)| ≤ wMax) :
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
      obs fwdB.1 fwdRec.2.2).val
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        (hScale + gScale * (bBv + 1 / 1000)) * initGateUpper i + (hConst + 2 / 100000)) ∧
    (∀ a : Fin 2, (getB32 qVals a.val).Finite ∧
      |numerical32 (getB32 qVals a.val) - numerical32 (getB32 s.head.wBias a.val)| ≤
        wMax * ((hScale + gScale * (bBv + 1 / 1000)) * (145 / 128) + 8 * (hConst + 2 / 100000)) +
          1 / 10000) := by
  dsimp only
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg p.obs).val
  have hObs : ∀ j, getB32 obs j = .zero := encodeObs_allZero s.cfg.baseCfg p.obs hTok hMask
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  have hRec := recForward_zeroObs s.cfg s.mem obs (by rw [hInv.cfg_eq]; rfl) hObs
    hInv.bv_odd_zero hInv.hCur_odd_zero
  have hIUB : ∀ i, i < 16 → 0 ≤ initGateUpper i ∧ initGateUpper i ≤ 1 / 2 := fun i hi => by
    unfold initGateUpper
    rcases (by omega : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
      i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7) with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have hFwdB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        (hScale + gScale * (bBv + 1 / 1000)) * initGateUpper i + (hConst + 2 / 100000) := by
    intro i hi hEv
    obtain ⟨hg, hv, hh⟩ := hRec.1 i hi
    have hG0 := g0Val_bounds i hi hEv
    have hGP := unitAct32_props (admit32 (getB32 s.mem.params.bg i))
    have hGS := sigmoid_shift_bounds i hi (getB32 s.mem.params.bg i) (hBg i hi hEv).1
      hgScale1 (by linarith) hExp (hBg i hi hEv).2
    have hVUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s.mem.params.bv i)
      (hBv i hi hEv).1 (B := bBv) hbBv0 (by rw [one_mul]; exact (abs_le.mp (hBv i hi hEv).2).2)
    have hVDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s.mem.params.bv i)
      (hBv i hi hEv).1 (B := bBv) hbBv0 (by linarith [(abs_le.mp (hBv i hi hEv).2).1])
    have hVB : |numerical32 (getB32 fwdRec.2.1 i)| ≤ bBv + 1 / 1000 := by
      rw [hv, admit32_of_finite _ (hBv i hi hEv).1, abs_le]; constructor <;> linarith
    have hHC := hHCur i hi hEv
    have hHC1 : |numerical32 (getB32 s.mem.dyn.hCur i)| ≤ 1 := by
      have hIU := hIUB i hi
      nlinarith only [hHC.2, hIU.1, hIU.2, hhScale0, hhConst0, hhLe]
    have hGHi : numerical32 (getB32 fwdRec.1 i) ≤ gScale * initGateUpper i + 1 / 100000 := by
      rw [hg]; nlinarith [hGS.2, hG0.2.1, hgScale1]
    have hG0L : 0 ≤ numerical32 (getB32 fwdRec.1 i) := by rw [hg]; exact hGP.2.1
    have hG1U : numerical32 (getB32 fwdRec.1 i) ≤ 1 := by rw [hg]; exact hGP.2.2.1
    have hStp := (csluStep32_props (getB32 s.mem.dyn.hCur i) (getB32 fwdRec.1 i)
      (getB32 fwdRec.2.1 i)).2.1
      hHC.1 (by rw [hg]; exact hGP.1) (by rw [hv]; exact (unitAct32_props _).2.2.2.1)
      (by linarith [(abs_le.mp hHC1).1]) (by linarith [(abs_le.mp hHC1).2])
      hG0L hG1U (by linarith [(abs_le.mp hVB).1]) (by linarith [(abs_le.mp hVB).2])
    rw [← hg, ← hv] at hh
    have hE := abs_le.mp hStp.2.2; rw [← hh] at hE
    refine ⟨hRec.2.1 i, ?_⟩
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h3 : (numerical32 (getB32 fwdRec.1 i) : ℝ) ≤
        (gScale : ℝ) * (initGateUpper i : ℝ) + 1 / 100000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
    have h4 : (0 : ℝ) ≤ numerical32 (getB32 fwdRec.1 i) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    have h5 : (numerical32 (getB32 fwdRec.1 i) : ℝ) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
    have h6 : (0 : ℝ) ≤ (bBv : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hbBv0
    have h7 : (bBv : ℝ) ≤ 1 / 4 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hbBvHi; push_cast at h; exact h
    have h8 : (0 : ℝ) ≤ (hScale : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hhScale0
    have h9 : (0 : ℝ) ≤ (hConst : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hhConst0
    have h10 : (0 : ℝ) ≤ (initGateUpper i : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hIUB i hi).1
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨hFwdB, fun a => ?_⟩
  set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  have hFB := forwardBankCslu_zeroObs s obs fwdRec.2.2 hInv hObs hRec.2.1 hRec.2.2
  have hQ := evalQValuesCslu_zeroObs2_approx s obs fwdB.1 fwdRec.2.2 hInv
    (fun j => by rw [hObs j]; exact isZero32_zero) hFB.1 hBiasB
    (fun idx => (hWMemB idx).trans hwMax1)
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · have hF := hFwdB i hi hEv
        have hIU := hIUB i hi
        have hP1 : gScale * (bBv + 1 / 1000) ≤ 6 / 10 := by nlinarith
        exact ⟨hF.1, by nlinarith [hF.2, hIU.1, hIU.2, hhScale0, hhConst0, hhLe, hP1]⟩
      · exact ⟨(hRec.2.2 i (by omega)).1, by rw [(hRec.2.2 i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hO => hRec.2.2 i hO) a
  refine ⟨hQ.1, ?_⟩
  have hSum : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 fwdRec.2.2 (2 * k))| ≤
      wMax * ((hScale + gScale * (bBv + 1 / 1000)) * (145 / 128) + 8 * (hConst + 2 / 100000)) := by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
              numerical32 (getB32 fwdRec.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8,
            wMax * ((hScale + gScale * (bBv + 1 / 1000)) * initGateUpper (2 * k) +
              (hConst + 2 / 100000)) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk
            rw [abs_mul]
            exact mul_le_mul (hWMemB _) (hFwdB (2 * k) (by omega) (by omega)).2
              (abs_nonneg _) hwMax0
      _ = wMax * ((hScale + gScale * (bBv + 1 / 1000)) * (∑ k ∈ Finset.range 8,
            initGateUpper (2 * k)) + 8 * (hConst + 2 / 100000)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range]; ring
      _ = wMax * ((hScale + gScale * (bBv + 1 / 1000)) * (145 / 128) +
            8 * (hConst + 2 / 100000)) := by rw [sum_initGateUpper]
  have h1 := abs_le.mp hQ.2; have h2 := abs_le.mp hSum
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

structure PercInrSt4 (wMem0 : Array Binary32) (a2 : Fin 2) (hit : Bool)
    (r4 : Acorn.Cslu.CsluState percW)
    (pr4 : Acorn.Cslu.CsluPrevRecord percW.iface.maxActions.word.toNat) : Prop where
  inv : CsluZeroObsInv percW r4
  cnt : r4.stepCount = 4
  rng : r4.actRng = Rng.advance 8 (csluSeedToRng 0)
  sig : r4.sigmaR = Binary32.one
  prev : r4.prev = some pr4
  prA : pr4.base.action = a2
  prQ0 : IsZero32 pr4.base.qVal
  prH0 : ∀ i, i < 16 → IsZero32 (getB32 pr4.prevH i)
  hCur0 : ∀ i, i < 16 → IsZero32 (getB32 r4.mem.dyn.hCur i)
  wBiasA2 : getB32 r4.head.wBias a2.val = if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const
  bBiasA2 : getB32 r4.head.betaBias a2.val = r2a2BetaBiasInitConst
  wBiasO : getB32 r4.head.wBias (otherFin2 a2).val = .zero
  bBiasO : getB32 r4.head.betaBias (otherFin2 a2).val = r2a2BetaBiasInitConst
  hBiasO : getB32 r4.head.hBias (otherFin2 a2).val = .zero
  vBiasO : getB32 r4.head.vBias (otherFin2 a2).val = .zero
  wMem : ∀ idx, numerical32 (getB32 r4.memHead.wMem idx) = numerical32 (getB32 wMem0 idx)
  bv : ∀ i, i < 16 → (getB32 r4.mem.params.bv i).Finite ∧
    |numerical32 (getB32 r4.mem.params.bv i)| ≤ 502 / 10000
  bg : ∀ i, i < 16 → (getB32 r4.mem.params.bg i).Finite ∧
    |numerical32 (getB32 r4.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      502 / 10000
  bMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 r4.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 r4.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 r4.memHead.betaMem (a.val * 16 + i)) ≤ -436 / 100

end AcornVerif.V2.CsluStreamPerceiving
