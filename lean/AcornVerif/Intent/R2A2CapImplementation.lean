module

public import AcornVerif.Intent.R2A2CapImplBeta
public import AcornVerif.Intent.Decisions
public import AcornVerif.PortableActivationError

@[expose] public section

namespace AcornVerif.Intent.R2A2CapImplementation

open LeanIntent Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.Intent.R2A2Cap AcornVerif.Intent.Decisions
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation.Internal

structure kernelValid (k : R2A2CapKernelFn) : Prop where
  factoryCoupled : k.factory = mkR2A2CapFactory k.ops
  admitsAll : ∀ w : WireInterface, k.factory.admitInterface w = true
  workPos : ∀ w : WireInterface, 0 < (k.factory.envelope w).maxStepWorkUnits.toNat
  stepLegal : ∀ (w : WireInterface) (s : WireState w) (p : PolyPercept w.iface),
    PolyAction.Legal p.available (k.factory.step w s p).1
  initSizes :
    let s0 := k.factory.init probeWire 0
    let c := s0.cfg
    s0.stepCount = 0 ∧ s0.prev = none ∧ s0.gtAccrual = .zero ∧
      s0.sparse.valW.size = c.bankSize * (c.fanIn / 2) ∧
      s0.sparse.gateW.size = c.bankSize * (c.fanIn / 2) ∧
      s0.head.wLin.size = c.actCount * c.obsDim ∧
      s0.head.wNl.size = c.actCount * c.bankSize ∧
      s0.head.wBias.size = c.actCount ∧
      s0.stats.rankUtil.size = c.bankSize ∧
      s0.stats.unitAge.size = c.bankSize
  stepProgress : ∀ (w : WireInterface) (s : WireState w) (p : PolyPercept w.iface),
    (k.factory.step w s p).2.stepCount = s.stepCount + 1 ∧
      (k.factory.step w s p).2.prev.isSome = true
  twoStepLearns :
    let s0 := k.factory.init probeWire 0
    let s1 := (k.factory.step probeWire s0 probePercept0).2
    let s2 := (k.factory.step probeWire s1 probePercept1).2
    s2.head.wBias ≠ s1.head.wBias
  nonFiniteRewardSanitized : ∀ (w : WireInterface) (s : WireState w) (p : PolyPercept w.iface),
    Acorn.R2A2Cap.isFiniteBits32 p.reward.bits = false →
      k.factory.step w s p = k.factory.step w s { p with reward := .zero }
  admitWordExact : ∀ b : UInt32,
    k.ops.admitWord b = if Acorn.R2A2Cap.isFiniteBits32 b then b else 0
  sparseUnitBounds : ∀ u p q,
    (k.ops.sparseUnit u p q).Finite ∧
      -1 ≤ numerical32 (k.ops.sparseUnit u p q) ∧
      numerical32 (k.ops.sparseUnit u p q) ≤ 1
  sparseUnitZeroP : ∀ u q, numerical32 (k.ops.sparseUnit u .zero q) = 0
  sparseUnitBilinearZeroQ : ∀ p, numerical32 (k.ops.sparseUnit .bilinear p .zero) = 0
  sparseUnitApprox : ∀ p q : Binary32, p.Finite → q.Finite →
    |(numerical32 (k.ops.sparseUnit .bilinear p q) : ℝ) -
      realTanh (numerical32 p : ℝ) * realTanh (numerical32 q : ℝ)| ≤ 1 / 1000000 ∧
    |(numerical32 (k.ops.sparseUnit .tanhGlu p q) : ℝ) -
      realTanh (numerical32 p : ℝ) * realSigmoid (numerical32 q : ℝ)| ≤ 1 / 1000000
  betaBounds : ∀ b β dβ,
    let c := (k.factory.init probeWire 0).cfg
    (k.ops.updateBeta c b β dβ).Finite ∧
      numerical32 c.betaMin ≤ numerical32 (k.ops.updateBeta c b β dβ) ∧
      numerical32 (k.ops.updateBeta c b β dβ) ≤ numerical32 (c.betaMaxOf b) ∧
      (k.ops.stepSize (k.ops.updateBeta c b β dβ)).Finite ∧
      0 < numerical32 (k.ops.stepSize (k.ops.updateBeta c b β dβ)) ∧
      numerical32 (k.ops.stepSize (k.ops.updateBeta c b β dβ)) ≤
        numerical32 (c.etaOf b) + 1 / 1000000
  stepSizeExpError : ∀ (b : Acorn.R2A2Cap.Block) (β : Binary32),
    let c := (k.factory.init probeWire 0).cfg
    β.Finite → numerical32 c.betaMin ≤ numerical32 β →
      numerical32 β ≤ numerical32 (c.betaMaxOf b) →
      (k.ops.stepSize β).Finite ∧
        0 < numerical32 (k.ops.stepSize β) ∧
        |(numerical32 (k.ops.stepSize β) : ℝ) - Real.exp (numerical32 β : ℝ)| ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (Real.exp (numerical32 β : ℝ))
  updateBetaExact : ∀ b β dβ,
    let c := (k.factory.init probeWire 0).cfg
    let raw := (admit32 β).add (admit32 dβ)
    let res := k.ops.updateBeta c b β dβ
    (raw.less c.betaMin = true → res = c.betaMin) ∧
      ((c.betaMaxOf b).less raw = true → res = c.betaMaxOf b) ∧
      (raw.Finite → numerical32 raw < numerical32 c.betaMin → res = c.betaMin) ∧
      (raw.Finite → numerical32 (c.betaMaxOf b) < numerical32 raw → res = c.betaMaxOf b) ∧
      (raw.Finite → numerical32 c.betaMin ≤ numerical32 raw →
        numerical32 raw ≤ numerical32 (c.betaMaxOf b) → res = raw)
  utilProps : ∀ σ ws,
    (k.ops.perturbationUtil σ ws).Finite ∧
      0 ≤ numerical32 (k.ops.perturbationUtil σ ws) ∧
      ((¬ σ.Finite ∨ numerical32 σ ≤ 0 ∨ ¬ ws.Finite ∨ numerical32 ws ≤ 0) →
        numerical32 (k.ops.perturbationUtil σ ws) = 0)
  utilExact : ∀ σ ws,
    σ.Finite → 0 ≤ numerical32 σ → ws.Finite → 0 ≤ numerical32 ws → (σ.mul ws).Finite →
      (numerical32 (k.ops.perturbationUtil σ ws) : ℝ) =
        roundNearestEven Format.binary32 ((numerical32 σ : ℝ) * (numerical32 ws : ℝ))
  gtEligibleIff : ∀ q : GtQuery32,
    let c := (k.factory.init probeWire 0).cfg
    q.meanAlpha.Finite → q.medAlpha.Finite → q.rankUtil.Finite → q.medUtil.Finite →
      (c.confFactor.mul q.medAlpha).Finite →
      (k.ops.gtEligible c q = true ↔
        q.accrualReady = true ∧ c.maturity ≤ q.age ∧
        numerical32 q.meanAlpha ≤ numerical32 (c.confFactor.mul q.medAlpha) ∧
        numerical32 q.rankUtil ≤ numerical32 q.medUtil)
  biasTransferBounds : ∀ wb fm wu,
    let c := (k.factory.init probeWire 0).cfg
    (k.ops.biasTransfer c wb fm wu).Finite ∧
      -(numerical32 c.weightBound) ≤ numerical32 (k.ops.biasTransfer c wb fm wu) ∧
      numerical32 (k.ops.biasTransfer c wb fm wu) ≤ numerical32 c.weightBound
  biasTransferExact : ∀ wb fm wu,
    let c := (k.factory.init probeWire 0).cfg
    let raw := (admit32 wb).add ((admit32 fm).mul (admit32 wu))
    let res := k.ops.biasTransfer c wb fm wu
    (raw.isNaN = true → res = .zero) ∧
      (raw.less c.weightBound.negate = true → res = c.weightBound.negate) ∧
      (c.weightBound.less raw = true → res = c.weightBound) ∧
      (raw.Finite → numerical32 raw < -(numerical32 c.weightBound) → res = c.weightBound.negate) ∧
      (raw.Finite → numerical32 c.weightBound < numerical32 raw → res = c.weightBound) ∧
      (raw.Finite → -(numerical32 c.weightBound) ≤ numerical32 raw →
        numerical32 raw ≤ numerical32 c.weightBound → res = raw)
  selectTieIff : ∀ q qMax,
    let c := (k.factory.init probeWire 0).cfg
    q.Finite → qMax.Finite →
      (k.ops.selectTie c q qMax = true ↔
        (qMax.sub q).Finite ∧
        -(numerical32 c.tieWindow) ≤ numerical32 (qMax.sub q) ∧
        numerical32 (qMax.sub q) ≤ numerical32 c.tieWindow)
  selectTieNonFiniteFalse : ∀ q qMax,
    let c := (k.factory.init probeWire 0).cfg
    (¬ q.Finite ∨ ¬ qMax.Finite) → k.ops.selectTie c q qMax = false

noncomputable def r2a2CapView (k : R2A2CapKernelFn) : AcornVerif.Intent.R2A2Cap.Model :=
  let s0 := k.factory.init probeWire 0
  let c := s0.cfg
  let ok := @decide (kernelValid k) (Classical.propDecidable _)
  { cfg :=
      { obsDim := c.obsDim
        bankSize := c.bankSize
        fanIn := c.fanIn
        actCount := c.actCount
        fanInIndices := c.fanInIndices
        etaLin := numerical32 c.etaLin
        etaNl := numerical32 c.etaNl
        etaBias := numerical32 c.etaBias
        etaSparse := numerical32 c.etaSparse
        betaMin := numerical32 c.betaMin
        betaMaxLin := numerical32 c.betaMaxLin
        betaMaxNl := numerical32 c.betaMaxNl
        betaMaxBias := numerical32 c.betaMaxBias
        alphaInitLin := numerical32 c.alphaInitLin
        alphaInitNl := numerical32 c.alphaInitNl
        alphaInitBias := numerical32 c.alphaInitBias
        weightBound := numerical32 c.weightBound
        maturity := c.maturity
        confFactor := numerical32 c.confFactor
        tieWindow := numerical32 c.tieWindow
        workPerStep := if ok then (k.factory.envelope probeWire).maxStepWorkUnits.toNat else 0 }
    stepSize := ratExp
    updateBeta := fun (b, β, dβ) =>
      clampRat (numerical32 c.betaMin) (numerical32 (c.betaMaxOf (toExecBlock b))) (β + dβ)
    sparseUnit := fun (k, p, q) =>
      match k with
      | .bilinear => clampRat (-1) 1 p * clampRat (-1) 1 q
      | .tanhGlu => clampRat (-1) 1 p * ((1 + clampRat (-1) 1 q) / 2)
    perturbationUtil := fun (σ, ws) => maxZero σ * maxZero ws
    gtEligible := fun q =>
      q.accrualReady && decide (c.maturity ≤ q.age) &&
        decide (q.meanAlpha ≤ numerical32 c.confFactor * q.medAlpha) &&
        decide (q.rankUtil ≤ q.medUtil)
    biasTransfer := fun (wb, fm, wu) =>
      clampRat (-(numerical32 c.weightBound)) (numerical32 c.weightBound) (wb + fm * wu)
    admitWord32 := if ok then k.ops.admitWord else fun b => b
    selectTie := fun (q, qMax) =>
      decide (-(numerical32 c.tieWindow) ≤ qMax - q ∧ qMax - q ≤ numerical32 c.tieWindow) }

theorem sparseUnit32_bounds (k : Acorn.R2A2Cap.UnitKind) (p q : Binary32) :
    (sparseUnit32 k p q).Finite ∧
      -1 ≤ numerical32 (sparseUnit32 k p q) ∧
      numerical32 (sparseUnit32 k p q) ≤ 1 ∧
      numerical32 (sparseUnit32 k .zero q) = 0 ∧
      numerical32 (sparseUnit32 .bilinear p .zero) = 0 := by
  have hpf := admit32_finite p
  have hqf := admit32_finite q
  have hAd0 : admit32 Binary32.zero = .zero := admit32_of_finite .zero (by decide)
  have hBounds : -1 ≤ numerical32 (sparseUnit32 k p q) ∧ numerical32 (sparseUnit32 k p q) ≤ 1 := by
    cases k with
    | bilinear =>
      have hm := mul32_in_unit (Portable.tanh (admit32 p)) (Portable.tanh (admit32 q))
        (tanh_finite _ hpf) (tanh_finite _ hqf) (tanh_bounds _ hpf) (tanh_bounds _ hqf)
      unfold sparseUnit32
      dsimp only
      rw [admit32_of_finite _ hm.1]
      exact hm.2
    | tanhGlu =>
      have hs := sigmoid_bounds (admit32 q) hqf
      have hm := mul32_in_unit (Portable.tanh (admit32 p)) (Portable.sigmoid (admit32 q))
        (tanh_finite _ hpf) (sigmoid_finite _ hqf) (tanh_bounds _ hpf)
        ⟨by linarith only [hs.1], hs.2⟩
      unfold sparseUnit32
      dsimp only
      rw [admit32_of_finite _ hm.1]
      exact hm.2
  have hZ1 : numerical32 (sparseUnit32 k .zero q) = 0 := by
    cases k with
    | bilinear =>
      unfold sparseUnit32
      dsimp only
      rw [hAd0, tanh_zero]
      have hm := mul32_zero_left (Portable.tanh (admit32 q)) (tanh_finite _ hqf)
      rw [admit32_of_finite _ hm.1]
      exact hm.2
    | tanhGlu =>
      unfold sparseUnit32
      dsimp only
      rw [hAd0, tanh_zero]
      have hm := mul32_zero_left (Portable.sigmoid (admit32 q)) (sigmoid_finite _ hqf)
      rw [admit32_of_finite _ hm.1]
      exact hm.2
  have hZ2 : numerical32 (sparseUnit32 .bilinear p .zero) = 0 := by
    unfold sparseUnit32
    dsimp only
    rw [hAd0, tanh_zero]
    have hm := mul32_zero_right (Portable.tanh (admit32 p)) (tanh_finite _ hpf)
    rw [admit32_of_finite _ hm.1]
    exact hm.2
  exact ⟨by cases k <;> exact admit32_finite _, hBounds.1, hBounds.2, hZ1, hZ2⟩

private theorem unit_prod_approx (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (haB : -1 ≤ numerical32 a ∧ numerical32 a ≤ 1)
    (hbB : -1 ≤ numerical32 b ∧ numerical32 b ≤ 1)
    (A B : ℝ) (hAB : |A| ≤ 1)
    (hErrA : |(numerical32 a : ℝ) - A| ≤ (2 : ℝ) ^ (-23 : Int))
    (hErrB : |(numerical32 b : ℝ) - B| ≤ (2 : ℝ) ^ (-23 : Int)) :
    |(numerical32 (admit32 (a.mul b)) : ℝ) - A * B| ≤ 1 / 1000000 := by
  have hm := mul32_in_unit a b ha hb haB hbB
  rw [admit32_of_finite _ hm.1]
  have haR : |(numerical32 a : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast haB.1, by exact_mod_cast haB.2⟩
  have hbR : |(numerical32 b : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hbB.1, by exact_mod_cast hbB.2⟩
  have habR : |(numerical32 a : ℝ) * (numerical32 b : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) := by
    rw [abs_mul, zpow_zero]
    exact (mul_le_mul haR hbR (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hUlpMul :
      ulp Format.binary32 ((numerical32 a : ℝ) * (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) :=
    ulp32_le_m23 habR
  have hMulErr :
      |(numerical32 (a.mul b) : ℝ) - (numerical32 a : ℝ) * (numerical32 b : ℝ)| ≤
        (2 : ℝ) ^ (-24 : Int) := by
    have hRne := binary32_mul_roundNearestEven a b ha hb hm.1
    rw [hRne]
    have hHalf := roundNearestEven_half_ulp Format.binary32
      ((numerical32 a : ℝ) * (numerical32 b : ℝ))
    have h24 : (2 : ℝ) ^ (-23 : Int) / 2 = (2 : ℝ) ^ (-24 : Int) := by norm_num
    exact hHalf.trans ((div_le_div_of_nonneg_right hUlpMul (by norm_num)).trans_eq h24)
  have hSplit :
      (numerical32 (a.mul b) : ℝ) - A * B =
        ((numerical32 (a.mul b) : ℝ) - (numerical32 a : ℝ) * (numerical32 b : ℝ)) +
          (((numerical32 a : ℝ) - A) * (numerical32 b : ℝ) + A * ((numerical32 b : ℝ) - B)) := by
    ring
  rw [hSplit]
  have hTri1 := abs_add_le
    ((numerical32 (a.mul b) : ℝ) - (numerical32 a : ℝ) * (numerical32 b : ℝ))
    (((numerical32 a : ℝ) - A) * (numerical32 b : ℝ) + A * ((numerical32 b : ℝ) - B))
  have hTri2 := abs_add_le
    (((numerical32 a : ℝ) - A) * (numerical32 b : ℝ))
    (A * ((numerical32 b : ℝ) - B))
  rw [abs_mul, abs_mul] at hTri2
  have hTerm1 : |(numerical32 a : ℝ) - A| * |(numerical32 b : ℝ)| ≤ (2 : ℝ) ^ (-23 : Int) * 1 :=
    mul_le_mul hErrA hbR (abs_nonneg _) (by norm_num)
  have hTerm2 : |A| * |(numerical32 b : ℝ) - B| ≤ 1 * (2 : ℝ) ^ (-23 : Int) :=
    mul_le_mul hAB hErrB (abs_nonneg _) (by norm_num)
  have hNum :
      (2 : ℝ) ^ (-24 : Int) + ((2 : ℝ) ^ (-23 : Int) * 1 + 1 * (2 : ℝ) ^ (-23 : Int)) ≤
        1 / 1000000 := by norm_num
  exact hTri1.trans ((add_le_add hMulErr (hTri2.trans (add_le_add hTerm1 hTerm2))).trans hNum)

theorem sparseUnit32_approx (p q : Binary32) (hp : p.Finite) (hq : q.Finite) :
    |(numerical32 (sparseUnit32 .bilinear p q) : ℝ) -
      realTanh (numerical32 p : ℝ) * realTanh (numerical32 q : ℝ)| ≤ 1 / 1000000 ∧
    |(numerical32 (sparseUnit32 .tanhGlu p q) : ℝ) -
      realTanh (numerical32 p : ℝ) * realSigmoid (numerical32 q : ℝ)| ≤ 1 / 1000000 := by
  have hTanhErr : ∀ x : Binary32, x.Finite →
      |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤
        (2 : ℝ) ^ (-23 : Int) := by
    intro x hx
    have hE := (tanh_error x hx).2.2.2.1
    have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) :=
      ulp32_le_m23
        (show |realTanh (numerical32 x : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by
          have hb := realTanh_bounds (numerical32 x : ℝ)
          rw [abs_le, zpow_zero]; exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩)
    have hC : (1 / 2 + (2 : ℝ) ^ (-14 : Int)) ≤ 1 := by norm_num
    exact hE.trans ((mul_le_mul_of_nonneg_right hC (ulp_pos Format.binary32 _).le).trans
      (by simpa using hUlp))
  have hSigErr : |(numerical32 (Portable.sigmoid q) : ℝ) - realSigmoid (numerical32 q : ℝ)| ≤
      (2 : ℝ) ^ (-23 : Int) := by
    have hE := (sigmoid_error q hq).2.2.2.1
    have hUlp : ulp Format.binary32 (realSigmoid (numerical32 q : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) :=
      ulp32_le_m23
        (show |realSigmoid (numerical32 q : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by
          have hb := realSigmoid_bounds (numerical32 q : ℝ)
          rw [abs_le, zpow_zero]; exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩)
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    exact hE.trans ((mul_le_mul_of_nonneg_right hC (ulp_pos Format.binary32 _).le).trans
      (by simpa using hUlp))
  have hAbsTp : |realTanh (numerical32 p : ℝ)| ≤ 1 := by
    have hb := realTanh_bounds (numerical32 p : ℝ)
    rw [abs_le]; exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  have hAdP : admit32 p = p := admit32_of_finite p hp
  have hAdQ : admit32 q = q := admit32_of_finite q hq
  constructor
  · unfold sparseUnit32; dsimp only; rw [hAdP, hAdQ]
    exact unit_prod_approx (Portable.tanh p) (Portable.tanh q) (tanh_finite p hp)
      (tanh_finite q hq) (tanh_bounds p hp) (tanh_bounds q hq)
      (realTanh (numerical32 p : ℝ)) (realTanh (numerical32 q : ℝ)) hAbsTp
      (hTanhErr p hp) (hTanhErr q hq)
  · unfold sparseUnit32; dsimp only; rw [hAdP, hAdQ]
    have hS := sigmoid_bounds q hq
    exact unit_prod_approx (Portable.tanh p) (Portable.sigmoid q) (tanh_finite p hp)
      (sigmoid_finite q hq) (tanh_bounds p hp) ⟨by linarith only [hS.1], hS.2⟩
      (realTanh (numerical32 p : ℝ)) (realSigmoid (numerical32 q : ℝ)) hAbsTp
      (hTanhErr p hp) hSigErr

theorem sparseUnit32_responsive :
    0 < numerical32 (sparseUnit32 .tanhGlu Binary32.one .zero) ∧
      0 < numerical32 (sparseUnit32 .bilinear Binary32.one Binary32.one) := by
  have hOneFin : Binary32.one.Finite := by decide
  have hZeroFin : Binary32.zero.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hZeroVal : numerical32 Binary32.zero = 0 := by decide
  have hRealTanh : (3 / 5 : ℝ) ≤ realTanh 1 := by
    rw [realTanh_eq_neg_exp, show -(2 * (1 : ℝ)) = -2 by norm_num]
    have hLog2 := PortableExpError.log2_bounds
    have hExpNeg : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      have h1 := exp_le_zpow_log2 (x := (-2 : ℝ)) (k := (-2 : Int))
        (by push_cast; linarith only [hLog2.2])
      have h2 : (2 : ℝ) ^ (-2 : Int) = 1 / 4 := by norm_num
      rwa [h2] at h1
    have hDen : (0 : ℝ) < 1 + Real.exp (-2 : ℝ) := by
      have hp := Real.exp_pos (-2 : ℝ); linarith only [hp]
    rw [le_div_iff₀ hDen]; linarith only [hExpNeg]
  have hRealSig : realSigmoid 0 = 1 / 2 := by
    rw [realSigmoid_eq_div, neg_zero, Real.exp_zero]; norm_num
  constructor
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast
    have hA := (abs_le.mp (sparseUnit32_approx Binary32.one Binary32.zero hOneFin hZeroFin).2).1
    rw [hOneVal, hZeroVal, Rat.cast_one, Rat.cast_zero, hRealSig] at hA
    linarith only [hA, hRealTanh]
  · apply (Rat.cast_lt (K := ℝ)).mp; push_cast
    have hA := (abs_le.mp (sparseUnit32_approx Binary32.one Binary32.one hOneFin hOneFin).1).1
    rw [hOneVal, Rat.cast_one] at hA
    have hSq : (9 / 25 : ℝ) ≤ realTanh 1 * realTanh 1 := by
      have hM := mul_le_mul hRealTanh hRealTanh (by norm_num) (le_trans (by norm_num) hRealTanh)
      linarith only [hM]
    linarith only [hA, hSq]

theorem r2a2CapKernel_valid : kernelValid r2a2CapKernel := by
  rcases r2a2CapKernel_fields with
    ⟨hCoup, hF, _, hAd, hSp, hSt, hUb, hPu, hGt, hBt, hTi⟩
  refine
    { factoryCoupled := hCoup
      admitsAll := by rw [hF]; exact r2a2CapWireFactory_admitInterface_eq
      workPos := by
        intro w
        rw [hF, r2a2CapWireFactory_envelope_eq]
        unfold r2a2CapEnvelope Config.forWire defaultUnitWork
        have hBound : 2 * (w.iface.maxTokens + w.iface.maxScalars) +
            523 * w.iface.maxActions.word.toNat + 14865 < 2 ^ 64 := by
          have h1 : w.iface.maxTokens ≤ Acorn.Wire.maxWireTokens := w.tokensBounded
          have h2 : w.iface.maxScalars ≤ Acorn.Wire.maxWireScalars := w.scalarsBounded
          have h3 : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
          unfold Acorn.Wire.maxWireTokens at h1
          unfold Acorn.Wire.maxWireScalars at h2
          unfold Acorn.Wire.maxWireActions at h3
          omega
        change 0 < (UInt64.ofNat (2 * (w.iface.maxTokens + w.iface.maxScalars) +
          523 * w.iface.maxActions.word.toNat + 14865)).toNat
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hBound]
        omega
      stepLegal := by rw [hF]; exact r2a2CapWireFactory_legal
      initSizes := by
        dsimp only
        rw [hF, r2a2CapWireFactory_init_eq, AgentState.initial_cfg]
        exact AgentState.initial_sizes probeWire (Config.forWire probeWire) 0
      stepProgress := by
        intro w s p
        rw [hF, r2a2CapWireFactory_step_eq]
        exact ⟨r2a2CapStep_stepCount w s p, r2a2CapStep_prev_isSome w s p⟩
      twoStepLearns := by
        dsimp only
        rw [hF]
        exact r2a2CapWireFactory_twoStep_wBias_changes probeWire 0 probePercept0 probePercept1 rfl
      nonFiniteRewardSanitized := by
        intro w s p hNonFin
        rw [hF, r2a2CapWireFactory_step_eq, r2a2CapWireFactory_step_eq]
        exact r2a2CapStep_nonfinite_reward_eq w s p hNonFin
      admitWordExact := by intro b; rw [hAd]; rfl
      sparseUnitBounds := by
        intro u p q
        rw [hSp]
        have h := sparseUnit32_bounds u p q
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      sparseUnitZeroP := by
        intro u q; rw [hSp]; exact (sparseUnit32_bounds u .zero q).2.2.2.1
      sparseUnitBilinearZeroQ := by
        intro p; rw [hSp]; exact (sparseUnit32_bounds .bilinear p .zero).2.2.2.2
      sparseUnitApprox := by
        intro p q hp hq
        rw [hSp]
        exact sparseUnit32_approx p q hp hq
      betaBounds := by
        intro b β dβ
        dsimp only
        rw [hF, hUb, hSt, r2a2CapWireFactory_init_cfg]
        exact updateBeta32_and_stepSize32_bounds probeWire b β dβ
      stepSizeExpError := by
        intro b β
        dsimp only
        intro hFin hLo hHi
        rw [hF, r2a2CapWireFactory_init_cfg] at hLo hHi
        rw [hSt]
        exact stepSize32_exp_error probeWire b β hFin hLo hHi
      updateBetaExact := by
        intro b β dβ
        dsimp only
        rw [hF, hUb, r2a2CapWireFactory_init_cfg]
        exact updateBeta32_exact probeWire b β dβ
      utilProps := by
        intro σ ws
        rw [hPu]
        have h := perturbationUtil32_props σ ws
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      utilExact := by
        intro σ ws hσ hσ0 hws hws0 hMul
        rw [hPu]
        exact (perturbationUtil32_props σ ws).2.2.2 hσ hσ0 hws hws0 hMul
      gtEligibleIff := by
        intro q
        dsimp only
        intro hMa hMedA hRu hMedU hProd
        rw [hF, r2a2CapWireFactory_init_cfg] at hProd ⊢
        rw [hGt]
        exact gtEligible32_iff probeWire q hMa hMedA hRu hMedU hProd
      biasTransferBounds := by
        intro wb fm wu
        dsimp only
        rw [hF, hBt, r2a2CapWireFactory_init_cfg]
        have h := biasTransfer32_bounds probeWire wb fm wu
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      biasTransferExact := by
        intro wb fm wu
        dsimp only
        rw [hF, hBt, r2a2CapWireFactory_init_cfg]
        exact (biasTransfer32_bounds probeWire wb fm wu).2.2.2
      selectTieIff := by
        intro q qMax
        dsimp only
        intro hq hqm
        rw [hF, hTi, r2a2CapWireFactory_init_cfg]
        exact selectTie32_iff probeWire q qMax hq hqm
      selectTieNonFiniteFalse := by
        intro q qMax
        dsimp only
        intro hnf
        rw [hF, hTi, r2a2CapWireFactory_init_cfg]
        exact selectTie32_nonfinite_false probeWire q qMax hnf }

theorem admitWord32_exact_linkage (b : UInt32) :
    (r2a2CapView r2a2CapKernel).admitWord32 b = Acorn.R2A2Cap.admitWord32 b := by
  unfold r2a2CapView
  have hOk : @decide (kernelValid r2a2CapKernel) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) r2a2CapKernel_valid
  simp only [hOk, ↓reduceIte, r2a2CapKernel_fields.2.2.2.1]

theorem r2a2CapKernel_meets_r2a2Cap :
    r2a2CapDeliverable.record.Meets (r2a2CapView r2a2CapKernel) := by
  change r2a2Cap.Meets (r2a2CapView r2a2CapKernel)
  have hOk : @decide (kernelValid r2a2CapKernel) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) r2a2CapKernel_valid
  have hFac : r2a2CapKernel.factory = r2a2CapWireFactory := r2a2CapKernel_fields.2.1
  refine r2a2Cap_meets.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · have hFan := buildFanInIndices_valid 64 64 16 (by decide) (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; decide
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; decide
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; decide
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; decide
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire, probeWire]; decide
    · simp only [r2a2CapView, hOk, ↓reduceIte, hFac, r2a2CapWireFactory_envelope_eq,
        r2a2CapEnvelope, Config.forWire, defaultUnitWork, probeWire]
      decide
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; exact hFan.1
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; exact hFan.2
  · refine ⟨fun k p q => by
        have hp := clampRat_bounds (lo := (-1 : Rat)) (hi := 1) (by norm_num) p
        have hq := clampRat_bounds (lo := (-1 : Rat)) (hi := 1) (by norm_num) q
        cases k with
        | bilinear => exact mul_in_unit hp hq
        | tanhGlu => exact mul_in_unit hp ⟨by linarith only [hq.1], by linarith only [hq.2]⟩,
      fun k q => by
        have h0 : clampRat (-1) 1 0 = 0 := by unfold clampRat; norm_num
        cases k <;> simp only [r2a2CapView, h0, zero_mul],
      fun p => by
        have h0 : clampRat (-1) 1 0 = 0 := by unfold clampRat; norm_num
        simp only [r2a2CapView, h0, mul_zero],
      fun p hp => by
        have h0 : clampRat (-1) 1 0 = 0 := by unfold clampRat; norm_num
        simp only [r2a2CapView, h0]; intro h; exact clampUnit_ne_zero hp (by linarith only [h]),
      fun p hp => ⟨1, by
        have h1 : clampRat (-1) 1 1 = 1 := by unfold clampRat; norm_num
        simp only [r2a2CapView, h1, mul_one]; exact clampUnit_ne_zero hp⟩⟩
  · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire,
      defaultEtaLin_val, defaultEtaNl_val, defaultEtaBias_val, defaultEtaSparse_val,
      defaultAlphaInitLin_val, defaultAlphaInitNl_val, defaultAlphaInitBias_val]
    norm_num
  · have hOrdLin : numerical32 defaultBetaMin < numerical32 (Portable.ln defaultEtaLin) := by
      rw [defaultBetaMin_val]; linarith only [etaLin_ln_spec.2.2.1]
    have hOrdNl : numerical32 defaultBetaMin < numerical32 (Portable.ln defaultEtaNl) := by
      rw [defaultBetaMin_val]; linarith only [etaNl_ln_spec.2.2.1]
    have hOrdBias : numerical32 defaultBetaMin < numerical32 (Portable.ln defaultEtaBias) := by
      rw [defaultBetaMin_val]; linarith only [etaBias_ln_spec.2.2.1]
    refine ⟨fun b => by
        simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg,
          AcornVerif.Intent.R2A2Cap.Config.betaMaxOf]
        cases b with
        | linear => rw [forWire_betaMin, forWire_betaMaxLin]; exact hOrdLin
        | nonlinear => rw [forWire_betaMin, forWire_betaMaxNl]; exact hOrdNl
        | bias => rw [forWire_betaMin, forWire_betaMaxBias]; exact hOrdBias,
      fun β _ => ratExp_pos β,
      fun β₁ β₂ _ hlt => ratExp_strictMono hlt,
      fun b => by
        simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg,
          AcornVerif.Intent.R2A2Cap.Config.betaMaxOf, AcornVerif.Intent.R2A2Cap.Config.etaOf]
        cases b with
        | linear =>
          rw [forWire_betaMaxLin, forWire_etaLin]
          exact etaLin_ln_spec.2.2.2.2.2.1
        | nonlinear =>
          rw [forWire_betaMaxNl, forWire_etaNl]
          exact etaNl_ln_spec.2.2.2.2.2.1
        | bias =>
          rw [forWire_betaMaxBias, forWire_etaBias]
          exact etaBias_ln_spec.2.2.2.2.2.1,
      fun b β dβ => by
        simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg,
          AcornVerif.Intent.R2A2Cap.Config.betaMaxOf, toExecBlock]
        cases b with
        | linear =>
          rw [forWire_betaMin, forWire_betaMaxLin, forWire_betaMaxOf_linear]
          exact clampRat_spec (le_of_lt hOrdLin) (β + dβ)
        | nonlinear =>
          rw [forWire_betaMin, forWire_betaMaxNl, forWire_betaMaxOf_nonlinear]
          exact clampRat_spec (le_of_lt hOrdNl) (β + dβ)
        | bias =>
          rw [forWire_betaMin, forWire_betaMaxBias, forWire_betaMaxOf_bias]
          exact clampRat_spec (le_of_lt hOrdBias) (β + dβ)⟩
  · refine ⟨fun σ ws => mul_nonneg (by unfold maxZero; split <;> first | assumption | exact le_rfl)
        (by unfold maxZero; split <;> first | assumption | exact le_rfl),
      fun ws => by simp only [r2a2CapView, maxZero, le_refl, ↓reduceIte, zero_mul],
      fun σ => by simp only [r2a2CapView, maxZero, le_refl, ↓reduceIte, mul_zero],
      fun σ₁ σ₂ ws h1 h12 hw => by
        simp only [r2a2CapView, maxZero, ite_eq_left h1, ite_eq_left (le_trans h1 (le_of_lt h12)),
          ite_eq_left (le_of_lt hw)]
        exact mul_lt_mul_of_pos_right h12 hw⟩
  · refine ⟨?_, ?_, fun q => by
        simp only [r2a2CapView, Bool.and_eq_true, decide_eq_true_eq, and_assoc]⟩
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire]; decide
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire,
        defaultConfFactor_val]
      norm_num
  · refine ⟨?_, fun wb fm wu => ?_⟩
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire,
        defaultWeightBound_val]
      norm_num
    · have hwb : (0 : Rat) < numerical32 (Config.forWire probeWire).weightBound := by
        simp only [Config.forWire, defaultWeightBound_val]; norm_num
      simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg]
      exact clampRat_spec (by linarith only [hwb]) (wb + fm * wu)
  · refine ⟨fun b hb => ?_, fun b hb => ?_, ?_, fun q qMax => by
        simp only [r2a2CapView, withinWindow, decide_eq_true_eq]⟩
    · rw [admitWord32_exact_linkage]
      unfold Acorn.R2A2Cap.admitWord32
      rw [isFiniteBits32_eq_spec, ite_eq_left hb]
    · rw [admitWord32_exact_linkage]
      unfold Acorn.R2A2Cap.admitWord32
      rw [isFiniteBits32_eq_spec, ite_eq_right (by rw [hb]; decide)]
    · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire,
        defaultTieWindow_val]
      norm_num

theorem r2a2CapView_refutes_of_not_valid (k : R2A2CapKernelFn) (hInv : ¬ kernelValid k) :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView k) := by
  intro hMeets
  have hWork := (r2a2Cap_meets.mp hMeets).1.1.2.2.2.2.2.2.1
  have hF : @decide (kernelValid k) (Classical.propDecidable _) = false :=
    @decide_eq_false _ (Classical.propDecidable _) hInv
  simp only [r2a2CapView, hF, Bool.false_eq_true, ↓reduceIte] at hWork
  exact Nat.lt_irrefl 0 hWork

def mkKernel (ops : R2A2CapOps) : R2A2CapKernelFn where
  ops := ops
  factory := mkR2A2CapFactory ops

def lobotomizedStubFactory : PolyWireFactory WireState where
  agentId := r2a2CapAgentId
  buildId := r2a2CapBuildId
  envelope := r2a2CapEnvelope
  admitInterface _ := true
  init w seed :=
    { cfg := Config.forWire w
      rng := Acorn.Rng.Xoshiro256.seed seed
      stepCount := 0
      gtAccrual := .zero
      sigmaR := .zero
      sparse := { valW := #[], valB := #[], gateW := #[], gateB := #[], vSp := #[] }
      head :=
        { wLin := #[], betaLin := #[], hLin := #[], vLin := #[],
          wNl := #[], betaNl := #[], hNl := #[], vNl := #[],
          wBias := #[], betaBias := #[], hBias := #[], vBias := #[] }
      stats := { fMean := #[], fVar := #[], rankUtil := #[], unitAge := #[] }
      prev := none }
  step w s _ := (⟨0, w.iface.maxActions.positive⟩, s)

def lobotomizedStubKernel : R2A2CapKernelFn :=
  { r2a2CapKernel with factory := lobotomizedStubFactory }

def noOpFactory : PolyWireFactory WireState where
  agentId := r2a2CapAgentId
  buildId := r2a2CapBuildId
  envelope := r2a2CapEnvelope
  admitInterface _ := true
  init := r2a2CapWireInit
  step _ s percept := (percept.available.firstLegal, s)

def noOpFactoryKernel : R2A2CapKernelFn :=
  { r2a2CapKernel with factory := noOpFactory }

def fakeMinimalFactory : PolyWireFactory WireState where
  agentId := r2a2CapAgentId
  buildId := r2a2CapBuildId
  envelope := r2a2CapEnvelope
  admitInterface _ := true
  init := r2a2CapWireInit
  step w s p :=
    let hd :=
      if s.prev.isSome && p.reward == Binary32.one then
        { s.head with wBias := Array.replicate w.iface.maxActions.word.toNat Binary32.one }
      else s.head
    (p.available.firstLegal,
      { s with
        stepCount := s.stepCount + 1
        head := hd
        prev := some
          { obs := #[], feats := #[], pPre := #[], qPre := #[],
            action := p.available.firstLegal, qVal := .zero } })

def mismatchedFactoryKernel : R2A2CapKernelFn :=
  { ops := defaultR2A2CapOps, factory := fakeMinimalFactory }

def nanPassKernel : R2A2CapKernelFn :=
  mkKernel { defaultR2A2CapOps with admitWord := fun b => b }

def uncappedBetaKernel : R2A2CapKernelFn :=
  mkKernel
    { defaultR2A2CapOps with
      updateBeta := fun _ _ β dβ => admit32 ((admit32 β).add (admit32 dβ)) }

def frozenBetaKernel : R2A2CapKernelFn :=
  mkKernel { defaultR2A2CapOps with updateBeta := fun _ _ β _ => β }

def constStepSizeKernel : R2A2CapKernelFn :=
  mkKernel { defaultR2A2CapOps with stepSize := fun _ => ⟨0x3c23d70a⟩ }

def meanUtilKernel : R2A2CapKernelFn :=
  mkKernel { defaultR2A2CapOps with perturbationUtil := fun _ ws => clampNonneg32 ws }

def thresholdGtKernel : R2A2CapKernelFn :=
  mkKernel
    { defaultR2A2CapOps with
      gtEligible := fun cfg q => q.accrualReady && decide (cfg.maturity ≤ q.age) }

def frozenGtKernel : R2A2CapKernelFn :=
  mkKernel { defaultR2A2CapOps with gtEligible := fun _ _ => false }

def badBiasTransferKernel : R2A2CapKernelFn :=
  mkKernel { defaultR2A2CapOps with biasTransfer := fun _ _ _ _ => .zero }

def badTieWindowKernel : R2A2CapKernelFn :=
  mkKernel
    { defaultR2A2CapOps with
      selectTie := fun cfg q qMax =>
        let diff := admit32 ((admit32 qMax).sub (admit32 q))
        !diff.less cfg.tieWindow.negate && !cfg.tieWindow.less diff }

def zeroWorkEnvelopeKernel : R2A2CapKernelFn :=
  { r2a2CapKernel with factory := { r2a2CapWireFactory with envelope := fun _ => ⟨0, 0⟩ } }

def duplicateFanInKernel : R2A2CapKernelFn :=
  { r2a2CapKernel with
    factory :=
      { r2a2CapWireFactory with
        init := fun w seed =>
          AgentState.initial w
            { Config.forWire w with
              fanInIndices := List.replicate 64 (List.replicate 16 0) } seed } }

theorem r2a2CapView_refutes_lobotomizedStub :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView lobotomizedStubKernel) := by
  refine r2a2CapView_refutes_of_not_valid lobotomizedStubKernel ?_
  intro hVal
  have hSz := hVal.initSizes.2.2.2.1
  change (0 : Nat) = 64 * (16 / 2) at hSz
  exact absurd hSz (by decide)

theorem r2a2CapView_refutes_noOpFactory :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView noOpFactoryKernel) := by
  refine r2a2CapView_refutes_of_not_valid noOpFactoryKernel ?_
  intro hVal
  exact hVal.twoStepLearns rfl

theorem r2a2CapView_refutes_mismatchedFactory :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView mismatchedFactoryKernel) := by
  refine r2a2CapView_refutes_of_not_valid mismatchedFactoryKernel ?_
  intro hVal
  have hEq : fakeMinimalFactory = r2a2CapWireFactory :=
    hVal.factoryCoupled.trans r2a2CapWireFactory_eq_mk.symm
  have hObs := congrArg (fun f : PolyWireFactory WireState =>
    (f.step probeWire (r2a2CapWireInit probeWire 0) probePercept0).2.prev.map (·.obs.size)) hEq
  have hLhs : (fakeMinimalFactory.step probeWire (r2a2CapWireInit probeWire 0)
      probePercept0).2.prev.map (·.obs.size) = some 0 := rfl
  have hRhs : (r2a2CapWireFactory.step probeWire (r2a2CapWireInit probeWire 0)
      probePercept0).2.prev.map (·.obs.size) = some 64 := by
    rw [r2a2CapWireFactory_step_eq]
    have hSz := r2a2CapStep_prev_obs_size probeWire (r2a2CapWireInit probeWire 0) probePercept0
    have hCfg0 : (r2a2CapWireInit probeWire 0).cfg = Config.forWire probeWire := by
      rw [r2a2CapWireInit_eq, AgentState.initial_cfg]
    rw [hCfg0] at hSz
    exact hSz
  rw [hLhs, hRhs] at hObs
  exact absurd (Option.some.inj hObs) (by decide)

theorem r2a2CapView_refutes_nanPass :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView nanPassKernel) := by
  refine r2a2CapView_refutes_of_not_valid nanPassKernel ?_
  intro hVal
  have hAd := hVal.admitWordExact 0x7fc00000
  change (0x7fc00000 : UInt32) =
    if Acorn.R2A2Cap.isFiniteBits32 0x7fc00000 then 0x7fc00000 else 0 at hAd
  exact absurd hAd (by decide)

theorem r2a2CapView_refutes_uncappedBeta :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView uncappedBetaKernel) := by
  refine r2a2CapView_refutes_of_not_valid uncappedBetaKernel ?_
  intro hVal
  have hCap := (hVal.betaBounds .linear Binary32.zero Binary32.zero).2.2.2.2.2
  have hCfg : (uncappedBetaKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hStep : uncappedBetaKernel.ops.stepSize = stepSize32 := by
    change defaultR2A2CapOps.stepSize = stepSize32
    rw [← r2a2CapKernel_fields.2.2.1]
    exact r2a2CapKernel_fields.2.2.2.2.2.1
  have hUpd : uncappedBetaKernel.ops.updateBeta (Config.forWire probeWire) .linear
      Binary32.zero Binary32.zero = Binary32.zero := by
    change admit32 ((admit32 Binary32.zero).add (admit32 Binary32.zero)) = Binary32.zero
    decide
  rw [hCfg, hStep, hUpd, forWire_etaOf_linear, defaultEtaLin_val] at hCap
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  have hExp := PortableExpError.exp_error Binary32.zero hZFin
    (key_le_expMax_of_nonpos hZFin (by rw [hZVal]))
  have hStepEq : stepSize32 Binary32.zero = Portable.exp Binary32.zero := by
    unfold stepSize32
    rw [admit32_of_finite .zero hZFin, admit32_of_finite _ hExp.1]
  rw [hStepEq] at hCap
  have hErr := hExp.2.1
  rw [hZVal, Rat.cast_zero, Real.exp_zero] at hErr
  have hUlp1 : ulp Format.binary32 (1 : ℝ) ≤ (2 : ℝ) ^ (-23 : Int) :=
    ulp32_le_m23 (show |(1 : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by norm_num)
  have hLo := (abs_le.mp (hErr.trans (mul_le_mul_of_nonneg_left hUlp1
    (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).1
  have hSmall : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 2 := by norm_num
  have hCapR :
      (numerical32 (Portable.exp Binary32.zero) : ℝ) ≤ 5033165 / 33554432 + 1 / 1000000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCap; push_cast at h; exact h
  linarith only [hLo, hSmall, hCapR]

theorem r2a2CapView_refutes_frozenBeta :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView frozenBetaKernel) := by
  refine r2a2CapView_refutes_of_not_valid frozenBetaKernel ?_
  intro hVal
  have hCfg : (frozenBetaKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hEx := (hVal.updateBetaExact .linear ⟨0xc0a00000⟩ ⟨0x3f000000⟩).2.2.2.2
  rw [hCfg] at hEx
  have hRaw : (admit32 (⟨0xc0a00000⟩ : Binary32)).add (admit32 ⟨0x3f000000⟩) = ⟨0xc0900000⟩ := by
    decide
  have hM45Fin : (⟨0xc0900000⟩ : Binary32).Finite := by decide
  have hM45 : numerical32 (⟨0xc0900000⟩ : Binary32) = -9 / 2 := by
    change (-1 : ℚ) * 9437184 * (2 : ℚ) ^ (-21 : Int) = -9 / 2; norm_num
  have hEq := hEx (by rw [hRaw]; exact hM45Fin)
    (by
      rw [hRaw, hM45, forWire_betaMin, defaultBetaMin_val]; norm_num)
    (by
      rw [hRaw, hM45, forWire_betaMaxOf_linear]
      linarith only [etaLin_ln_spec.2.2.1])
  rw [hRaw] at hEq
  change (⟨0xc0a00000⟩ : Binary32) = ⟨0xc0900000⟩ at hEq
  exact absurd hEq (by decide)

theorem r2a2CapView_refutes_constStepSize :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView constStepSizeKernel) := by
  refine r2a2CapView_refutes_of_not_valid constStepSizeKernel ?_
  intro hVal
  have hCfg : (constStepSizeKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hx5Val : numerical32 (⟨0xc0a00000⟩ : Binary32) = -5 := by
    change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-21 : Int) = -5; norm_num
  have hx4Val : numerical32 (⟨0xc0800000⟩ : Binary32) = -4 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
  have h5 := hVal.stepSizeExpError .linear ⟨0xc0a00000⟩ (by decide)
    (by rw [hCfg, forWire_betaMin, defaultBetaMin_val, hx5Val]; norm_num)
    (by
      rw [hCfg, forWire_betaMaxOf_linear, hx5Val]
      linarith only [etaLin_ln_spec.2.2.1])
  have h4 := hVal.stepSizeExpError .linear ⟨0xc0800000⟩ (by decide)
    (by rw [hCfg, forWire_betaMin, defaultBetaMin_val, hx4Val]; norm_num)
    (by
      rw [hCfg, forWire_betaMaxOf_linear, hx4Val]
      linarith only [etaLin_ln_spec.2.2.1])
  have hLt := exp_error_m5_lt_m4 _ _ h5.2.2 h4.2.2
  change numerical32 (⟨0x3c23d70a⟩ : Binary32) < numerical32 (⟨0x3c23d70a⟩ : Binary32) at hLt
  exact lt_irrefl _ hLt

theorem r2a2CapView_refutes_meanUtil :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView meanUtilKernel) := by
  refine r2a2CapView_refutes_of_not_valid meanUtilKernel ?_
  intro hVal
  have hZero := (hVal.utilProps Binary32.zero Binary32.one).2.2 (Or.inr (Or.inl (by decide)))
  have hOne : clampNonneg32 Binary32.one = Binary32.one := by decide
  change numerical32 (clampNonneg32 Binary32.one) = 0 at hZero
  rw [hOne] at hZero
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  rw [hOneVal] at hZero
  norm_num at hZero

theorem r2a2CapView_refutes_thresholdGt :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView thresholdGtKernel) := by
  refine r2a2CapView_refutes_of_not_valid thresholdGtKernel ?_
  intro hVal
  let q : GtQuery32 :=
    { age := 400
      meanAlpha := Binary32.zero
      medAlpha := Binary32.zero
      rankUtil := Binary32.one
      medUtil := Binary32.zero
      accrualReady := true }
  have hCfg : (thresholdGtKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hGt := hVal.gtEligibleIff q
    (by decide) (by decide) (by decide) (by decide)
    (by
      rw [hCfg]
      exact (mul32_zero_right defaultConfFactor (by decide)).1)
  have hT :
      thresholdGtKernel.ops.gtEligible
        (thresholdGtKernel.factory.init probeWire 0).cfg q = true := by
    rw [hCfg]
    dsimp only [thresholdGtKernel, mkKernel, Config.forWire, q]
    decide
  have hRuLe := (hGt.mp hT).2.2.2
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hZeroVal : numerical32 Binary32.zero = 0 := by decide
  change numerical32 Binary32.one ≤ numerical32 Binary32.zero at hRuLe
  rw [hOneVal, hZeroVal] at hRuLe
  norm_num at hRuLe

theorem r2a2CapView_refutes_frozenGt :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView frozenGtKernel) := by
  refine r2a2CapView_refutes_of_not_valid frozenGtKernel ?_
  intro hVal
  let q : GtQuery32 :=
    { age := 400
      meanAlpha := Binary32.zero
      medAlpha := Binary32.zero
      rankUtil := Binary32.zero
      medUtil := Binary32.zero
      accrualReady := true }
  have hCfg : (frozenGtKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hGt := hVal.gtEligibleIff q
    (by decide) (by decide) (by decide) (by decide)
    (by
      rw [hCfg]
      exact (mul32_zero_right defaultConfFactor (by decide)).1)
  have hRhs : q.accrualReady = true ∧
      (frozenGtKernel.factory.init probeWire 0).cfg.maturity ≤ q.age ∧
      numerical32 q.meanAlpha ≤
        numerical32 ((frozenGtKernel.factory.init probeWire 0).cfg.confFactor.mul q.medAlpha) ∧
      numerical32 q.rankUtil ≤ numerical32 q.medUtil := by
    rw [hCfg]
    refine ⟨rfl, by decide, ?_, le_rfl⟩
    change numerical32 Binary32.zero ≤ numerical32 (defaultConfFactor.mul Binary32.zero)
    rw [(mul32_zero_right defaultConfFactor (by decide)).2]
    decide
  have hF := hGt.mpr hRhs
  exact Bool.false_ne_true hF

theorem r2a2CapView_refutes_badBiasTransfer :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView badBiasTransferKernel) := by
  refine r2a2CapView_refutes_of_not_valid badBiasTransferKernel ?_
  intro hVal
  have hCfg : (badBiasTransferKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hEx := (hVal.biasTransferExact Binary32.one Binary32.zero Binary32.zero).2.2.2.2.2
  rw [hCfg] at hEx
  have hRaw :
      (admit32 Binary32.one).add ((admit32 Binary32.zero).mul (admit32 Binary32.zero)) =
        Binary32.one := by
    decide
  have hOneFin : Binary32.one.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hEq := hEx (by rw [hRaw]; exact hOneFin)
    (by
      rw [hRaw, hOneVal]
      change -numerical32 defaultWeightBound ≤ 1
      rw [defaultWeightBound_val]; norm_num)
    (by
      rw [hRaw, hOneVal]
      change 1 ≤ numerical32 defaultWeightBound
      rw [defaultWeightBound_val]; norm_num)
  rw [hRaw] at hEq
  change Binary32.zero = Binary32.one at hEq
  exact absurd hEq (by decide)

theorem r2a2CapView_refutes_badTieWindow :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView badTieWindowKernel) := by
  refine r2a2CapView_refutes_of_not_valid badTieWindowKernel ?_
  intro hVal
  have hCfg : (badTieWindowKernel.factory.init probeWire 0).cfg = Config.forWire probeWire :=
    mkR2A2CapFactory_init_cfg _ probeWire 0
  have hTie := hVal.selectTieIff ⟨0xff7fffff⟩ ⟨0x7f7fffff⟩
    (by decide) (by decide)
  have hTrue : badTieWindowKernel.ops.selectTie
      (badTieWindowKernel.factory.init probeWire 0).cfg
      ⟨0xff7fffff⟩ ⟨0x7f7fffff⟩ = true := by
    rw [hCfg]
    dsimp only [badTieWindowKernel, mkKernel, Config.forWire]
    decide
  have hFinDiff := (hTie.mp hTrue).1
  have hNotFin : ¬ ((⟨0x7f7fffff⟩ : Binary32).sub ⟨0xff7fffff⟩).Finite := by decide
  exact hNotFin hFinDiff

theorem r2a2CapView_refutes_zeroWork :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView zeroWorkEnvelopeKernel) := by
  refine r2a2CapView_refutes_of_not_valid zeroWorkEnvelopeKernel ?_
  intro hVal
  have hW := hVal.workPos probeWire
  change 0 < (0 : UInt64).toNat at hW
  exact Nat.lt_irrefl 0 hW

theorem r2a2CapView_refutes_dupFanIn :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView duplicateFanInKernel) := by
  intro h
  have hMem := (r2a2Cap_meets.mp h).1.1.2.2.2.2.2.2.2.2 (List.replicate 16 0)
  have hCfg : (duplicateFanInKernel.factory.init probeWire 0).cfg =
      { Config.forWire probeWire with fanInIndices := List.replicate 64 (List.replicate 16 0) } :=
    AgentState.initial_cfg probeWire _ 0
  simp only [r2a2CapView, hCfg] at hMem
  have hNodup := (hMem (by decide)).2.1
  exact absurd hNodup (by decide)

end AcornVerif.Intent.R2A2CapImplementation
