module

public import AcornPrimitives.R2A2Cap
public import AcornVerif.Intent.Decisions
public import AcornContractsVerif.CurrentArithmetic
public import AcornContractsVerif.CurrentOrder
import AcornContractsVerif.CurrentRounding
import AcornVerif.CurrentBackupBounds
import AcornVerif.PortableActivationError
import AcornVerif.PortableExpError
import AcornVerif.PortableLnError

@[expose] public section

namespace AcornVerif.Intent.R2A2CapImplementation

open LeanIntent Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.Intent.R2A2Cap AcornVerif.Intent.Decisions
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableLnError AcornVerif.PortableActivationError
open Float.Model (Format)

abbrev R2A2CapKernelFn : Type :=
  Acorn.R2A2Cap.R2A2CapKernel

def probeWire : WireInterface where
  iface :=
    { maxActions := ⟨2, by decide⟩
      maxTokens := 4
      maxScalars := 2
      signalCount := 0 }
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

def rewardProbePercept (b : UInt32) : PolyPercept probeWire.iface where
  obs :=
    { tokens := []
      tokensBounded := by decide
      scalars := Vector.replicate 2 (Bounded32.project Acorn.Poly.unitSigned Binary32.zero)
      scalarMask := Vector.replicate 2 false }
  available := ActionMask.all probeWire.iface.maxActions
  reward := ⟨b⟩
  signals := #v[]

def probePercept0 : PolyPercept probeWire.iface := rewardProbePercept 0
def probePercept1 : PolyPercept probeWire.iface := rewardProbePercept 0x3f800000

def ratExpDenom (x : Rat) : Rat :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 300

def ratExp (β : Rat) : Rat :=
  if β ≤ 0 then 1 / ratExpDenom (-β) else 1 + β

def toExecBlock : AcornVerif.Intent.R2A2Cap.Block → Acorn.R2A2Cap.Block
  | .linear => .linear
  | .nonlinear => .nonlinear
  | .bias => .bias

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
  sparseUnitResponsive :
    0 < numerical32 (k.ops.sparseUnit .tanhGlu Binary32.one .zero) ∧
      0 < numerical32 (k.ops.sparseUnit .bilinear Binary32.one Binary32.one)
  betaBounds : ∀ b β dβ,
    let c := (k.factory.init probeWire 0).cfg
    (k.ops.updateBeta c b β dβ).Finite ∧
      numerical32 c.betaMin ≤ numerical32 (k.ops.updateBeta c b β dβ) ∧
      numerical32 (k.ops.updateBeta c b β dβ) ≤ numerical32 (c.betaMaxOf b) ∧
      (k.ops.stepSize (k.ops.updateBeta c b β dβ)).Finite ∧
      0 < numerical32 (k.ops.stepSize (k.ops.updateBeta c b β dβ)) ∧
      numerical32 (k.ops.stepSize (k.ops.updateBeta c b β dβ)) ≤
        numerical32 (c.etaOf b) + 1 / 1000000
  betaNonFrozenAndStepMono : ∀ b,
    let c := (k.factory.init probeWire 0).cfg
    numerical32 (⟨0xc0a00000⟩ : Binary32) <
        numerical32 (k.ops.updateBeta c b ⟨0xc0a00000⟩ ⟨0x3f000000⟩) ∧
      k.ops.updateBeta c b (c.betaMaxOf b) ⟨0x41200000⟩ = c.betaMaxOf b ∧
      k.ops.updateBeta c b c.betaMin ⟨0xbf800000⟩ = c.betaMin ∧
      numerical32 (k.ops.stepSize ⟨0xc0a00000⟩) < numerical32 (k.ops.stepSize ⟨0xc0800000⟩)
  utilProps : ∀ σ ws,
    (k.ops.perturbationUtil σ ws).Finite ∧
      0 ≤ numerical32 (k.ops.perturbationUtil σ ws) ∧
      numerical32 (k.ops.perturbationUtil .zero ws) = 0 ∧
      numerical32 (k.ops.perturbationUtil σ .zero) = 0
  utilMono :
    0 < numerical32 (k.ops.perturbationUtil Binary32.one Binary32.one) ∧
      numerical32 (k.ops.perturbationUtil Binary32.one Binary32.one) <
        numerical32 (k.ops.perturbationUtil ⟨0x40000000⟩ Binary32.one) ∧
      numerical32 (k.ops.perturbationUtil Binary32.one Binary32.one) <
        numerical32 (k.ops.perturbationUtil Binary32.one ⟨0x40000000⟩)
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
  biasTransferWitness :
    let c := (k.factory.init probeWire 0).cfg
    numerical32 (k.ops.biasTransfer c Binary32.one ⟨0x40000000⟩ ⟨0x40400000⟩) = 7 ∧
      numerical32 (k.ops.biasTransfer c c.weightBound Binary32.one Binary32.one) =
        numerical32 c.weightBound ∧
      numerical32 (k.ops.biasTransfer c c.weightBound.negate ⟨0xbf800000⟩ Binary32.one) =
        -(numerical32 c.weightBound)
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

private theorem ratExpDenom_ge_one {x : Rat} (hx : 0 ≤ x) : 1 ≤ ratExpDenom x := by
  unfold ratExpDenom
  have h2 : (0 : Rat) ≤ x ^ 2 := sq_nonneg x
  have h3 : (0 : Rat) ≤ x ^ 3 := pow_nonneg hx 3
  have h4 : (0 : Rat) ≤ x ^ 4 := pow_nonneg hx 4
  have h5 : (0 : Rat) ≤ x ^ 5 := pow_nonneg hx 5
  have h6 : (0 : Rat) ≤ x ^ 6 := pow_nonneg hx 6
  linarith

private theorem ratExpDenom_strictMono {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ratExpDenom a < ratExpDenom b := by
  unfold ratExpDenom
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha (le_of_lt hab) 2
  have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha (le_of_lt hab) 3
  have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha (le_of_lt hab) 4
  have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha (le_of_lt hab) 5
  have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha (le_of_lt hab) 6
  linarith

theorem ratExp_pos (β : Rat) : 0 < ratExp β := by
  unfold ratExp
  by_cases h : β ≤ 0
  · rw [ite_eq_left h]
    have hd : (0 : Rat) < ratExpDenom (-β) := by
      have := ratExpDenom_ge_one (x := -β) (by linarith)
      linarith
    exact div_pos one_pos hd
  · rw [ite_eq_right h]; linarith

theorem ratExp_strictMono {β₁ β₂ : Rat} (h : β₁ < β₂) : ratExp β₁ < ratExp β₂ := by
  unfold ratExp
  by_cases h2 : β₂ ≤ 0
  · have h1 : β₁ ≤ 0 := le_trans (le_of_lt h) h2
    rw [ite_eq_left h1, ite_eq_left h2]
    have hd2 : (0 : Rat) < ratExpDenom (-β₂) := by
      have := ratExpDenom_ge_one (x := -β₂) (by linarith)
      linarith
    have hlt : ratExpDenom (-β₂) < ratExpDenom (-β₁) :=
      ratExpDenom_strictMono (by linarith) (by linarith)
    exact one_div_lt_one_div_of_lt hd2 hlt
  · by_cases h1 : β₁ ≤ 0
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hd1 : (1 : Rat) ≤ ratExpDenom (-β₁) := ratExpDenom_ge_one (by linarith)
      have hle1 : (1 : Rat) / ratExpDenom (-β₁) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hd1
      linarith
    · rw [ite_eq_right h1, ite_eq_right h2]; linarith

theorem ratExp_zero : ratExp 0 = 1 := by
  unfold ratExp ratExpDenom; norm_num

private theorem exp_le_ratExpDenom_real {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    Real.exp x + x ^ 6 / 1800 ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 300 := by
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hdiv : ‖(x : ℂ)‖ / ((6 : Nat).succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm]; norm_num; linarith
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := 6) hdiv
  have hreal : |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| ≤
      x ^ 6 / ((6 : Nat).factorial : ℝ) * 2 := by
    have hcast :
        (Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) : ℂ) =
          Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 6, (x : ℂ) ^ m / (m.factorial : ℂ) := by
      push_cast; rfl
    have h1 :
        ‖((Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)‖ =
          |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, Complex.ofReal_sub, hcast, hnorm] at *
    exact hb
  have hsum :
      (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hreal
  have hfac : ((6 : Nat).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at hreal
  have hup := (abs_sub_le_iff.mp hreal).1
  linarith

private theorem exp_ln_eta_core (e : Binary32) (heFin : e.Finite)
    (hLo : (1 / 16 : ℚ) ≤ numerical32 e) (hHi : numerical32 e ≤ 1 / 4) :
    (Portable.ln e).Finite ∧
      (Portable.exp (Portable.ln e)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln e) ∧
      numerical32 (Portable.ln e) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln e)) - numerical32 e| ≤ 1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln e)) ≤ numerical32 e := by
  have hePos : (0 : ℚ) < numerical32 e := lt_of_lt_of_le (by norm_num) hLo
  have hePosR : (0 : ℝ) < (numerical32 e : ℝ) := Rat.cast_pos.mpr hePos
  have hLoR : (1 / 16 : ℝ) ≤ (numerical32 e : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hLo; push_cast at h; exact h
  have hHiR : (numerical32 e : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hHi; push_cast at h; exact h
  have hLog2 := PortableExpError.log2_bounds
  have hLogLo : (-2773 / 1000 : ℝ) < Real.log (numerical32 e : ℝ) := by
    have h1 : Real.log ((1 / 16 : ℝ)) ≤ Real.log (numerical32 e : ℝ) :=
      Real.log_le_log (by norm_num) hLoR
    have h2 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    linarith [hLog2.2]
  have hLogHi : Real.log (numerical32 e : ℝ) < -1386 / 1000 := by
    have h1 : Real.log (numerical32 e : ℝ) ≤ Real.log (1 / 4 : ℝ) :=
      Real.log_le_log hePosR hHiR
    have h2 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    linarith [hLog2.1]
  have hLn := PortableLnError.ln_error e heFin hePos
  have hLogAbs : |Real.log (numerical32 e : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have hUlpLn : ulp Format.binary32 (Real.log (numerical32 e : ℝ)) ≤ (2 : ℝ) ^ (-21 : Int) := by
    have h1 := ulp_mono Format.binary32 (abs_nonneg _) hLogAbs
    rw [ulp_abs, ulp_zpow] at h1
    have hT : Format.binary32.targetExponent ((2 : Int) + 1) = (-21 : Int) := by decide
    rwa [hT] at h1
  let δ : ℝ := (numerical32 (Portable.ln e) : ℝ) - Real.log (numerical32 e : ℝ)
  have hδAbs : |δ| ≤ 1 / 2097152 := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hU := ulp_pos Format.binary32 (Real.log (numerical32 e : ℝ))
    have h21 : (2 : ℝ) ^ (-21 : Int) = 1 / 2097152 := by norm_num
    exact hLn.2.1.trans ((mul_le_mul_of_nonneg_right hC hU.le).trans (by
      rw [← h21]; simpa using hUlpLn))
  have hLnLoR : (-278 / 100 : ℝ) < (numerical32 (Portable.ln e) : ℝ) := by
    have h1 := (abs_le.mp hδAbs).1
    dsimp only [δ] at h1; linarith
  have hLnHiR : (numerical32 (Portable.ln e) : ℝ) < -138 / 100 := by
    have h1 := (abs_le.mp hδAbs).2
    dsimp only [δ] at h1; linarith
  have hLnLoQ : (-4 : ℚ) ≤ numerical32 (Portable.ln e) := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith
  have hLnHiQ : numerical32 (Portable.ln e) ≤ -1 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith
  have hBelowOvf : (Portable.ln e).key ≤ 0x42b17217 := by
    have hBoundFin : (⟨0x42b17217⟩ : Binary32).Finite := by decide
    have hBoundVal : (0 : ℚ) ≤ numerical32 ⟨0x42b17217⟩ := by
      change (0 : ℚ) ≤ (1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int); norm_num
    exact (numerical32_order (Portable.ln e) ⟨0x42b17217⟩ hLn.1 hBoundFin).mp (by linarith)
  have hExp := PortableExpError.exp_error (Portable.ln e) hLn.1 hBelowOvf
  have hExpSplit :
      Real.exp (numerical32 (Portable.ln e) : ℝ) = (numerical32 e : ℝ) * Real.exp δ := by
    have hAdd : (numerical32 (Portable.ln e) : ℝ) = Real.log (numerical32 e : ℝ) + δ := by
      dsimp only [δ]; ring
    rw [hAdd, Real.exp_add, Real.exp_log hePosR]
  have hExpδ : |Real.exp δ - 1| ≤ 2 * |δ| :=
    Real.abs_exp_sub_one_le (hδAbs.trans (by norm_num))
  have hExpRealDiff :
      |Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ)| ≤ 1 / 4194304 := by
    rw [hExpSplit,
      show (numerical32 e : ℝ) * Real.exp δ - (numerical32 e : ℝ) =
        (numerical32 e : ℝ) * (Real.exp δ - 1) by ring,
      abs_mul, abs_of_pos hePosR]
    have h1 := mul_le_mul hHiR (hExpδ.trans (mul_le_mul_of_nonneg_left hδAbs (by norm_num)))
      (abs_nonneg _) (by norm_num)
    exact h1.trans (by norm_num)
  have hExpAbs : |Real.exp (numerical32 (Portable.ln e) : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) := by
    rw [abs_of_pos (Real.exp_pos _)]
    have h2 := (abs_le.mp hExpRealDiff).2
    have hHalf : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by norm_num
    rw [hHalf]; linarith
  have hUlpExp : ulp Format.binary32 (Real.exp (numerical32 (Portable.ln e) : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) := by
    have h1 := ulp_mono Format.binary32 (abs_nonneg _) hExpAbs
    rw [ulp_abs, ulp_zpow] at h1
    have hT : Format.binary32.targetExponent ((-1 : Int) + 1) = (-24 : Int) := by decide
    rwa [hT] at h1
  have hExpErr :
      |(numerical32 (Portable.exp (Portable.ln e)) : ℝ) -
        Real.exp (numerical32 (Portable.ln e) : ℝ)| ≤ 1 / 16777216 := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hU := ulp_pos Format.binary32 (Real.exp (numerical32 (Portable.ln e) : ℝ))
    have h24 : (2 : ℝ) ^ (-24 : Int) = 1 / 16777216 := by norm_num
    exact hExp.2.1.trans ((mul_le_mul_of_nonneg_right hC hU.le).trans (by
      rw [← h24]; simpa using hUlpExp))
  have hTot : |numerical32 (Portable.exp (Portable.ln e)) - numerical32 e| ≤ 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hTri := abs_add_le
      ((numerical32 (Portable.exp (Portable.ln e)) : ℝ) -
        Real.exp (numerical32 (Portable.ln e) : ℝ))
      (Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ))
    rw [sub_add_sub_cancel] at hTri
    exact hTri.trans ((add_le_add hExpErr hExpRealDiff).trans (by norm_num))
  have hRatLe : ratExp (numerical32 (Portable.ln e)) ≤ numerical32 e := by
    have hLe0 : numerical32 (Portable.ln e) ≤ 0 := by linarith
    unfold ratExp
    rw [ite_eq_left hLe0]
    let x : Rat := -numerical32 (Portable.ln e)
    have hxLo : (138 / 100 : ℝ) < (x : ℝ) := by
      dsimp only [x]; push_cast; linarith
    have hxHi : (x : ℝ) < 278 / 100 := by
      dsimp only [x]; push_cast; linarith
    have hDenomReal := exp_le_ratExpDenom_real (x := (x : ℝ)) (by linarith) (by linarith)
    have hExpNeg : Real.exp (x : ℝ) = (numerical32 e : ℝ)⁻¹ * Real.exp (-δ) := by
      have hEq : (x : ℝ) = -Real.log (numerical32 e : ℝ) + (-δ) := by
        dsimp only [x, δ]; push_cast; ring
      rw [hEq, Real.exp_add, Real.exp_neg, Real.exp_log hePosR]
    have hExpNegδ : 1 - 1 / 1048576 ≤ Real.exp (-δ) := by
      have h1 := Real.add_one_le_exp (-δ)
      have h2 := (abs_le.mp hδAbs).2
      linarith
    have hInvLe : (numerical32 e : ℝ)⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ hePosR (by norm_num : (0 : ℝ) < 16)]
      linarith
    have hExpNegLo : (numerical32 e : ℝ)⁻¹ - 16 / 1048576 ≤ Real.exp (x : ℝ) := by
      rw [hExpNeg]
      have hMul := mul_le_mul_of_nonneg_left hExpNegδ (inv_nonneg.mpr hePosR.le)
      nlinarith
    have hx6Lo : (6 : ℝ) ≤ (x : ℝ) ^ 6 := by
      have hPow : ((138 / 100 : ℝ)) ^ 6 ≤ (x : ℝ) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt hxLo) 6
      have hNum : (6 : ℝ) ≤ (138 / 100 : ℝ) ^ 6 := by norm_num
      exact hNum.trans hPow
    have hDenGt : (numerical32 e : ℝ)⁻¹ ≤ (ratExpDenom x : ℝ) := by
      have hCast : (ratExpDenom x : ℝ) =
          1 + (x : ℝ) + (x : ℝ) ^ 2 / 2 + (x : ℝ) ^ 3 / 6 + (x : ℝ) ^ 4 / 24 +
            (x : ℝ) ^ 5 / 120 + (x : ℝ) ^ 6 / 300 := by
        unfold ratExpDenom; push_cast; rfl
      rw [hCast]
      linarith
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hdPos : (0 : ℝ) < (ratExpDenom x : ℝ) := by
      have := ratExpDenom_ge_one (x := x) (by dsimp only [x]; linarith)
      have h1 : (1 : ℝ) ≤ (ratExpDenom x : ℝ) := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ hdPos]
    have hMul := mul_le_mul_of_nonneg_left hDenGt hePosR.le
    rw [mul_inv_cancel₀ (ne_of_gt hePosR)] at hMul
    linarith
  exact ⟨hLn.1, hExp.1, hLnLoQ, hLnHiQ, hTot, hRatLe⟩

theorem isFiniteBits32_iff_finite (x : Binary32) :
    Acorn.R2A2Cap.isFiniteBits32 x.bits = true ↔ x.Finite := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
    have hShift : (23 : UInt32).toNat % 32 = 23 := by decide
    change (x.bits.toNat >>> 23) &&& 255 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hmodDiv : (x.bits.toNat % 2 ^ 31) / 2 ^ 23 = (x.bits.toNat / 2 ^ 23) % 256 := by
    omega
  unfold Acorn.R2A2Cap.isFiniteBits32 Binary32.Finite
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, hmag]
  change (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 ↔ x.bits.toNat % 2 ^ 31 < 0x7f800000
  omega

theorem isFiniteBits32_eq_spec (b : UInt32) :
    Acorn.R2A2Cap.isFiniteBits32 b = AcornVerif.Intent.R2A2Cap.isFiniteBits32 b := rfl

theorem admit32_finite (x : Binary32) : (admit32 x).Finite := by
  unfold admit32 Acorn.R2A2Cap.admitWord32
  by_cases h : Acorn.R2A2Cap.isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    exact (isFiniteBits32_iff_finite x).mp h
  · rw [ite_eq_right h]
    decide

theorem admit32_of_finite (x : Binary32) (hx : x.Finite) : admit32 x = x := by
  unfold admit32 Acorn.R2A2Cap.admitWord32
  have h : Acorn.R2A2Cap.isFiniteBits32 x.bits = true := (isFiniteBits32_iff_finite x).mpr hx
  rw [ite_eq_left h]

theorem admit32_of_not_finite (x : Binary32) (hx : ¬ x.Finite) : admit32 x = .zero := by
  unfold admit32 Acorn.R2A2Cap.admitWord32
  have h : Acorn.R2A2Cap.isFiniteBits32 x.bits = false :=
    Bool.eq_false_iff.mpr fun ht => hx ((isFiniteBits32_iff_finite x).mp ht)
  rw [ite_eq_right (by rw [h]; decide)]
  rfl

theorem admitWord32_binary32_exact (x : Binary32) :
    (admit32 x).Finite ∧ (x.Finite → admit32 x = x) ∧ (¬ x.Finite → admit32 x = .zero) :=
  ⟨admit32_finite x, admit32_of_finite x, admit32_of_not_finite x⟩

theorem buildFanInIndices_valid (obsDim bankSize fanIn : Nat)
    (hObs : 0 < obsDim) (hLe : fanIn ≤ obsDim) (hCop : Nat.Coprime 5 obsDim) :
    (buildFanInIndices obsDim bankSize fanIn).length = bankSize ∧
      ∀ idxs ∈ buildFanInIndices obsDim bankSize fanIn,
        idxs.length = fanIn ∧ idxs.Nodup ∧ ∀ j ∈ idxs, j < obsDim := by
  refine ⟨by simp [buildFanInIndices], ?_⟩
  intro idxs hMem
  simp only [buildFanInIndices, List.mem_map, List.mem_range] at hMem
  rcases hMem with ⟨u, _, rfl⟩
  refine ⟨by simp [fanInRow], ?_, ?_⟩
  · unfold fanInRow
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro k1 hk1 k2 hk2 hEq
    simp only [List.mem_range] at hk1 hk2
    have hOrd : ∀ a b, a < obsDim → b < obsDim → a ≤ b →
        (u * 17 + a * 5) % obsDim = (u * 17 + b * 5) % obsDim → a = b := by
      intro a b ha hb hab hMod
      have hModEq : Nat.ModEq obsDim (u * 17 + a * 5) (u * 17 + b * 5) := hMod
      have hDvd : Dvd.dvd obsDim ((u * 17 + b * 5) - (u * 17 + a * 5)) :=
        (Nat.modEq_iff_dvd' (by omega)).mp hModEq
      have hDiff : (u * 17 + b * 5) - (u * 17 + a * 5) = 5 * (b - a) := by omega
      rw [hDiff] at hDvd
      have hDvdSub : Dvd.dvd obsDim (b - a) := hCop.symm.dvd_of_dvd_mul_left hDvd
      have hZero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hDvdSub (by omega)
      omega
    rcases le_total k1 k2 with hle | hle
    · exact hOrd k1 k2 (lt_of_lt_of_le hk1 hLe) (lt_of_lt_of_le hk2 hLe) hle hEq
    · exact (hOrd k2 k1 (lt_of_lt_of_le hk2 hLe) (lt_of_lt_of_le hk1 hLe) hle hEq.symm).symm
  · intro j hj
    simp only [fanInRow, List.mem_map, List.mem_range] at hj
    rcases hj with ⟨k, _, rfl⟩
    exact Nat.mod_lt _ hObs

private theorem defaultEtaLin_val : numerical32 defaultEtaLin = 5033165 / 33554432 := by
  change (1 : ℚ) * 10066330 * (2 : ℚ) ^ (-26 : Int) = 5033165 / 33554432; norm_num

private theorem defaultEtaNl_val : numerical32 defaultEtaNl = 5033165 / 33554432 :=
  defaultEtaLin_val

private theorem defaultEtaSparse_val : numerical32 defaultEtaSparse = 5033165 / 33554432 :=
  defaultEtaLin_val

private theorem defaultEtaBias_val : numerical32 defaultEtaBias = 5368709 / 67108864 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 5368709 / 67108864; norm_num

private theorem defaultBetaMin_val : numerical32 defaultBetaMin = -16 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num

private theorem defaultAlphaInitLin_val : numerical32 defaultAlphaInitLin = 1 / 512 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-32 : Int) = 1 / 512; norm_num

private theorem defaultAlphaInitNl_val : numerical32 defaultAlphaInitNl = 1 / 512 :=
  defaultAlphaInitLin_val

private theorem defaultAlphaInitBias_val : numerical32 defaultAlphaInitBias = 1 / 16 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num

private theorem defaultWeightBound_val : numerical32 defaultWeightBound = 512 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num

private theorem defaultConfFactor_val : numerical32 defaultConfFactor = 4404019 / 4194304 := by
  change (1 : ℚ) * 8808038 * (2 : ℚ) ^ (-23 : Int) = 4404019 / 4194304; norm_num

private theorem defaultTieWindow_val : numerical32 defaultTieWindow = 8796093 / 8796093022208 := by
  change (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) = 8796093 / 8796093022208; norm_num

private theorem etaLin_ln_spec :
    (Portable.ln defaultEtaLin).Finite ∧
      (Portable.exp (Portable.ln defaultEtaLin)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln defaultEtaLin) ∧
      numerical32 (Portable.ln defaultEtaLin) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln defaultEtaLin)) - numerical32 defaultEtaLin| ≤
        1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln defaultEtaLin)) ≤ numerical32 defaultEtaLin :=
  exp_ln_eta_core defaultEtaLin (by decide)
    (by rw [defaultEtaLin_val]; norm_num) (by rw [defaultEtaLin_val]; norm_num)

private theorem etaNl_ln_spec :
    (Portable.ln defaultEtaNl).Finite ∧
      (Portable.exp (Portable.ln defaultEtaNl)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln defaultEtaNl) ∧
      numerical32 (Portable.ln defaultEtaNl) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln defaultEtaNl)) - numerical32 defaultEtaNl| ≤
        1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln defaultEtaNl)) ≤ numerical32 defaultEtaNl :=
  etaLin_ln_spec

private theorem etaBias_ln_spec :
    (Portable.ln defaultEtaBias).Finite ∧
      (Portable.exp (Portable.ln defaultEtaBias)).Finite ∧
      (-4 : ℚ) ≤ numerical32 (Portable.ln defaultEtaBias) ∧
      numerical32 (Portable.ln defaultEtaBias) ≤ -1 ∧
      |numerical32 (Portable.exp (Portable.ln defaultEtaBias)) - numerical32 defaultEtaBias| ≤
        1 / 1000000 ∧
      ratExp (numerical32 (Portable.ln defaultEtaBias)) ≤ numerical32 defaultEtaBias :=
  exp_ln_eta_core defaultEtaBias (by decide)
    (by rw [defaultEtaBias_val]; norm_num) (by rw [defaultEtaBias_val]; norm_num)

theorem forWire_betaMax_eq_ln_eta (w : WireInterface) (b : Acorn.R2A2Cap.Block) :
    let cfg := Config.forWire w
    cfg.betaMaxOf b = Portable.ln (cfg.etaOf b) ∧
      (cfg.betaMaxOf b).Finite ∧
      (Portable.exp (cfg.betaMaxOf b)).Finite ∧
      |numerical32 (Portable.exp (cfg.betaMaxOf b)) - numerical32 (cfg.etaOf b)| ≤ 1 / 1000000 := by
  cases b with
  | linear =>
    simp only [Acorn.R2A2Cap.Config.betaMaxOf, Acorn.R2A2Cap.Config.etaOf, Config.forWire]
    exact ⟨trivial, etaLin_ln_spec.1, etaLin_ln_spec.2.1, etaLin_ln_spec.2.2.2.2.1⟩
  | nonlinear =>
    simp only [Acorn.R2A2Cap.Config.betaMaxOf, Acorn.R2A2Cap.Config.etaOf, Config.forWire]
    exact ⟨trivial, etaNl_ln_spec.1, etaNl_ln_spec.2.1, etaNl_ln_spec.2.2.2.2.1⟩
  | bias =>
    simp only [Acorn.R2A2Cap.Config.betaMaxOf, Acorn.R2A2Cap.Config.etaOf, Config.forWire]
    exact ⟨trivial, etaBias_ln_spec.1, etaBias_ln_spec.2.1, etaBias_ln_spec.2.2.2.2.1⟩

private theorem ulp32_le_of_ge_sub {x : ℝ} (hsub : (2 : ℝ) ^ (-126 : Int) ≤ x) :
    ulp Format.binary32 x ≤ x * (2 : ℝ) ^ (-23 : Int) := by
  have hxpos : 0 < x := lt_of_lt_of_le (zpow_pos zero_lt_two (-126)) hsub
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hbm : (-126 : Int) ≤ binade x := by
    have h1 := binade_mono (zpow_pos zero_lt_two (-126)) hsub
    rwa [binade_zpow] at h1
  have hcexp : cexp Format.binary32 x = binade x - 23 := by
    unfold cexp Format.targetExponent Format.binary32
    rw [ite_eq_right hxne]
    change max (binade x + 1 - 24) (-149) = binade x - 23
    omega
  have hbs := (binade_spec x hxne).1
  rw [abs_of_pos hxpos] at hbs
  unfold ulp
  rw [hcexp, sub_eq_add_neg, zpow_add₀ two_ne_zero]
  exact mul_le_mul_of_nonneg_right hbs (zpow_pos zero_lt_two (-23)).le

private theorem clamp32_bounds (lo hi x : Binary32) (hlo : lo.Finite) (hhi : hi.Finite)
    (hord : numerical32 lo ≤ numerical32 hi) :
    (clamp32 lo hi x).Finite ∧
      numerical32 lo ≤ numerical32 (clamp32 lo hi x) ∧
      numerical32 (clamp32 lo hi x) ≤ numerical32 hi := by
  have hordKey : lo.key ≤ hi.key := (numerical32_order lo hi hlo hhi).mp hord
  let iv : Interval32 := ⟨lo, hi, hlo, hhi, hordKey⟩
  have hEq : clamp32 lo hi x = iv.saturate x := by
    unfold clamp32 Interval32.saturate
    rw [Binary32.saturate_eq_less]
    dsimp only [iv]
    by_cases hn : x.isNaN = true
    · simp [hn]
    · have hnf : x.isNaN = false := Bool.eq_false_iff.mpr hn
      simp [hnf]
  rw [hEq]
  have hC := Interval32.saturate_contains iv x
  refine ⟨hC.1, (numerical32_order lo _ hlo hC.1).mpr hC.2.1,
    (numerical32_order _ hi hC.1 hhi).mpr hC.2.2⟩

theorem updateBeta32_and_stepSize32_bounds (w : WireInterface) (b : Acorn.R2A2Cap.Block)
    (β dβ : Binary32) :
    let cfg := Config.forWire w
    let β' := updateBeta32 cfg b β dβ
    β'.Finite ∧
      numerical32 cfg.betaMin ≤ numerical32 β' ∧
      numerical32 β' ≤ numerical32 (cfg.betaMaxOf b) ∧
      (stepSize32 β').Finite ∧
      0 < numerical32 (stepSize32 β') ∧
      numerical32 (stepSize32 β') ≤ numerical32 (cfg.etaOf b) + 1 / 1000000 := by
  intro cfg β'
  have hMinFin : cfg.betaMin.Finite := by
    change defaultBetaMin.Finite; decide
  have hMaxSpec := forWire_betaMax_eq_ln_eta w b
  have hMaxLoHi : (-4 : ℚ) ≤ numerical32 (cfg.betaMaxOf b) ∧
      numerical32 (cfg.betaMaxOf b) ≤ -1 := by
    cases b with
    | linear =>
      simp only [cfg, Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]
      exact ⟨etaLin_ln_spec.2.2.1, etaLin_ln_spec.2.2.2.1⟩
    | nonlinear =>
      simp only [cfg, Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]
      exact ⟨etaLin_ln_spec.2.2.1, etaLin_ln_spec.2.2.2.1⟩
    | bias =>
      simp only [cfg, Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]
      exact ⟨etaBias_ln_spec.2.2.1, etaBias_ln_spec.2.2.2.1⟩
  have hOrd : numerical32 cfg.betaMin ≤ numerical32 (cfg.betaMaxOf b) := by
    change numerical32 defaultBetaMin ≤ _
    rw [defaultBetaMin_val]; linarith
  have hCl := clamp32_bounds cfg.betaMin (cfg.betaMaxOf b)
    ((admit32 β).add (admit32 dβ)) hMinFin hMaxSpec.2.1 hOrd
  have hβ'Fin : β'.Finite := hCl.1
  have hβ'Lo : (-16 : ℚ) ≤ numerical32 β' := by
    have h1 := hCl.2.1
    change numerical32 defaultBetaMin ≤ numerical32 β' at h1
    rw [defaultBetaMin_val] at h1; exact h1
  have hβ'Hi : numerical32 β' ≤ numerical32 (cfg.betaMaxOf b) := hCl.2.2
  have hBelowOvf : β'.key ≤ 0x42b17217 := by
    have hBoundFin : (⟨0x42b17217⟩ : Binary32).Finite := by decide
    have hBoundVal : (0 : ℚ) ≤ numerical32 ⟨0x42b17217⟩ := by
      change (0 : ℚ) ≤ (1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int); norm_num
    exact (numerical32_order β' ⟨0x42b17217⟩ hβ'Fin hBoundFin).mp (by linarith)
  have hExp := PortableExpError.exp_error β' hβ'Fin hBelowOvf
  have hStepEq : stepSize32 β' = Portable.exp β' := by
    unfold stepSize32
    rw [admit32_of_finite β' hβ'Fin, admit32_of_finite (Portable.exp β') hExp.1]
  have hExpPos : (0 : ℚ) < numerical32 (Portable.exp β') := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    have hErr := hExp.2.1
    have hExpLb : (2 : ℝ) ^ (-24 : Int) ≤ Real.exp (numerical32 β' : ℝ) := by
      have hLog2 := PortableExpError.log2_bounds
      have h1 : (-24 : ℝ) * Real.log 2 ≤ (numerical32 β' : ℝ) := by
        have hLoR : (-16 : ℝ) ≤ (numerical32 β' : ℝ) := by
          have h := (Rat.cast_le (K := ℝ)).mpr hβ'Lo; push_cast at h; exact h
        linarith [hLog2.1]
      calc (2 : ℝ) ^ (-24 : Int)
          = Real.exp ((-24 : Int) * Real.log 2) := (PortableExpError.exp_zpow_log2 (-24)).symm
        _ ≤ Real.exp (numerical32 β' : ℝ) := Real.exp_le_exp.mpr (by simpa using h1)
    have hUlpBound :
        |(numerical32 (Portable.exp β') : ℝ) - Real.exp (numerical32 β' : ℝ)| ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
            (Real.exp (numerical32 β' : ℝ) * (2 : ℝ) ^ (-23 : Int)) := by
      have hSub : (2 : ℝ) ^ (-126 : Int) ≤ Real.exp (numerical32 β' : ℝ) :=
        le_trans (by norm_num) hExpLb
      have hU2 := ulp32_le_of_ge_sub hSub
      exact hErr.trans (mul_le_mul_of_nonneg_left hU2 (by norm_num))
    have hLo := (abs_le.mp hUlpBound).1
    have hSmall : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 2 := by norm_num
    have hPosE := Real.exp_pos (numerical32 β' : ℝ)
    nlinarith
  have hStepLe : numerical32 (Portable.exp β') ≤ numerical32 (cfg.etaOf b) + 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hExpMono : Real.exp (numerical32 β' : ℝ) ≤ Real.exp (numerical32 (cfg.betaMaxOf b) : ℝ) :=
      Real.exp_le_exp.mpr ((Rat.cast_le (K := ℝ)).mpr hβ'Hi)
    have hEtaLo : (1 / 16 : ℚ) ≤ numerical32 (cfg.etaOf b) := by
      cases b with
      | linear =>
        simp only [cfg, Acorn.R2A2Cap.Config.etaOf, Config.forWire, defaultEtaLin_val]; norm_num
      | nonlinear =>
        simp only [cfg, Acorn.R2A2Cap.Config.etaOf, Config.forWire, defaultEtaNl_val]; norm_num
      | bias =>
        simp only [cfg, Acorn.R2A2Cap.Config.etaOf, Config.forWire, defaultEtaBias_val]; norm_num
    have hEtaHi : numerical32 (cfg.etaOf b) ≤ 1 / 4 := by
      cases b with
      | linear =>
        simp only [cfg, Acorn.R2A2Cap.Config.etaOf, Config.forWire, defaultEtaLin_val]; norm_num
      | nonlinear =>
        simp only [cfg, Acorn.R2A2Cap.Config.etaOf, Config.forWire, defaultEtaNl_val]; norm_num
      | bias =>
        simp only [cfg, Acorn.R2A2Cap.Config.etaOf, Config.forWire, defaultEtaBias_val]; norm_num
    have hEtaFin : (cfg.etaOf b).Finite := by
      cases b with
      | linear => change defaultEtaLin.Finite; decide
      | nonlinear => change defaultEtaNl.Finite; decide
      | bias => change defaultEtaBias.Finite; decide
    have hLnEta := PortableLnError.ln_error (cfg.etaOf b) hEtaFin
      (lt_of_lt_of_le (by norm_num) hEtaLo)
    have hMaxEq : cfg.betaMaxOf b = Portable.ln (cfg.etaOf b) := hMaxSpec.1
    have hDiffMax :
        |Real.exp (numerical32 (cfg.betaMaxOf b) : ℝ) - (numerical32 (cfg.etaOf b) : ℝ)| ≤
          1 / 4194304 := by
      have hEtaPosR : (0 : ℝ) < (numerical32 (cfg.etaOf b) : ℝ) :=
        Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hEtaLo)
      have hLoR : (1 / 16 : ℝ) ≤ (numerical32 (cfg.etaOf b) : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hEtaLo; push_cast at h; exact h
      have hHiR : (numerical32 (cfg.etaOf b) : ℝ) ≤ 1 / 4 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hEtaHi; push_cast at h; exact h
      have hLog2 := PortableExpError.log2_bounds
      have hLogAbs : |Real.log (numerical32 (cfg.etaOf b) : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
        have h1 : Real.log (1 / 16 : ℝ) ≤ Real.log (numerical32 (cfg.etaOf b) : ℝ) :=
          Real.log_le_log (by norm_num) hLoR
        have h2 : Real.log (numerical32 (cfg.etaOf b) : ℝ) ≤ Real.log (1 / 4 : ℝ) :=
          Real.log_le_log hEtaPosR hHiR
        have hl16 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
          rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
          norm_num
        have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
          rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
          norm_num
        rw [abs_le]; constructor <;> norm_num <;> linarith [hLog2.1, hLog2.2]
      have hUlpLn : ulp Format.binary32 (Real.log (numerical32 (cfg.etaOf b) : ℝ)) ≤
          (2 : ℝ) ^ (-21 : Int) := by
        have hm := ulp_mono Format.binary32 (abs_nonneg _) hLogAbs
        rw [ulp_abs, ulp_zpow] at hm
        have hT : Format.binary32.targetExponent ((2 : Int) + 1) = (-21 : Int) := by decide
        rwa [hT] at hm
      let d := (numerical32 (Portable.ln (cfg.etaOf b)) : ℝ) -
        Real.log (numerical32 (cfg.etaOf b) : ℝ)
      have hd : |d| ≤ 1 / 2097152 := by
        have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
        have h21 : (2 : ℝ) ^ (-21 : Int) = 1 / 2097152 := by norm_num
        exact hLnEta.2.1.trans ((mul_le_mul_of_nonneg_right hC
          (ulp_pos Format.binary32 _).le).trans (by rw [← h21]; simpa using hUlpLn))
      have hSp : Real.exp (numerical32 (cfg.betaMaxOf b) : ℝ) =
          (numerical32 (cfg.etaOf b) : ℝ) * Real.exp d := by
        rw [hMaxEq]
        have hAdd : (numerical32 (Portable.ln (cfg.etaOf b)) : ℝ) =
            Real.log (numerical32 (cfg.etaOf b) : ℝ) + d := by dsimp only [d]; ring
        rw [hAdd, Real.exp_add, Real.exp_log hEtaPosR]
      rw [hSp,
        show (numerical32 (cfg.etaOf b) : ℝ) * Real.exp d - (numerical32 (cfg.etaOf b) : ℝ) =
          (numerical32 (cfg.etaOf b) : ℝ) * (Real.exp d - 1) by ring,
        abs_mul, abs_of_pos hEtaPosR]
      have hE := Real.abs_exp_sub_one_le (hd.trans (by norm_num))
      exact (mul_le_mul hHiR (hE.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hDiffMaxHi := (abs_le.mp hDiffMax).2
    have hHiR : (numerical32 (cfg.etaOf b) : ℝ) ≤ 1 / 4 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hEtaHi; push_cast at h; exact h
    have hExpBetaLeHalf : Real.exp (numerical32 β' : ℝ) ≤ (2 : ℝ) ^ (-1 : Int) := by
      have hHalf : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by norm_num
      rw [hHalf]; linarith
    have hUlpBeta :
        ulp Format.binary32 (Real.exp (numerical32 β' : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) := by
      have hm := ulp_mono Format.binary32 (abs_nonneg _)
        (show |Real.exp (numerical32 β' : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
          rw [abs_of_pos (Real.exp_pos _)]; exact hExpBetaLeHalf)
      rw [ulp_abs, ulp_zpow] at hm
      have hT : Format.binary32.targetExponent ((-1 : Int) + 1) = (-24 : Int) := by decide
      rwa [hT] at hm
    have hErrBeta : (numerical32 (Portable.exp β') : ℝ) - Real.exp (numerical32 β' : ℝ) ≤
        1 / 16777216 := by
      have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
      have h24 : (2 : ℝ) ^ (-24 : Int) = 1 / 16777216 := by norm_num
      have hB : |(numerical32 (Portable.exp β') : ℝ) - Real.exp (numerical32 β' : ℝ)| ≤
          1 / 16777216 :=
        hExp.2.1.trans ((mul_le_mul_of_nonneg_right hC
          (ulp_pos Format.binary32 _).le).trans (by rw [← h24]; simpa using hUlpBeta))
      exact (abs_le.mp hB).2
    linarith
  rw [hStepEq]
  exact ⟨hβ'Fin, hCl.2.1, hβ'Hi, hExp.1, hExpPos, hStepLe⟩

theorem stepSize32_strictMono_witness :
    numerical32 (stepSize32 ⟨0xc0a00000⟩) < numerical32 (stepSize32 ⟨0xc0800000⟩) := by
  have hx5Fin : (⟨0xc0a00000⟩ : Binary32).Finite := by decide
  have hx5Key : (⟨0xc0a00000⟩ : Binary32).key ≤ 0x42b17217 := by decide
  have hx5Val : numerical32 (⟨0xc0a00000⟩ : Binary32) = -5 := by
    change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-21 : Int) = -5; norm_num
  have hExp5 := PortableExpError.exp_error ⟨0xc0a00000⟩ hx5Fin hx5Key
  have hStep5Eq : stepSize32 ⟨0xc0a00000⟩ = Portable.exp ⟨0xc0a00000⟩ := by
    unfold stepSize32
    rw [admit32_of_finite _ hx5Fin, admit32_of_finite _ hExp5.1]
  have hx4Fin : (⟨0xc0800000⟩ : Binary32).Finite := by decide
  have hx4Key : (⟨0xc0800000⟩ : Binary32).key ≤ 0x42b17217 := by decide
  have hx4Val : numerical32 (⟨0xc0800000⟩ : Binary32) = -4 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
  have hExp4 := PortableExpError.exp_error ⟨0xc0800000⟩ hx4Fin hx4Key
  have hStep4Eq : stepSize32 ⟨0xc0800000⟩ = Portable.exp ⟨0xc0800000⟩ := by
    unfold stepSize32
    rw [admit32_of_finite _ hx4Fin, admit32_of_finite _ hExp4.1]
  rw [hStep5Eq, hStep4Eq]
  apply (Rat.cast_lt (K := ℝ)).mp
  have hE5Upper : Real.exp (-5 : ℝ) ≤ 1 / 113 := by
    have h1 : (113 : ℝ) ≤ Real.exp (5 : ℝ) := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 113)).mpr (by linarith)
  have hUlp5 : ulp Format.binary32 (Real.exp (numerical32 (⟨0xc0a00000⟩ : Binary32) : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) := by
    rw [hx5Val]; push_cast
    have hm := ulp_mono Format.binary32 (abs_nonneg _)
      (show |Real.exp (-5 : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
        rw [abs_of_pos (Real.exp_pos _)]; norm_num; linarith)
    rw [ulp_abs, ulp_zpow] at hm
    have hT : Format.binary32.targetExponent ((-1 : Int) + 1) = (-24 : Int) := by decide
    rwa [hT] at hm
  have hErr5 := (abs_le.mp (hExp5.2.1.trans (mul_le_mul_of_nonneg_left hUlp5
    (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).2
  have hE4Lower : (1 / 64 : ℝ) ≤ Real.exp (-4 : ℝ) := by
    have hLog2 := PortableExpError.log2_bounds
    have h4Le : (4 : ℝ) ≤ 6 * Real.log 2 := by linarith [hLog2.1]
    have hExp4Le : Real.exp (4 : ℝ) ≤ 64 := by
      have h1 : Real.exp (4 : ℝ) ≤ Real.exp (6 * Real.log 2) := Real.exp_le_exp.mpr h4Le
      have h2 : (6 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : Nat)) := by
        rw [Real.log_pow]; norm_num
      rw [h2, Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (6 : Nat))] at h1
      norm_num at h1
      exact h1
    rw [Real.exp_neg]
    exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 64) (Real.exp_pos _)).mpr (by linarith)
  have hE4Upper : Real.exp (-4 : ℝ) ≤ (2 : ℝ) ^ (-1 : Int) := by
    have h1 : (2 : ℝ) ≤ Real.exp (4 : ℝ) := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 2
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    rw [Real.exp_neg]
    norm_num
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith)
  have hUlp4 : ulp Format.binary32 (Real.exp (numerical32 (⟨0xc0800000⟩ : Binary32) : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) := by
    rw [hx4Val]; push_cast
    have hm := ulp_mono Format.binary32 (abs_nonneg _)
      (show |Real.exp (-4 : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
        rw [abs_of_pos (Real.exp_pos _)]; exact hE4Upper)
    rw [ulp_abs, ulp_zpow] at hm
    have hT : Format.binary32.targetExponent ((-1 : Int) + 1) = (-24 : Int) := by decide
    rwa [hT] at hm
  have hErr4 := (abs_le.mp (hExp4.2.1.trans (mul_le_mul_of_nonneg_left hUlp4
    (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).1
  have hSmall :
      (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 10000 := by norm_num
  rw [hx5Val] at hErr5; push_cast at hErr5
  rw [hx4Val] at hErr4; push_cast at hErr4
  linarith

theorem updateBeta32_nonfrozen_and_clamp (w : WireInterface) (b : Acorn.R2A2Cap.Block) :
    let cfg := Config.forWire w
    numerical32 (⟨0xc0a00000⟩ : Binary32) <
      numerical32 (updateBeta32 cfg b ⟨0xc0a00000⟩ ⟨0x3f000000⟩) ∧
    updateBeta32 cfg b (cfg.betaMaxOf b) ⟨0x41200000⟩ = cfg.betaMaxOf b ∧
    updateBeta32 cfg b cfg.betaMin ⟨0xbf800000⟩ = cfg.betaMin ∧
    numerical32 (stepSize32 ⟨0xc0a00000⟩) < numerical32 (stepSize32 ⟨0xc0800000⟩) := by
  intro cfg
  have hMinFin : cfg.betaMin.Finite := by change defaultBetaMin.Finite; decide
  have hMaxSpec := forWire_betaMax_eq_ln_eta w b
  have hMaxLoHi : (-4 : ℚ) ≤ numerical32 (cfg.betaMaxOf b) ∧
      numerical32 (cfg.betaMaxOf b) ≤ -1 := by
    cases b with
    | linear =>
      simp only [cfg, Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]
      exact ⟨etaLin_ln_spec.2.2.1, etaLin_ln_spec.2.2.2.1⟩
    | nonlinear =>
      simp only [cfg, Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]
      exact ⟨etaLin_ln_spec.2.2.1, etaLin_ln_spec.2.2.2.1⟩
    | bias =>
      simp only [cfg, Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]
      exact ⟨etaBias_ln_spec.2.2.1, etaBias_ln_spec.2.2.2.1⟩
  have hMinVal : numerical32 cfg.betaMin = -16 := defaultBetaMin_val
  refine ⟨?_, ?_, ?_, stepSize32_strictMono_witness⟩
  · have hSum : (admit32 (⟨0xc0a00000⟩ : Binary32)).add (admit32 ⟨0x3f000000⟩) = ⟨0xc0900000⟩ := by
      decide
    have hM5 : numerical32 (⟨0xc0a00000⟩ : Binary32) = -5 := by
      change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-21 : Int) = -5; norm_num
    have hM45Fin : (⟨0xc0900000⟩ : Binary32).Finite := by decide
    have hM45 : numerical32 (⟨0xc0900000⟩ : Binary32) = -9 / 2 := by
      change (-1 : ℚ) * 9437184 * (2 : ℚ) ^ (-21 : Int) = -9 / 2; norm_num
    have hNaN : (⟨0xc0900000⟩ : Binary32).isNaN = false := by decide
    have hNotLtLo : (⟨0xc0900000⟩ : Binary32).less cfg.betaMin = false := by
      rw [numerical32_less _ _ hM45Fin hMinFin, hM45, hMinVal]
      exact decide_eq_false (by norm_num)
    have hNotGtHi : (cfg.betaMaxOf b).less ⟨0xc0900000⟩ = false := by
      rw [numerical32_less _ _ hMaxSpec.2.1 hM45Fin, hM45]
      exact decide_eq_false (by linarith)
    unfold updateBeta32 clamp32
    rw [hSum, hNaN, hNotLtLo, hNotGtHi]
    simp only [Bool.false_eq_true, ↓reduceIte, hM5, hM45]
    norm_num
  · have hTenFin : (⟨0x41200000⟩ : Binary32).Finite := by decide
    have hTenVal : numerical32 (⟨0x41200000⟩ : Binary32) = 10 := by
      change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-20 : Int) = 10; norm_num
    have hFiveFin : (⟨0x40a00000⟩ : Binary32).Finite := by decide
    have hFiveVal : numerical32 (⟨0x40a00000⟩ : Binary32) = 5 := by
      change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-21 : Int) = 5; norm_num
    have hAdMax : admit32 (cfg.betaMaxOf b) = cfg.betaMaxOf b :=
      admit32_of_finite _ hMaxSpec.2.1
    have hAdTen : admit32 (⟨0x41200000⟩ : Binary32) = ⟨0x41200000⟩ := by decide
    have hAddAbs : |numerical32 (cfg.betaMaxOf b) + numerical32 (⟨0x41200000⟩ : Binary32)| ≤
        8589934592 := by
      rw [hTenVal, abs_le]; constructor <;> linarith
    have hAddFin : ((cfg.betaMaxOf b).add ⟨0x41200000⟩).Finite :=
      (AcornVerif.CurrentBackupBounds.binary32_rounded_add
        (cfg.betaMaxOf b) ⟨0x41200000⟩ hMaxSpec.2.1 hTenFin hAddAbs).1
    have hAddVal : (5 : ℚ) ≤ numerical32 ((cfg.betaMaxOf b).add ⟨0x41200000⟩) := by
      have hRne := binary32_add_roundNearestEven (cfg.betaMaxOf b) ⟨0x41200000⟩
        hMaxSpec.2.1 hTenFin hAddFin
      apply (Rat.cast_le (K := ℝ)).mp
      rw [hRne]
      have hEx5 := roundNearestEven_exact32 ⟨0x40a00000⟩ hFiveFin
      rw [hFiveVal] at hEx5
      rw [← hEx5]
      apply roundNearestEven_mono Format.binary32
      have h6 : (5 : ℚ) ≤
          numerical32 (cfg.betaMaxOf b) + numerical32 (⟨0x41200000⟩ : Binary32) := by
        rw [hTenVal]; linarith
      exact_mod_cast h6
    have hNotNaN : ((cfg.betaMaxOf b).add ⟨0x41200000⟩).isNaN = false :=
      Binary32.finite_not_nan _ hAddFin
    have hNotLtLo : ((cfg.betaMaxOf b).add ⟨0x41200000⟩).less cfg.betaMin = false := by
      rw [numerical32_less _ _ hAddFin hMinFin, hMinVal]
      exact decide_eq_false (by linarith)
    have hGtHi : (cfg.betaMaxOf b).less ((cfg.betaMaxOf b).add ⟨0x41200000⟩) = true := by
      rw [numerical32_less _ _ hMaxSpec.2.1 hAddFin]
      exact decide_eq_true (by linarith)
    unfold updateBeta32 clamp32
    rw [hAdMax, hAdTen, hNotNaN, hNotLtLo, hGtHi]
    simp
  · have hSum : (admit32 cfg.betaMin).add (admit32 ⟨0xbf800000⟩) = ⟨0xc1880000⟩ := by
      change (admit32 defaultBetaMin).add (admit32 ⟨0xbf800000⟩) = ⟨0xc1880000⟩; decide
    have hNaN : (⟨0xc1880000⟩ : Binary32).isNaN = false := by decide
    have hLtLo : (⟨0xc1880000⟩ : Binary32).less cfg.betaMin = true := by
      change (⟨0xc1880000⟩ : Binary32).less defaultBetaMin = true; decide
    unfold updateBeta32 clamp32
    rw [hSum, hNaN, hLtLo]
    simp

private theorem mul32_in_unit (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (haB : -1 ≤ numerical32 a ∧ numerical32 a ≤ 1)
    (hbB : -1 ≤ numerical32 b ∧ numerical32 b ≤ 1) :
    (a.mul b).Finite ∧ -1 ≤ numerical32 (a.mul b) ∧ numerical32 (a.mul b) ≤ 1 := by
  have hProd : -1 ≤ numerical32 a * numerical32 b ∧ numerical32 a * numerical32 b ≤ 1 := by
    constructor <;> nlinarith
  have hAbs : |numerical32 a * numerical32 b| ≤ 512 := by
    rw [abs_le]; constructor <;> linarith
  have hFin := (AcornVerif.CurrentBackupBounds.binary32_rounded_mul a b ha hb hAbs).1
  have hRne := binary32_mul_roundNearestEven a b ha hb hFin
  have hOneFin : Binary32.one.Finite := by decide
  have hNegOneFin : Binary32.one.negate.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hNegOneVal : numerical32 Binary32.one.negate = -1 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  have hLo : (-1 : ℝ) ≤ (numerical32 (a.mul b) : ℝ) := by
    rw [hRne]
    have hExact := roundNearestEven_exact32 Binary32.one.negate hNegOneFin
    rw [hNegOneVal, Rat.cast_neg, Rat.cast_one] at hExact
    rw [← hExact]
    exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hProd.1)
  have hHi : (numerical32 (a.mul b) : ℝ) ≤ 1 := by
    rw [hRne]
    have hExact := roundNearestEven_exact32 Binary32.one hOneFin
    rw [hOneVal, Rat.cast_one] at hExact
    rw [← hExact]
    exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hProd.2)
  exact ⟨hFin, (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hLo),
    (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hHi)⟩

private theorem mul32_zero_left (b : Binary32) (hb : b.Finite) :
    (Binary32.zero.mul b).Finite ∧ numerical32 (Binary32.zero.mul b) = 0 := by
  have hzFin : Binary32.zero.Finite := by decide
  have hzVal : numerical32 Binary32.zero = 0 := by decide
  have hAbs : |numerical32 Binary32.zero * numerical32 b| ≤ 512 := by
    rw [hzVal, zero_mul, abs_zero]; norm_num
  have hFin := (AcornVerif.CurrentBackupBounds.binary32_rounded_mul .zero b hzFin hb hAbs).1
  have hRne := binary32_mul_roundNearestEven .zero b hzFin hb hFin
  rw [hzVal, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hRne
  exact ⟨hFin, Rat.cast_eq_zero.mp hRne⟩

private theorem mul32_zero_right (a : Binary32) (ha : a.Finite) :
    (a.mul Binary32.zero).Finite ∧ numerical32 (a.mul Binary32.zero) = 0 := by
  have hzFin : Binary32.zero.Finite := by decide
  have hzVal : numerical32 Binary32.zero = 0 := by decide
  have hAbs : |numerical32 a * numerical32 Binary32.zero| ≤ 512 := by
    rw [hzVal, mul_zero, abs_zero]; norm_num
  have hFin := (AcornVerif.CurrentBackupBounds.binary32_rounded_mul a .zero ha hzFin hAbs).1
  have hRne := binary32_mul_roundNearestEven a .zero ha hzFin hFin
  rw [hzVal, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hRne
  exact ⟨hFin, Rat.cast_eq_zero.mp hRne⟩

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
        (tanh_finite _ hpf) (sigmoid_finite _ hqf) (tanh_bounds _ hpf) ⟨by linarith, hs.2⟩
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

theorem sparseUnit32_responsive :
    0 < numerical32 (sparseUnit32 .tanhGlu Binary32.one .zero) ∧
      0 < numerical32 (sparseUnit32 .bilinear Binary32.one Binary32.one) := by
  have hOneFin : Binary32.one.Finite := by decide
  have hZeroFin : Binary32.zero.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hZeroVal : numerical32 Binary32.zero = 0 := by decide
  have hTanh1 := tanh_error Binary32.one hOneFin
  have hTanh1Pos : (1 / 2 : ℚ) ≤ numerical32 (Portable.tanh Binary32.one) := by
    have hErr := hTanh1.2.2.2.1
    have hRealTanh : (3 / 5 : ℝ) ≤ realTanh 1 := by
      rw [realTanh_eq_neg_exp, show -(2 * (1 : ℝ)) = -2 by norm_num]
      have hExpNeg : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
        have h1 : (5 : ℝ) ≤ Real.exp 2 := by
          have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
          simp [Finset.sum_range_succ, Nat.factorial] at h2
          linarith
        rw [Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 5)).mpr (by linarith)
      have hDen : (0 : ℝ) < 1 + Real.exp (-2 : ℝ) := by linarith [Real.exp_pos (-2 : ℝ)]
      rw [le_div_iff₀ hDen]; linarith
    have hUlp : ulp Format.binary32 (realTanh (numerical32 Binary32.one : ℝ)) ≤
        (2 : ℝ) ^ (-23 : Int) := by
      have hm := ulp_mono Format.binary32 (abs_nonneg _)
        (show |realTanh (numerical32 Binary32.one : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by
          have hb := realTanh_bounds (numerical32 Binary32.one : ℝ)
          rw [abs_le, zpow_zero]; constructor <;> linarith)
      rw [ulp_abs, ulp_zpow] at hm
      have hT : Format.binary32.targetExponent ((0 : Int) + 1) = (-23 : Int) := by decide
      rwa [hT] at hm
    have hDiff := hErr.trans (mul_le_mul_of_nonneg_left hUlp
      (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int)))
    have hLo := (abs_le.mp hDiff).1
    have hSmall : (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 10 := by norm_num
    rw [hOneVal, Rat.cast_one] at hLo
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith
  have hSig0 := sigmoid_error Binary32.zero hZeroFin
  have hSig0Pos : (1 / 4 : ℚ) ≤ numerical32 (Portable.sigmoid Binary32.zero) := by
    have hErr := hSig0.2.2.2.1
    have hRealSig : realSigmoid 0 = 1 / 2 := by
      rw [realSigmoid_eq_div, neg_zero, Real.exp_zero]; norm_num
    have hUlp : ulp Format.binary32 (realSigmoid (numerical32 Binary32.zero : ℝ)) ≤
        (2 : ℝ) ^ (-23 : Int) := by
      have hm := ulp_mono Format.binary32 (abs_nonneg _)
        (show |realSigmoid (numerical32 Binary32.zero : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) by
          have hb := realSigmoid_bounds (numerical32 Binary32.zero : ℝ)
          rw [abs_le, zpow_zero]; constructor <;> linarith)
      rw [ulp_abs, ulp_zpow] at hm
      have hT : Format.binary32.targetExponent ((0 : Int) + 1) = (-23 : Int) := by decide
      rwa [hT] at hm
    have hDiff := hErr.trans (mul_le_mul_of_nonneg_left hUlp
      (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int)))
    have hLo := (abs_le.mp hDiff).1
    have hSmall : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 10 := by norm_num
    rw [hZeroVal, Rat.cast_zero, hRealSig] at hLo
    apply (Rat.cast_le (K := ℝ)).mp; push_cast; linarith
  have hAd1 : admit32 Binary32.one = .one := admit32_of_finite .one hOneFin
  have hAd0 : admit32 Binary32.zero = .zero := admit32_of_finite .zero hZeroFin
  constructor
  · unfold sparseUnit32; dsimp only; rw [hAd1, hAd0]
    have hT := tanh_bounds Binary32.one hOneFin
    have hS := sigmoid_bounds Binary32.zero hZeroFin
    have hm := mul32_in_unit _ _ (tanh_finite _ hOneFin) (sigmoid_finite _ hZeroFin)
      hT ⟨by linarith, hS.2⟩
    rw [admit32_of_finite _ hm.1]
    have hErr := binary32_mul_unit_error _ _ (tanh_finite _ hOneFin) (sigmoid_finite _ hZeroFin)
      hm.1 (by rw [abs_le]; constructor <;> nlinarith)
    have hLo := (abs_le.mp hErr).1
    nlinarith
  · unfold sparseUnit32; dsimp only; rw [hAd1]
    have hT := tanh_bounds Binary32.one hOneFin
    have hm := mul32_in_unit _ _ (tanh_finite _ hOneFin) (tanh_finite _ hOneFin) hT hT
    rw [admit32_of_finite _ hm.1]
    have hErr := binary32_mul_unit_error _ _ (tanh_finite _ hOneFin) (tanh_finite _ hOneFin)
      hm.1 (by rw [abs_le]; constructor <;> nlinarith)
    have hLo := (abs_le.mp hErr).1
    nlinarith

private theorem clampNonneg32_props (x : Binary32) :
    (clampNonneg32 x).Finite ∧ 0 ≤ numerical32 (clampNonneg32 x) := by
  unfold clampNonneg32
  dsimp only
  have hxf := admit32_finite x
  have hzf : Binary32.zero.Finite := by decide
  have hzv : numerical32 Binary32.zero = 0 := by decide
  rw [numerical32_less (admit32 x) .zero hxf hzf, hzv]
  by_cases h : numerical32 (admit32 x) < 0
  · simp [h, hzf, hzv]
  · simp only [decide_eq_true_eq, h, ↓reduceIte]
    exact ⟨hxf, not_lt.mp h⟩

theorem perturbationUtil32_props (σ ws : Binary32) :
    (perturbationUtil32 σ ws).Finite ∧
      0 ≤ numerical32 (perturbationUtil32 σ ws) ∧
      numerical32 (perturbationUtil32 .zero ws) = 0 ∧
      numerical32 (perturbationUtil32 σ .zero) = 0 ∧
      0 < numerical32 (perturbationUtil32 Binary32.one Binary32.one) ∧
      numerical32 (perturbationUtil32 Binary32.one Binary32.one) <
        numerical32 (perturbationUtil32 ⟨0x40000000⟩ Binary32.one) ∧
      numerical32 (perturbationUtil32 Binary32.one Binary32.one) <
        numerical32 (perturbationUtil32 Binary32.one ⟨0x40000000⟩) := by
  have hσ := clampNonneg32_props σ
  have hws := clampNonneg32_props ws
  have hNonneg : 0 ≤ numerical32 (perturbationUtil32 σ ws) := by
    unfold perturbationUtil32
    by_cases hFin : ((clampNonneg32 σ).mul (clampNonneg32 ws)).Finite
    · rw [admit32_of_finite _ hFin]
      have hRne := binary32_mul_roundNearestEven _ _ hσ.1 hws.1 hFin
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, hRne]
      exact roundNearestEven_nonneg Format.binary32
        (mul_nonneg (Rat.cast_nonneg.mpr hσ.2) (Rat.cast_nonneg.mpr hws.2))
    · rw [admit32_of_not_finite _ hFin]
      decide
  have hClamp0 : clampNonneg32 Binary32.zero = .zero := by
    unfold clampNonneg32
    rw [admit32_of_finite .zero (by decide)]
    decide
  have hZ1 : numerical32 (perturbationUtil32 .zero ws) = 0 := by
    unfold perturbationUtil32
    rw [hClamp0]
    have hm := mul32_zero_left (clampNonneg32 ws) hws.1
    rw [admit32_of_finite _ hm.1]
    exact hm.2
  have hZ2 : numerical32 (perturbationUtil32 σ .zero) = 0 := by
    unfold perturbationUtil32
    rw [hClamp0]
    have hm := mul32_zero_right (clampNonneg32 σ) hσ.1
    rw [admit32_of_finite _ hm.1]
    exact hm.2
  have hP11 : perturbationUtil32 Binary32.one Binary32.one = Binary32.one := by decide
  have hP21 : perturbationUtil32 ⟨0x40000000⟩ Binary32.one = ⟨0x40000000⟩ := by decide
  have hP12 : perturbationUtil32 Binary32.one ⟨0x40000000⟩ = ⟨0x40000000⟩ := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hTwoVal : numerical32 (⟨0x40000000⟩ : Binary32) = 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-22 : Int) = 2; norm_num
  refine ⟨admit32_finite _, hNonneg, hZ1, hZ2, ?_, ?_, ?_⟩
  · rw [hP11, hOneVal]; norm_num
  · rw [hP11, hP21, hOneVal, hTwoVal]; norm_num
  · rw [hP11, hP12, hOneVal, hTwoVal]; norm_num

theorem gtEligible32_iff (w : WireInterface) (q : GtQuery32)
    (hMa : q.meanAlpha.Finite) (hMedA : q.medAlpha.Finite)
    (hRu : q.rankUtil.Finite) (hMedU : q.medUtil.Finite)
    (hProd : (defaultConfFactor.mul q.medAlpha).Finite) :
    gtEligible32 (Config.forWire w) q = true ↔
      q.accrualReady = true ∧
        (Config.forWire w).maturity ≤ q.age ∧
        numerical32 q.meanAlpha ≤ numerical32 (defaultConfFactor.mul q.medAlpha) ∧
        numerical32 q.rankUtil ≤ numerical32 q.medUtil := by
  unfold gtEligible32
  change (q.accrualReady && decide ((Config.forWire w).maturity ≤ q.age) &&
    !(admit32 (defaultConfFactor.mul (admit32 q.medAlpha))).less (admit32 q.meanAlpha) &&
    !(admit32 q.medUtil).less (admit32 q.rankUtil)) = true ↔ _
  rw [admit32_of_finite q.meanAlpha hMa, admit32_of_finite q.medAlpha hMedA,
    admit32_of_finite q.rankUtil hRu, admit32_of_finite q.medUtil hMedU,
    admit32_of_finite _ hProd,
    numerical32_less _ _ hProd hMa, numerical32_less _ _ hMedU hRu]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt, and_assoc]

theorem biasTransfer32_bounds (w : WireInterface) (wb fm wu : Binary32) :
    let cfg := Config.forWire w
    let res := biasTransfer32 cfg wb fm wu
    res.Finite ∧ -512 ≤ numerical32 res ∧ numerical32 res ≤ 512 ∧
      numerical32 (biasTransfer32 cfg Binary32.one ⟨0x40000000⟩ ⟨0x40400000⟩) = 7 ∧
      numerical32 (biasTransfer32 cfg cfg.weightBound Binary32.one Binary32.one) = 512 ∧
      numerical32 (biasTransfer32 cfg cfg.weightBound.negate ⟨0xbf800000⟩ Binary32.one) = -512 ∧
      numerical32 (biasTransfer32 cfg Binary32.zero ⟨0x7f7fffff⟩ ⟨0x40000000⟩) = 512 := by
  intro cfg res
  have hHiFin : cfg.weightBound.Finite := by change defaultWeightBound.Finite; decide
  have hLoFin : cfg.weightBound.negate.Finite := by change defaultWeightBound.negate.Finite; decide
  have hHiVal : numerical32 cfg.weightBound = 512 := defaultWeightBound_val
  have hLoVal : numerical32 cfg.weightBound.negate = -512 := by
    change numerical32 defaultWeightBound.negate = -512
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hMain : res.Finite ∧ -512 ≤ numerical32 res ∧ numerical32 res ≤ 512 := by
    dsimp only [res]
    unfold biasTransfer32
    dsimp only
    by_cases hNaN : ((admit32 wb).add ((admit32 fm).mul (admit32 wu))).isNaN = true
    · simp only [hNaN, ↓reduceIte]
      have hzFin : Binary32.zero.Finite := by decide
      have hzVal : numerical32 Binary32.zero = 0 := by decide
      rw [hzVal]
      exact ⟨hzFin, by norm_num, by norm_num⟩
    · simp only [hNaN, Bool.false_eq_true, ↓reduceIte]
      have hCl := clamp32_bounds cfg.weightBound.negate cfg.weightBound
        ((admit32 wb).add ((admit32 fm).mul (admit32 wu))) hLoFin hHiFin (by linarith)
      rw [hLoVal, hHiVal] at hCl
      exact hCl
  have hExact : biasTransfer32 cfg Binary32.one ⟨0x40000000⟩ ⟨0x40400000⟩ = ⟨0x40e00000⟩ := by
    dsimp only [biasTransfer32, cfg, Config.forWire]; decide
  have hSeven : numerical32 (⟨0x40e00000⟩ : Binary32) = 7 := by
    change (1 : ℚ) * 14680064 * (2 : ℚ) ^ (-21 : Int) = 7; norm_num
  have hClampHi :
      biasTransfer32 cfg cfg.weightBound Binary32.one Binary32.one = defaultWeightBound := by
    dsimp only [biasTransfer32, cfg, Config.forWire]; decide
  have hClampLo :
      biasTransfer32 cfg cfg.weightBound.negate ⟨0xbf800000⟩ Binary32.one =
        defaultWeightBound.negate := by
    dsimp only [biasTransfer32, cfg, Config.forWire]; decide
  have hOvfHi :
      biasTransfer32 cfg Binary32.zero ⟨0x7f7fffff⟩ ⟨0x40000000⟩ = defaultWeightBound := by
    dsimp only [biasTransfer32, cfg, Config.forWire]; decide
  refine ⟨hMain.1, hMain.2.1, hMain.2.2, ?_, ?_, ?_, ?_⟩
  · rw [hExact, hSeven]
  · rw [hClampHi, defaultWeightBound_val]
  · rw [hClampLo]; exact hLoVal
  · rw [hOvfHi, defaultWeightBound_val]

theorem selectTie32_iff (w : WireInterface) (q qMax : Binary32)
    (hq : q.Finite) (hqMax : qMax.Finite) :
    selectTie32 (Config.forWire w) q qMax = true ↔
      (qMax.sub q).Finite ∧
        -numerical32 defaultTieWindow ≤ numerical32 (qMax.sub q) ∧
        numerical32 (qMax.sub q) ≤ numerical32 defaultTieWindow := by
  unfold selectTie32
  have hfq : Acorn.R2A2Cap.isFiniteBits32 q.bits = true := (isFiniteBits32_iff_finite q).mpr hq
  have hfqm : Acorn.R2A2Cap.isFiniteBits32 qMax.bits = true :=
    (isFiniteBits32_iff_finite qMax).mpr hqMax
  simp only [hfq, hfqm, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hDiff : (qMax.sub q).Finite
  · have hfd : Acorn.R2A2Cap.isFiniteBits32 (qMax.sub q).bits = true :=
      (isFiniteBits32_iff_finite (qMax.sub q)).mpr hDiff
    simp only [hfd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (!(qMax.sub q).less defaultTieWindow.negate &&
      !defaultTieWindow.less (qMax.sub q)) = true ↔ _
    have hHiFin : defaultTieWindow.Finite := by decide
    have hLoFin : defaultTieWindow.negate.Finite := by decide
    have hLoVal : numerical32 defaultTieWindow.negate = -numerical32 defaultTieWindow := by
      rw [defaultTieWindow_val]
      change (-1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) = -(8796093 / 8796093022208)
      norm_num
    rw [numerical32_less _ _ hDiff hLoFin, numerical32_less _ _ hHiFin hDiff, hLoVal]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hDiff,
      true_and]
  · have hfd : Acorn.R2A2Cap.isFiniteBits32 (qMax.sub q).bits = false :=
      Bool.eq_false_iff.mpr fun ht => hDiff ((isFiniteBits32_iff_finite _).mp ht)
    simp only [hfd, Bool.not_false, ↓reduceIte, Bool.false_eq_true, hDiff, false_and]

theorem selectTie32_nonfinite_false (w : WireInterface) (q qMax : Binary32)
    (hNonFin : ¬ q.Finite ∨ ¬ qMax.Finite) :
    selectTie32 (Config.forWire w) q qMax = false := by
  unfold selectTie32
  rcases hNonFin with hq | hqm
  · have hf : Acorn.R2A2Cap.isFiniteBits32 q.bits = false :=
      Bool.eq_false_iff.mpr fun ht => hq ((isFiniteBits32_iff_finite q).mp ht)
    simp [hf]
  · have hf : Acorn.R2A2Cap.isFiniteBits32 qMax.bits = false :=
      Bool.eq_false_iff.mpr fun ht => hqm ((isFiniteBits32_iff_finite qMax).mp ht)
    simp [hf]

theorem selectTie32_overflow_false (w : WireInterface) :
    (⟨0x7f7fffff⟩ : Binary32).Finite ∧ (⟨0xff7fffff⟩ : Binary32).Finite ∧
      selectTie32 (Config.forWire w) ⟨0xff7fffff⟩ ⟨0x7f7fffff⟩ = false := by
  refine ⟨by decide, by decide, ?_⟩
  dsimp only [selectTie32, Config.forWire]
  decide

theorem r2a2CapWireFactory_session_handshake_and_step (w : WireInterface) (seed : UInt64)
    (percept : PolyPercept w.iface) :
    let h : Handshake := ⟨currentProtocolVersion, w, seed⟩
    let s0 := r2a2CapWireFactory.init w seed
    let ack : HandshakeAck :=
      ⟨currentProtocolVersion, r2a2CapAgentId, r2a2CapBuildId, r2a2CapEnvelope w⟩
    Session.step (r2a2CapWireFactory.opsFor w) .awaitingHandshake (.handshake h) =
        .ok (.handshakeAck ack, .active s0 0) ∧
      ∃ a nextS,
        PolyAction.Legal percept.available a ∧
          Session.step (r2a2CapWireFactory.opsFor w) (.active s0 0)
            (.stepPercept ⟨0, percept⟩) =
            .ok (.stepAction ⟨0, a⟩, .active nextS 1) := by
  intro h s0 ack
  constructor
  · simp [Session.step, PolyWireFactory.opsFor, h, ack, s0,
      r2a2CapWireFactory_agentId_eq, r2a2CapWireFactory_buildId_eq,
      r2a2CapWireFactory_envelope_eq, r2a2CapWireFactory_init_eq]
  · refine ⟨(r2a2CapWireFactory.step w s0 percept).1, (r2a2CapWireFactory.step w s0 percept).2,
      r2a2CapWireFactory_legal w s0 percept, ?_⟩
    have hLeg := r2a2CapWireFactory_legal w s0 percept
    unfold PolyAction.Legal at hLeg
    simp [Session.step, PolyWireFactory.opsFor, hLeg]

private theorem twoStepBiasNewConst_ne_zero : twoStepBiasNewConst ≠ .zero := by
  intro hEq
  have hTd : (if (Binary32.one.add ((defaultGamma.mul Binary32.zero).sub Binary32.zero)).isNaN then
      Binary32.zero else clamp32 ⟨0xc3800000⟩ ⟨0x43800000⟩
        (Binary32.one.add ((defaultGamma.mul Binary32.zero).sub Binary32.zero))) =
      Binary32.one := by
    decide
  have hZeroStep : admit32 ((defaultMetaStep.mul Binary32.one).mul Binary32.zero) =
      Binary32.zero := by decide
  let cfg := Config.forWire probeWire
  let bInit := updateBeta32 cfg .bias (Portable.ln defaultAlphaInitBias) .zero
  let b0 := updateBeta32 cfg .bias bInit .zero
  have hStepBounds := updateBeta32_and_stepSize32_bounds probeWire .bias bInit .zero
  have haFin : (stepSize32 b0).Finite := hStepBounds.2.2.2.1
  have haPos : (0 : ℚ) < numerical32 (stepSize32 b0) := hStepBounds.2.2.2.2.1
  have haLe : numerical32 (stepSize32 b0) ≤ numerical32 defaultEtaBias + 1 / 1000000 :=
    hStepBounds.2.2.2.2.2
  have hAlphaSpec := exp_ln_eta_core defaultAlphaInitBias (by decide)
    (by rw [defaultAlphaInitBias_val]) (by rw [defaultAlphaInitBias_val]; norm_num)
  have hAlphaLnLe : numerical32 (Portable.ln defaultAlphaInitBias) ≤ -27 / 10 := by
    have hLn := PortableLnError.ln_error defaultAlphaInitBias (by decide)
      (by rw [defaultAlphaInitBias_val]; norm_num)
    have hLog16 : Real.log (numerical32 defaultAlphaInitBias : ℝ) = -(4 * Real.log 2) := by
      rw [defaultAlphaInitBias_val]
      push_cast
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    have hLog2 := PortableExpError.log2_bounds
    have hAbsLog : |Real.log (numerical32 defaultAlphaInitBias : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
      rw [hLog16, abs_le]; constructor <;> norm_num <;> linarith [hLog2.1, hLog2.2]
    have hUlpLn : ulp Format.binary32 (Real.log (numerical32 defaultAlphaInitBias : ℝ)) ≤
        (2 : ℝ) ^ (-21 : Int) := by
      have hm := ulp_mono Format.binary32 (abs_nonneg _) hAbsLog
      rw [ulp_abs, ulp_zpow] at hm
      have hT : Format.binary32.targetExponent ((2 : Int) + 1) = (-21 : Int) := by decide
      rwa [hT] at hm
    have hErr := (abs_le.mp (hLn.2.1.trans (mul_le_mul_of_nonneg_left hUlpLn
      (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).2
    have hSmall : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-21 : Int) ≤ 1 / 1000 := by norm_num
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    rw [hLog16] at hErr; linarith [hLog2.1]
  have hb0Le : numerical32 b0 ≤ -27 / 10 := by
    have hZFin : Binary32.zero.Finite := by decide
    have hZVal : numerical32 Binary32.zero = 0 := by decide
    have hAdLn : admit32 (Portable.ln defaultAlphaInitBias) = Portable.ln defaultAlphaInitBias :=
      admit32_of_finite _ hAlphaSpec.1
    have hAd0 : admit32 Binary32.zero = .zero := admit32_of_finite .zero hZFin
    have hAdd0Fin : ((Portable.ln defaultAlphaInitBias).add .zero).Finite :=
      (AcornVerif.CurrentBackupBounds.binary32_rounded_add _ _ hAlphaSpec.1 hZFin
        (by
          rw [hZVal, add_zero, abs_le]
          constructor <;> linarith [hAlphaSpec.2.2.1, hAlphaSpec.2.2.2.1])).1
    have hAdd0Val : numerical32 ((Portable.ln defaultAlphaInitBias).add .zero) =
        numerical32 (Portable.ln defaultAlphaInitBias) := by
      have hRne := binary32_add_roundNearestEven _ _ hAlphaSpec.1 hZFin hAdd0Fin
      rw [hZVal, Rat.cast_zero, add_zero, roundNearestEven_exact32 _ hAlphaSpec.1] at hRne
      exact Rat.cast_injective hRne
    have hMinFin : defaultBetaMin.Finite := by decide
    have hBiasMax := forWire_betaMax_eq_ln_eta probeWire .bias
    have hInitLe : numerical32 bInit ≤ -27 / 10 := by
      have hNotNaN := Binary32.finite_not_nan _ hAdd0Fin
      have hNotLt : ((Portable.ln defaultAlphaInitBias).add .zero).less defaultBetaMin = false := by
        rw [numerical32_less _ _ hAdd0Fin hMinFin, hAdd0Val, defaultBetaMin_val]
        exact decide_eq_false (by linarith [hAlphaSpec.2.2.1])
      have hbInitUnf : bInit =
          if (cfg.betaMaxOf .bias).less ((Portable.ln defaultAlphaInitBias).add .zero) then
            cfg.betaMaxOf .bias
          else (Portable.ln defaultAlphaInitBias).add .zero := by
        unfold bInit updateBeta32 clamp32
        rw [hAdLn, hAd0, hNotNaN]
        change (if false = true then _ else
          if ((Portable.ln defaultAlphaInitBias).add .zero).less defaultBetaMin = true
          then _ else _) = _
        rw [hNotLt]; simp
      rw [hbInitUnf]
      by_cases hHi :
          (cfg.betaMaxOf .bias).less ((Portable.ln defaultAlphaInitBias).add .zero) = true
      · rw [ite_eq_left hHi]
        rw [numerical32_less _ _ hBiasMax.2.1 hAdd0Fin, hAdd0Val] at hHi
        linarith [of_decide_eq_true hHi]
      · rw [ite_eq_right hHi, hAdd0Val]; exact hAlphaLnLe
    have hbInitFin : bInit.Finite :=
      (updateBeta32_and_stepSize32_bounds probeWire .bias
        (Portable.ln defaultAlphaInitBias) .zero).1
    have hbInitLo : (-16 : ℚ) ≤ numerical32 bInit := by
      have h := (updateBeta32_and_stepSize32_bounds probeWire .bias
        (Portable.ln defaultAlphaInitBias) .zero).2.1
      change numerical32 defaultBetaMin ≤ numerical32 bInit at h
      rwa [defaultBetaMin_val] at h
    have hAdd0Fin2 : (bInit.add .zero).Finite :=
      (AcornVerif.CurrentBackupBounds.binary32_rounded_add _ _ hbInitFin hZFin
        (by rw [hZVal, add_zero, abs_le]; constructor <;> linarith)).1
    have hAdd0Val2 : numerical32 (bInit.add .zero) = numerical32 bInit := by
      have hRne := binary32_add_roundNearestEven _ _ hbInitFin hZFin hAdd0Fin2
      rw [hZVal, Rat.cast_zero, add_zero, roundNearestEven_exact32 _ hbInitFin] at hRne
      exact Rat.cast_injective hRne
    have hNotNaN2 := Binary32.finite_not_nan _ hAdd0Fin2
    have hNotLt2 : (bInit.add .zero).less defaultBetaMin = false := by
      rw [numerical32_less _ _ hAdd0Fin2 hMinFin, hAdd0Val2, defaultBetaMin_val]
      exact decide_eq_false (by linarith)
    have hb0Unf : b0 =
        if (cfg.betaMaxOf .bias).less (bInit.add .zero) then cfg.betaMaxOf .bias
        else bInit.add .zero := by
      unfold b0 updateBeta32 clamp32
      rw [admit32_of_finite bInit hbInitFin, hAd0, hNotNaN2]
      change (if false = true then _ else
        if (bInit.add .zero).less defaultBetaMin = true then _ else _) = _
      rw [hNotLt2]; simp
    rw [hb0Unf]
    by_cases hHi : (cfg.betaMaxOf .bias).less (bInit.add .zero) = true
    · rw [ite_eq_left hHi]
      rw [numerical32_less _ _ hBiasMax.2.1 hAdd0Fin2, hAdd0Val2] at hHi
      linarith [of_decide_eq_true hHi]
    · rw [ite_eq_right hHi, hAdd0Val2]; exact hInitLe
  have hNotOver : defaultEtaBias.less (stepSize32 b0) = false := by
    have hb0Fin : b0.Finite := hStepBounds.1
    have hb0Key : b0.key ≤ 0x42b17217 := by
      have hBoundFin : (⟨0x42b17217⟩ : Binary32).Finite := by decide
      have hBoundVal : (0 : ℚ) ≤ numerical32 ⟨0x42b17217⟩ := by
        change (0 : ℚ) ≤ (1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int); norm_num
      exact (numerical32_order b0 ⟨0x42b17217⟩ hb0Fin hBoundFin).mp (by linarith)
    have hExp := PortableExpError.exp_error b0 hb0Fin hb0Key
    have hStepEq : stepSize32 b0 = Portable.exp b0 := by
      unfold stepSize32
      rw [admit32_of_finite b0 hb0Fin, admit32_of_finite _ hExp.1]
    have haLtEta : numerical32 (stepSize32 b0) ≤ numerical32 defaultEtaBias := by
      rw [hStepEq, defaultEtaBias_val]
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hExpLe : Real.exp (numerical32 b0 : ℝ) ≤ 1 / 14 := by
        have h1 : (14 : ℝ) ≤ Real.exp (27 / 10 : ℝ) := by
          have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 10) 6
          simp [Finset.sum_range_succ, Nat.factorial] at h2
          linarith
        have h2 : Real.exp (numerical32 b0 : ℝ) ≤ Real.exp (-(27 / 10 : ℝ)) :=
          Real.exp_le_exp.mpr
            (by have h := (Rat.cast_le (K := ℝ)).mpr hb0Le; push_cast at h; linarith)
        rw [Real.exp_neg] at h2
        have h3 : (Real.exp (27 / 10 : ℝ))⁻¹ ≤ 1 / 14 :=
          (inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 14)).mpr (by linarith)
        linarith
      have hUlp : ulp Format.binary32 (Real.exp (numerical32 b0 : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) := by
        have hm := ulp_mono Format.binary32 (abs_nonneg _)
          (show |Real.exp (numerical32 b0 : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) by
            rw [abs_of_pos (Real.exp_pos _)]; norm_num; linarith)
        rw [ulp_abs, ulp_zpow] at hm
        have hT : Format.binary32.targetExponent ((-1 : Int) + 1) = (-24 : Int) := by decide
        rwa [hT] at hm
      have hErr := (abs_le.mp (hExp.2.1.trans (mul_le_mul_of_nonneg_left hUlp
        (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))))).2
      have hSmall :
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 10000 := by norm_num
      linarith
    have hEtaFin : defaultEtaBias.Finite := by decide
    rw [numerical32_less _ _ hEtaFin haFin]
    exact decide_eq_false (not_lt_of_ge haLtEta)
  have hEffPos :
      let eff :=
        if defaultEtaBias.less (stepSize32 b0) then
          admit32 ((stepSize32 b0).mul (admit32 (defaultEtaBias.div (stepSize32 b0))))
        else stepSize32 b0
      eff.Finite ∧ (0 : ℚ) < numerical32 eff ∧ numerical32 eff ≤ 1 := by
    dsimp only
    rw [hNotOver]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [defaultEtaBias_val] at haLe
    exact ⟨haFin, haPos, by linarith⟩
  have hOneFin : Binary32.one.Finite := by decide
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hZeroFin : Binary32.zero.Finite := by decide
  have hZeroVal : numerical32 Binary32.zero = 0 := by decide
  let eff :=
    if defaultEtaBias.less (stepSize32 b0) then
      admit32 ((stepSize32 b0).mul (admit32 (defaultEtaBias.div (stepSize32 b0))))
    else stepSize32 b0
  have hMul1Abs : |numerical32 eff * numerical32 Binary32.one| ≤ 512 := by
    rw [hOneVal, mul_one, abs_le]; constructor <;> linarith [hEffPos.2.1, hEffPos.2.2]
  have hMul1 := AcornVerif.CurrentBackupBounds.binary32_rounded_mul
    eff .one hEffPos.1 hOneFin hMul1Abs
  have hMul1Eq : numerical32 (eff.mul .one) = numerical32 eff := by
    have hRne := binary32_mul_roundNearestEven eff .one hEffPos.1 hOneFin hMul1.1
    rw [hOneVal, Rat.cast_one, mul_one, roundNearestEven_exact32 eff hEffPos.1] at hRne
    exact Rat.cast_injective hRne
  have hAdd0Abs : |numerical32 Binary32.zero + numerical32 (eff.mul .one)| ≤ 8589934592 := by
    rw [hZeroVal, zero_add, hMul1Eq, abs_le]; constructor <;> linarith [hEffPos.2.1, hEffPos.2.2]
  have hAdd0 := AcornVerif.CurrentBackupBounds.binary32_rounded_add
    .zero (eff.mul .one) hZeroFin hMul1.1 hAdd0Abs
  have hAdd0Eq : numerical32 (Binary32.zero.add (eff.mul .one)) = numerical32 eff := by
    have hRne := binary32_add_roundNearestEven .zero (eff.mul .one) hZeroFin hMul1.1 hAdd0.1
    rw [hZeroVal, Rat.cast_zero, zero_add, roundNearestEven_exact32 (eff.mul .one) hMul1.1] at hRne
    exact (Rat.cast_injective hRne).trans hMul1Eq
  have hHiFin : defaultWeightBound.Finite := by decide
  have hLoFin : defaultWeightBound.negate.Finite := by decide
  have hLoVal : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hNotNaN : (Binary32.zero.add (eff.mul .one)).isNaN = false :=
    Binary32.finite_not_nan _ hAdd0.1
  have hNotLtLo : (Binary32.zero.add (eff.mul .one)).less defaultWeightBound.negate = false := by
    rw [numerical32_less _ _ hAdd0.1 hLoFin, hAdd0Eq, hLoVal]
    exact decide_eq_false (by linarith [hEffPos.2.1])
  have hNotGtHi : defaultWeightBound.less (Binary32.zero.add (eff.mul .one)) = false := by
    rw [numerical32_less _ _ hHiFin hAdd0.1, defaultWeightBound_val, hAdd0Eq]
    exact decide_eq_false (by linarith [hEffPos.2.2])
  have hClampEq :
      clamp32 defaultWeightBound.negate defaultWeightBound (Binary32.zero.add (eff.mul .one)) =
        Binary32.zero.add (eff.mul .one) := by
    unfold clamp32
    rw [hNotNaN, hNotLtLo, hNotGtHi]
    simp
  have hConstEq : twoStepBiasNewConst =
      clamp32 defaultWeightBound.negate defaultWeightBound (Binary32.zero.add (eff.mul .one)) := by
    have hb0Eq :
        clamp32 defaultBetaMin (Portable.ln defaultEtaBias)
          ((admit32 (clamp32 defaultBetaMin (Portable.ln defaultEtaBias)
            ((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)))).add
            (admit32 .zero)) = b0 := by
      unfold b0 bInit cfg updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Config.forWire
      dsimp only
    dsimp only [twoStepBiasNewConst, biasStepFormula]
    rw [hTd, hZeroStep, hb0Eq]
  rw [hConstEq, hClampEq] at hEq
  have hNumEq := congrArg numerical32 hEq
  rw [hAdd0Eq, hZeroVal] at hNumEq
  linarith [hEffPos.2.1]

theorem r2a2CapWireFactory_twoStep_wBias_changes (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew : p1.reward = Binary32.one) :
    let s0 := r2a2CapWireFactory.init w seed
    let s1 := (r2a2CapWireFactory.step w s0 p0).2
    let s2 := (r2a2CapWireFactory.step w s1 p1).2
    s2.head.wBias ≠ s1.head.wBias := by
  intro s0 s1 s2 hEq
  rcases r2a2CapStep_twoStep_wBias_entry w seed p0 p1 hRew with ⟨pa, hs1, hs2⟩
  rw [hEq] at hs2
  rw [hs1] at hs2
  exact twoStepBiasNewConst_ne_zero (Option.some.inj hs2).symm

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
        have hBound : 1 + w.iface.maxTokens + w.iface.maxScalars + 64 * 16 +
            w.iface.maxActions.word.toNat * (64 + 64 + 1) * 4 < 2 ^ 64 := by
          have h1 : w.iface.maxTokens ≤ Acorn.Wire.maxWireTokens := w.tokensBounded
          have h2 : w.iface.maxScalars ≤ Acorn.Wire.maxWireScalars := w.scalarsBounded
          have h3 : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
          unfold Acorn.Wire.maxWireTokens at h1
          unfold Acorn.Wire.maxWireScalars at h2
          unfold Acorn.Wire.maxWireActions at h3
          omega
        change 0 < (UInt64.ofNat (1 + w.iface.maxTokens + w.iface.maxScalars + 64 * 16 +
          w.iface.maxActions.word.toNat * (64 + 64 + 1) * 4)).toNat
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
      sparseUnitResponsive := by rw [hSp]; exact sparseUnit32_responsive
      betaBounds := by
        intro b β dβ
        dsimp only
        rw [hF, hUb, hSt, r2a2CapWireFactory_init_cfg]
        exact updateBeta32_and_stepSize32_bounds probeWire b β dβ
      betaNonFrozenAndStepMono := by
        intro b
        rw [hF, hUb, hSt, r2a2CapWireFactory_init_cfg]
        exact updateBeta32_nonfrozen_and_clamp probeWire b
      utilProps := by
        intro σ ws
        rw [hPu]
        have h := perturbationUtil32_props σ ws
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      utilMono := by
        rw [hPu]
        have h := perturbationUtil32_props Binary32.one Binary32.one
        exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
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
        change (biasTransfer32 (Config.forWire probeWire) wb fm wu).Finite ∧
          -numerical32 defaultWeightBound ≤
            numerical32 (biasTransfer32 (Config.forWire probeWire) wb fm wu) ∧
          numerical32 (biasTransfer32 (Config.forWire probeWire) wb fm wu) ≤
            numerical32 defaultWeightBound
        rw [defaultWeightBound_val]
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      biasTransferWitness := by
        dsimp only
        rw [hF, hBt, r2a2CapWireFactory_init_cfg]
        have h := biasTransfer32_bounds probeWire Binary32.one ⟨0x40000000⟩ ⟨0x40400000⟩
        change numerical32
            (biasTransfer32 (Config.forWire probeWire) Binary32.one ⟨0x40000000⟩ ⟨0x40400000⟩) =
              7 ∧
          numerical32 (biasTransfer32 (Config.forWire probeWire)
            (Config.forWire probeWire).weightBound
            Binary32.one Binary32.one) = numerical32 defaultWeightBound ∧
          numerical32 (biasTransfer32 (Config.forWire probeWire)
            (Config.forWire probeWire).weightBound.negate
            ⟨0xbf800000⟩ Binary32.one) = -numerical32 defaultWeightBound
        rw [defaultWeightBound_val]
        exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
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
        | tanhGlu => exact mul_in_unit hp ⟨by linarith, by linarith⟩,
      fun k q => by cases k <;> simp [r2a2CapView, clampRat] <;> norm_num,
      fun p => by simp [r2a2CapView, clampRat]; norm_num,
      fun p hp => by
        have h0 : clampRat (-1) 1 0 = 0 := by unfold clampRat; norm_num
        simp only [r2a2CapView, h0]; intro h; exact clampUnit_ne_zero hp (by linarith),
      fun p hp => ⟨1, by
        have h1 : clampRat (-1) 1 1 = 1 := by unfold clampRat; norm_num
        simp only [r2a2CapView, h1, mul_one]; exact clampUnit_ne_zero hp⟩⟩
  · simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg, Config.forWire,
      defaultEtaLin_val, defaultEtaNl_val, defaultEtaBias_val, defaultEtaSparse_val,
      defaultAlphaInitLin_val, defaultAlphaInitNl_val, defaultAlphaInitBias_val]
    norm_num
  · have hOrd : ∀ b : AcornVerif.Intent.R2A2Cap.Block,
        numerical32 defaultBetaMin <
          numerical32 ((Config.forWire probeWire).betaMaxOf (toExecBlock b)) := by
      intro b
      rw [defaultBetaMin_val]
      cases b with
      | linear =>
        simp only [Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire, toExecBlock]
        linarith [etaLin_ln_spec.2.2.1]
      | nonlinear =>
        simp only [Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire, toExecBlock]
        linarith [etaNl_ln_spec.2.2.1]
      | bias =>
        simp only [Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire, toExecBlock]
        linarith [etaBias_ln_spec.2.2.1]
    refine ⟨fun b => by
        simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg,
          AcornVerif.Intent.R2A2Cap.Config.betaMaxOf]
        cases b with
        | linear => exact hOrd .linear
        | nonlinear => exact hOrd .nonlinear
        | bias => exact hOrd .bias,
      fun β _ => ratExp_pos β,
      fun β₁ β₂ _ hlt => ratExp_strictMono hlt,
      fun b => by
        simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg,
          AcornVerif.Intent.R2A2Cap.Config.betaMaxOf, AcornVerif.Intent.R2A2Cap.Config.etaOf,
          Config.forWire]
        cases b with
        | linear => exact etaLin_ln_spec.2.2.2.2.2
        | nonlinear => exact etaLin_ln_spec.2.2.2.2.2
        | bias => exact etaBias_ln_spec.2.2.2.2.2,
      fun b β dβ => by
        simp only [r2a2CapView, hFac, r2a2CapWireFactory_init_cfg,
          AcornVerif.Intent.R2A2Cap.Config.betaMaxOf]
        cases b with
        | linear => exact clampRat_spec (le_of_lt (hOrd .linear)) (β + dβ)
        | nonlinear => exact clampRat_spec (le_of_lt (hOrd .nonlinear)) (β + dβ)
        | bias => exact clampRat_spec (le_of_lt (hOrd .bias)) (β + dβ)⟩
  · refine ⟨fun σ ws => mul_nonneg (by unfold maxZero; split <;> linarith)
        (by unfold maxZero; split <;> linarith),
      fun ws => by simp [r2a2CapView, maxZero],
      fun σ => by simp [r2a2CapView, maxZero],
      fun σ₁ σ₂ ws h1 h12 hw => by
        simp only [r2a2CapView, maxZero, ite_eq_left h1, ite_eq_left (le_trans h1 (le_of_lt h12)),
          ite_eq_left (le_of_lt hw)]
        nlinarith⟩
  · refine ⟨?_, ?_, fun q => by
        simp [r2a2CapView, Bool.and_eq_true, decide_eq_true_eq, and_assoc]⟩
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
      exact clampRat_spec (by linarith) (wb + fm * wu)
  · refine ⟨fun b hb => ?_, fun b hb => ?_, ?_, fun q qMax => by
        simp [r2a2CapView, withinWindow, decide_eq_true_eq]⟩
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
      sparse := { valW := #[], valB := #[], gateW := #[], gateB := #[] }
      head :=
        { wLin := #[], betaLin := #[], hLin := #[],
          wNl := #[], betaNl := #[], hNl := #[],
          wBias := #[], betaBias := #[], hBias := #[] }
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
  rw [hCfg, hStep, hUpd] at hCap
  have hExp0 : stepSize32 Binary32.zero = Binary32.one := by
    unfold stepSize32
    have hZFin : Binary32.zero.Finite := by decide
    have hAd0 : admit32 Binary32.zero = .zero := admit32_of_finite .zero hZFin
    rw [hAd0]
    have hEx : Portable.exp Binary32.zero = Binary32.one := by decide +kernel
    rw [hEx]
    exact admit32_of_finite .one (by decide)
  rw [hExp0] at hCap
  change numerical32 Binary32.one ≤ numerical32 defaultEtaLin + 1 / 1000000 at hCap
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  rw [hOneVal, defaultEtaLin_val] at hCap
  norm_num at hCap

theorem r2a2CapView_refutes_frozenBeta :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView frozenBetaKernel) := by
  refine r2a2CapView_refutes_of_not_valid frozenBetaKernel ?_
  intro hVal
  have hMv := (hVal.betaNonFrozenAndStepMono .linear).1
  change numerical32 (⟨0xc0a00000⟩ : Binary32) < numerical32 (⟨0xc0a00000⟩ : Binary32) at hMv
  exact lt_irrefl _ hMv

theorem r2a2CapView_refutes_constStepSize :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView constStepSizeKernel) := by
  refine r2a2CapView_refutes_of_not_valid constStepSizeKernel ?_
  intro hVal
  have hMono := (hVal.betaNonFrozenAndStepMono .linear).2.2.2
  change numerical32 (⟨0x3c23d70a⟩ : Binary32) < numerical32 (⟨0x3c23d70a⟩ : Binary32) at hMono
  exact lt_irrefl _ hMono

theorem r2a2CapView_refutes_meanUtil :
    ¬ r2a2CapDeliverable.record.Meets (r2a2CapView meanUtilKernel) := by
  refine r2a2CapView_refutes_of_not_valid meanUtilKernel ?_
  intro hVal
  have hZero := (hVal.utilProps Binary32.zero Binary32.one).2.2.1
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
  have h7 := hVal.biasTransferWitness.1
  change numerical32 Binary32.zero = 7 at h7
  have hz : numerical32 Binary32.zero = 0 := by decide
  rw [hz] at h7
  norm_num at h7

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
