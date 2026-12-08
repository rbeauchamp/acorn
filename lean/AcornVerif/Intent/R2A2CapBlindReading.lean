module

public import AcornContractsVerif.LeanIntentBridge
public import AcornVerif.Intent.R2A2CapTypes

@[expose] public section

namespace AcornVerif.Intent.R2A2Cap

open LeanIntent

def natToRat (n : Nat) : Rat :=
  Rat.ofInt (Int.ofNat n)

def isEven (n : Nat) : Prop :=
  n % 2 = 0

def noDuplicateIndices (idxs : List Nat) : Prop :=
  idxs.Nodup

def allIndicesBelow (obsDim : Nat) (idxs : List Nat) : Prop :=
  ∀ i ∈ idxs, i < obsDim

def inClosedInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

def strictlyIncreasingFrom (lo : Rat) (f : Rat → Rat) : Prop :=
  ∀ x₁ x₂ : Rat, lo ≤ x₁ → x₁ < x₂ → f x₁ < f x₂

def gtEligibleCriteria (c : Config) (q : GtQuery) : Prop :=
  q.accrualReady = true ∧
    c.maturity ≤ q.age ∧
    q.meanAlpha ≤ c.confFactor * q.medAlpha ∧
    q.rankUtil ≤ q.medUtil

def isFiniteWord32 (bits : UInt32) : Prop :=
  isFiniteBits32 bits = true

def withinTieWindow (tieWindow q qMax : Rat) : Prop :=
  inClosedInterval (-tieWindow) tieWindow (qMax - q)

def r2a2CapBlind : IntentRecord Model where
  shape :=
    Shape.bundle
      (data := Model.cfg)
      (first := { name := "stepSize", In := Rat, Out := Rat, get := Model.stepSize })
      (rest := [
        { name := "updateBeta", In := Block × Rat × Rat, Out := Rat, get := Model.updateBeta },
        { name := "sparseUnit", In := UnitKind × Rat × Rat, Out := Rat, get := Model.sparseUnit },
        { name := "perturbationUtil", In := Rat × Rat, Out := Rat,
          get := Model.perturbationUtil },
        { name := "gtEligible", In := GtQuery, Out := Bool, get := Model.gtEligible },
        { name := "biasTransfer", In := Rat × Rat × Rat, Out := Rat, get := Model.biasTransfer },
        { name := "admitWord32", In := UInt32, Out := UInt32, get := Model.admitWord32 },
        { name := "selectTie", In := Rat × Rat, Out := Bool, get := Model.selectTie }
      ])
  dom := []
  props := [
    { name := "obsDim_pos"
      holds := fun m => 0 < m.cfg.obsDim },
    { name := "bankSize_pos"
      holds := fun m => 0 < m.cfg.bankSize },
    { name := "fanIn_even"
      holds := fun m => isEven m.cfg.fanIn },
    { name := "fanIn_bounds"
      holds := fun m => 2 ≤ m.cfg.fanIn ∧ m.cfg.fanIn ≤ m.cfg.obsDim },
    { name := "actCount_pos"
      holds := fun m => 0 < m.cfg.actCount },
    { name := "workPerStep_pos"
      holds := fun m => 0 < m.cfg.workPerStep },
    { name := "fanInIndices_length"
      holds := fun m => m.cfg.fanInIndices.length = m.cfg.bankSize },
    { name := "fanInIndices_unit_length"
      holds := fun m => ∀ idxs ∈ m.cfg.fanInIndices, idxs.length = m.cfg.fanIn },
    { name := "fanInIndices_unit_nodup"
      holds := fun m => ∀ idxs ∈ m.cfg.fanInIndices, noDuplicateIndices idxs },
    { name := "fanInIndices_in_bounds"
      holds := fun m => ∀ idxs ∈ m.cfg.fanInIndices, allIndicesBelow m.cfg.obsDim idxs },
    { name := "sparseUnit_in_unit_interval"
      holds := fun m => ∀ (k : UnitKind) (p q : Rat),
        inClosedInterval (-1) 1 (m.sparseUnit (k, p, q)) },
    { name := "sparseUnit_zero_at_zero_value"
      holds := fun m => ∀ (k : UnitKind) (q : Rat),
        m.sparseUnit (k, 0, q) = 0 },
    { name := "sparseUnit_bilinear_zero_at_zero_gate"
      holds := fun m => ∀ (p : Rat),
        m.sparseUnit (.bilinear, p, 0) = 0 },
    { name := "sparseUnit_tanhGlu_nonzero_at_zero_gate"
      holds := fun m => ∀ (p : Rat),
        p ≠ 0 → m.sparseUnit (.tanhGlu, p, 0) ≠ 0 },
    { name := "sparseUnit_bilinear_responsive"
      holds := fun m => ∀ (p : Rat),
        p ≠ 0 → ∃ (q : Rat), m.sparseUnit (.bilinear, p, q) ≠ 0 },
    { name := "block_overshoot_budgets_pos"
      holds := fun m => 0 < m.cfg.etaLin ∧ 0 < m.cfg.etaNl ∧ 0 < m.cfg.etaBias },
    { name := "unified_overshoot_budget_sub_unity"
      holds := fun m => m.cfg.etaLin + m.cfg.etaNl + m.cfg.etaBias < 1 },
    { name := "etaSparse_in_open_unit_interval"
      holds := fun m => 0 < m.cfg.etaSparse ∧ m.cfg.etaSparse < 1 },
    { name := "alphaInit_pos"
      holds := fun m =>
        0 < m.cfg.alphaInitLin ∧ 0 < m.cfg.alphaInitNl ∧ 0 < m.cfg.alphaInitBias },
    { name := "alphaInit_scale_symmetric"
      holds := fun m =>
        m.cfg.alphaInitLin * natToRat m.cfg.obsDim ≤ m.cfg.etaLin ∧
          m.cfg.alphaInitNl * natToRat m.cfg.bankSize ≤ m.cfg.etaNl ∧
          m.cfg.alphaInitBias ≤ m.cfg.etaBias },
    { name := "beta_bounds_ordered"
      holds := fun m => ∀ b : Block, m.cfg.betaMin < m.cfg.betaMaxOf b },
    { name := "stepSize_pos_from_betaMin"
      holds := fun m => ∀ β : Rat, m.cfg.betaMin ≤ β → 0 < m.stepSize β },
    { name := "stepSize_strictly_increasing_from_betaMin"
      holds := fun m => strictlyIncreasingFrom m.cfg.betaMin m.stepSize },
    { name := "stepSize_block_cap"
      holds := fun m => ∀ b : Block, m.stepSize (m.cfg.betaMaxOf b) ≤ m.cfg.etaOf b },
    { name := "updateBeta_in_bounds"
      holds := fun m => ∀ (b : Block) (β dβ : Rat),
        inClosedInterval m.cfg.betaMin (m.cfg.betaMaxOf b) (m.updateBeta (b, β, dβ)) },
    { name := "updateBeta_exact_in_bounds"
      holds := fun m => ∀ (b : Block) (β dβ : Rat),
        inClosedInterval m.cfg.betaMin (m.cfg.betaMaxOf b) (β + dβ) →
          m.updateBeta (b, β, dβ) = β + dβ },
    { name := "perturbationUtil_nonneg"
      holds := fun m => ∀ (σ ws : Rat), 0 ≤ m.perturbationUtil (σ, ws) },
    { name := "perturbationUtil_zero_at_zero_sigma"
      holds := fun m => ∀ (ws : Rat), m.perturbationUtil (0, ws) = 0 },
    { name := "perturbationUtil_zero_at_zero_weight"
      holds := fun m => ∀ (σ : Rat), m.perturbationUtil (σ, 0) = 0 },
    { name := "perturbationUtil_strictly_increasing_in_sigma"
      holds := fun m => ∀ (ws : Rat),
        0 < ws → strictlyIncreasingFrom 0 (fun σ => m.perturbationUtil (σ, ws)) },
    { name := "maturity_pos"
      holds := fun m => 0 < m.cfg.maturity },
    { name := "confFactor_ge_one"
      holds := fun m => 1 ≤ m.cfg.confFactor },
    { name := "gtEligible_iff"
      holds := fun m => ∀ q : GtQuery, m.gtEligible q = true ↔ gtEligibleCriteria m.cfg q },
    { name := "weightBound_pos"
      holds := fun m => 0 < m.cfg.weightBound },
    { name := "biasTransfer_in_bounds"
      holds := fun m => ∀ (wb fm wu : Rat),
        inClosedInterval (-m.cfg.weightBound) m.cfg.weightBound
          (m.biasTransfer (wb, fm, wu)) },
    { name := "biasTransfer_exact_in_bounds"
      holds := fun m => ∀ (wb fm wu : Rat),
        inClosedInterval (-m.cfg.weightBound) m.cfg.weightBound (wb + fm * wu) →
          m.biasTransfer (wb, fm, wu) = wb + fm * wu },
    { name := "admitWord32_always_finite"
      holds := fun m => ∀ w : UInt32, isFiniteWord32 (m.admitWord32 w) },
    { name := "admitWord32_nonfinite_to_zero"
      holds := fun m => ∀ w : UInt32, ¬ isFiniteWord32 w → m.admitWord32 w = 0 },
    { name := "admitWord32_nontrivial"
      holds := fun m => ∃ w : UInt32, m.admitWord32 w ≠ 0 },
    { name := "tieWindow_nonneg"
      holds := fun m => 0 ≤ m.cfg.tieWindow },
    { name := "selectTie_iff"
      holds := fun m => ∀ (q qMax : Rat),
        m.selectTie (q, qMax) = true ↔ withinTieWindow m.cfg.tieWindow q qMax }
  ]
  vocab := [
    { name := "isEven"
      Arg := Nat
      holds := isEven },
    { name := "noDuplicateIndices"
      Arg := List Nat
      holds := noDuplicateIndices },
    { name := "allIndicesBelow"
      Arg := Nat × List Nat
      holds := fun (obsDim, idxs) => allIndicesBelow obsDim idxs },
    { name := "inClosedInterval"
      Arg := Rat × Rat × Rat
      holds := fun (lo, hi, x) => inClosedInterval lo hi x },
    { name := "strictlyIncreasingFrom"
      Arg := Rat × (Rat → Rat)
      holds := fun (lo, f) => strictlyIncreasingFrom lo f },
    { name := "gtEligibleCriteria"
      Arg := Config × GtQuery
      holds := fun (c, q) => gtEligibleCriteria c q },
    { name := "isFiniteWord32"
      Arg := UInt32
      holds := isFiniteWord32 },
    { name := "withinTieWindow"
      Arg := Rat × Rat × Rat
      holds := fun (tieWindow, q, qMax) => withinTieWindow tieWindow q qMax }
  ]

end AcornVerif.Intent.R2A2Cap
