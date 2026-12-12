module

public import AcornPrimitives.R2A2Cap
public import AcornVerif.Intent.R2A2CapTypes
public import AcornContractsVerif.CurrentArithmetic
public import AcornContractsVerif.CurrentOrder
public import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.Intent.R2A2CapImplementation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding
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

namespace Internal

theorem ratExpDenom_ge_one {x : Rat} (hx : 0 ≤ x) : 1 ≤ ratExpDenom x := by
  unfold ratExpDenom
  have h2 : (0 : Rat) ≤ x ^ 2 := sq_nonneg x
  have h3 : (0 : Rat) ≤ x ^ 3 := pow_nonneg hx 3
  have h4 : (0 : Rat) ≤ x ^ 4 := pow_nonneg hx 4
  have h5 : (0 : Rat) ≤ x ^ 5 := pow_nonneg hx 5
  have h6 : (0 : Rat) ≤ x ^ 6 := pow_nonneg hx 6
  linarith only [hx, h2, h3, h4, h5, h6]

theorem ratExpDenom_strictMono {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ratExpDenom a < ratExpDenom b := by
  unfold ratExpDenom
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha (le_of_lt hab) 2
  have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha (le_of_lt hab) 3
  have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha (le_of_lt hab) 4
  have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha (le_of_lt hab) 5
  have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha (le_of_lt hab) 6
  linarith only [hab, h2, h3, h4, h5, h6]

theorem ulp32_le_zpow {y : ℝ} {k : Int} (hAbs : |y| ≤ (2 : ℝ) ^ k) :
    ulp Format.binary32 y ≤ (2 : ℝ) ^ (Format.binary32.targetExponent (k + 1)) := by
  have hm := ulp_mono Format.binary32 (abs_nonneg _) hAbs
  rwa [ulp_abs, ulp_zpow] at hm

theorem ulp32_le_m21 {y : ℝ} (hAbs : |y| ≤ (2 : ℝ) ^ (2 : Int)) :
    ulp Format.binary32 y ≤ (2 : ℝ) ^ (-21 : Int) := by
  have h := ulp32_le_zpow hAbs
  have hT : Format.binary32.targetExponent ((2 : Int) + 1) = (-21 : Int) := by decide
  rwa [hT] at h

theorem ulp32_le_m23 {y : ℝ} (hAbs : |y| ≤ (2 : ℝ) ^ (0 : Int)) :
    ulp Format.binary32 y ≤ (2 : ℝ) ^ (-23 : Int) := by
  have h := ulp32_le_zpow hAbs
  have hT : Format.binary32.targetExponent ((0 : Int) + 1) = (-23 : Int) := by decide
  rwa [hT] at h

theorem ulp32_le_m24 {y : ℝ} (hAbs : |y| ≤ (2 : ℝ) ^ (-1 : Int)) :
    ulp Format.binary32 y ≤ (2 : ℝ) ^ (-24 : Int) := by
  have h := ulp32_le_zpow hAbs
  have hT : Format.binary32.targetExponent ((-1 : Int) + 1) = (-24 : Int) := by decide
  rwa [hT] at h

theorem key_le_expMax_of_nonpos {x : Binary32} (hx : x.Finite)
    (h : numerical32 x ≤ 0) : x.key ≤ 0x42b17217 := by
  have hBoundFin : (⟨0x42b17217⟩ : Binary32).Finite := by decide
  have hBoundVal : (0 : ℚ) ≤ numerical32 ⟨0x42b17217⟩ := by
    change (0 : ℚ) ≤ (1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int); norm_num
  exact (numerical32_order x ⟨0x42b17217⟩ hx hBoundFin).mp (le_trans h hBoundVal)

theorem defaultEtaLin_val : numerical32 defaultEtaLin = 5033165 / 33554432 := by
  change (1 : ℚ) * 10066330 * (2 : ℚ) ^ (-26 : Int) = 5033165 / 33554432; norm_num

theorem defaultEtaNl_val : numerical32 defaultEtaNl = 5033165 / 33554432 :=
  defaultEtaLin_val

theorem defaultEtaSparse_val : numerical32 defaultEtaSparse = 5033165 / 33554432 :=
  defaultEtaLin_val

theorem defaultEtaBias_val : numerical32 defaultEtaBias = 5368709 / 67108864 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 5368709 / 67108864; norm_num

theorem defaultBetaMin_val : numerical32 defaultBetaMin = -16 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num

theorem defaultAlphaInitLin_val : numerical32 defaultAlphaInitLin = 1 / 512 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-32 : Int) = 1 / 512; norm_num

theorem defaultAlphaInitNl_val : numerical32 defaultAlphaInitNl = 1 / 512 :=
  defaultAlphaInitLin_val

theorem defaultAlphaInitBias_val : numerical32 defaultAlphaInitBias = 1 / 16 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num

theorem defaultWeightBound_val : numerical32 defaultWeightBound = 512 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num

theorem defaultConfFactor_val : numerical32 defaultConfFactor = 4404019 / 4194304 := by
  change (1 : ℚ) * 8808038 * (2 : ℚ) ^ (-23 : Int) = 4404019 / 4194304; norm_num

theorem defaultTieWindow_val : numerical32 defaultTieWindow = 8796093 / 8796093022208 := by
  change (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) = 8796093 / 8796093022208; norm_num

theorem forWire_betaMaxLin (w : WireInterface) :
    (Config.forWire w).betaMaxLin = Portable.ln defaultEtaLin := by
  rw [Config.forWire]

theorem forWire_betaMaxNl (w : WireInterface) :
    (Config.forWire w).betaMaxNl = Portable.ln defaultEtaNl := by
  rw [Config.forWire]

theorem forWire_betaMaxBias (w : WireInterface) :
    (Config.forWire w).betaMaxBias = Portable.ln defaultEtaBias := by
  rw [Config.forWire]

theorem forWire_betaMaxOf_linear (w : WireInterface) :
    (Config.forWire w).betaMaxOf .linear = Portable.ln defaultEtaLin := by
  rw [Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]

theorem forWire_betaMaxOf_nonlinear (w : WireInterface) :
    (Config.forWire w).betaMaxOf .nonlinear = Portable.ln defaultEtaNl := by
  rw [Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]

theorem forWire_betaMaxOf_bias (w : WireInterface) :
    (Config.forWire w).betaMaxOf .bias = Portable.ln defaultEtaBias := by
  rw [Acorn.R2A2Cap.Config.betaMaxOf, Config.forWire]

theorem forWire_etaLin (w : WireInterface) :
    (Config.forWire w).etaLin = defaultEtaLin := by
  rw [Config.forWire]

theorem forWire_etaNl (w : WireInterface) :
    (Config.forWire w).etaNl = defaultEtaNl := by
  rw [Config.forWire]

theorem forWire_etaBias (w : WireInterface) :
    (Config.forWire w).etaBias = defaultEtaBias := by
  rw [Config.forWire]

theorem forWire_etaOf_linear (w : WireInterface) :
    (Config.forWire w).etaOf .linear = defaultEtaLin := by
  rw [Acorn.R2A2Cap.Config.etaOf, Config.forWire]

theorem forWire_etaOf_nonlinear (w : WireInterface) :
    (Config.forWire w).etaOf .nonlinear = defaultEtaNl := by
  rw [Acorn.R2A2Cap.Config.etaOf, Config.forWire]

theorem forWire_etaOf_bias (w : WireInterface) :
    (Config.forWire w).etaOf .bias = defaultEtaBias := by
  rw [Acorn.R2A2Cap.Config.etaOf, Config.forWire]

theorem forWire_betaMin (w : WireInterface) :
    (Config.forWire w).betaMin = defaultBetaMin := by
  rw [Config.forWire]

theorem saturate32_exact (lo hi raw : Binary32) (hlo : lo.Finite) (hhi : hi.Finite)
    (hord : numerical32 lo ≤ numerical32 hi) :
    (raw.saturate lo hi).Finite ∧
      numerical32 lo ≤ numerical32 (raw.saturate lo hi) ∧
      numerical32 (raw.saturate lo hi) ≤ numerical32 hi ∧
      (raw.less lo = true → raw.saturate lo hi = lo) ∧
      (hi.less raw = true → raw.saturate lo hi = hi) ∧
      (raw.Finite → numerical32 raw < numerical32 lo → raw.saturate lo hi = lo) ∧
      (raw.Finite → numerical32 hi < numerical32 raw → raw.saturate lo hi = hi) ∧
      (raw.Finite → numerical32 lo ≤ numerical32 raw → numerical32 raw ≤ numerical32 hi →
        raw.saturate lo hi = raw) := by
  have hordKey : lo.key ≤ hi.key := (numerical32_order lo hi hlo hhi).mp hord
  let iv : Interval32 := ⟨lo, hi, hlo, hhi, hordKey⟩
  have hC : iv.Contains (raw.saturate lo hi) := Interval32.saturate_contains iv raw
  have hLtFn : raw.less lo = true → raw.saturate lo hi = lo := by
    intro hLt
    rw [Binary32.saturate_eq_less, hLt, Bool.or_true]
    simp
  have hGtFn : hi.less raw = true → raw.saturate lo hi = hi := by
    intro hGt
    have hGt' := hGt
    rw [Binary32.less_eq_key, Binary32.finite_not_nan hi hhi] at hGt'
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hGt'
    have hNotLt : raw.less lo = false := by
      rw [Binary32.less_eq_key, hGt'.1, Binary32.finite_not_nan lo hlo]
      simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
      omega
    rw [Binary32.saturate_eq_less, hGt'.1, hNotLt, hGt]
    simp
  refine ⟨hC.1, (numerical32_order lo _ hlo hC.1).mpr hC.2.1,
    (numerical32_order _ hi hC.1 hhi).mpr hC.2.2, hLtFn, hGtFn, ?_, ?_, ?_⟩
  · intro hFin hLt
    exact hLtFn (by rw [numerical32_less raw lo hFin hlo]; exact decide_eq_true hLt)
  · intro hFin hGt
    exact hGtFn (by rw [numerical32_less hi raw hhi hFin]; exact decide_eq_true hGt)
  · intro hFin hLoR hHiR
    exact Interval32.saturate_identity iv raw
      ⟨hFin, (numerical32_order lo raw hlo hFin).mp hLoR,
        (numerical32_order raw hi hFin hhi).mp hHiR⟩

theorem project32_exact (bound raw : Binary32) (hHi : bound.Finite)
    (hLo : bound.negate.Finite) (hZeroLo : numerical32 bound.negate ≤ 0)
    (hZeroHi : 0 ≤ numerical32 bound) :
    (raw.project bound).Finite ∧
      numerical32 bound.negate ≤ numerical32 (raw.project bound) ∧
      numerical32 (raw.project bound) ≤ numerical32 bound ∧
      (raw.isNaN = true → raw.project bound = .zero) ∧
      (raw.less bound.negate = true → raw.project bound = bound.negate) ∧
      (bound.less raw = true → raw.project bound = bound) ∧
      (raw.Finite → numerical32 raw < numerical32 bound.negate →
        raw.project bound = bound.negate) ∧
      (raw.Finite → numerical32 bound < numerical32 raw → raw.project bound = bound) ∧
      (raw.Finite → numerical32 bound.negate ≤ numerical32 raw →
        numerical32 raw ≤ numerical32 bound → raw.project bound = raw) := by
  have hordKey : bound.negate.key ≤ bound.key :=
    (numerical32_order bound.negate bound hLo hHi).mp (le_trans hZeroLo hZeroHi)
  have hzFin : Binary32.zero.Finite := by decide
  have hzVal : numerical32 Binary32.zero = 0 := by decide
  let iv : Interval32 := ⟨bound.negate, bound, hLo, hHi, hordKey⟩
  let sym : Symmetric32 :=
    ⟨iv, rfl, ⟨hzFin,
      (numerical32_order bound.negate .zero hLo hzFin).mp (by rwa [hzVal]),
      (numerical32_order .zero bound hzFin hHi).mp (by rwa [hzVal])⟩⟩
  have hC : iv.Contains (raw.project bound) := Symmetric32.symmetric_project_contains sym raw
  have hLtFn : raw.less bound.negate = true → raw.project bound = bound.negate := by
    intro hLt
    have hLt' := hLt
    rw [Binary32.less_eq_key, Binary32.finite_not_nan bound.negate hLo] at hLt'
    simp only [Bool.not_false, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hLt'
    have hNotGt : bound.less raw = false := by
      rw [Binary32.less_eq_key, Binary32.finite_not_nan bound hHi, hLt'.1]
      simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
      omega
    unfold Binary32.project
    rw [hLt'.1, hNotGt, hLt]
    simp
  have hGtFn : bound.less raw = true → raw.project bound = bound := by
    intro hGt
    have hGt' := hGt
    rw [Binary32.less_eq_key, Binary32.finite_not_nan bound hHi] at hGt'
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hGt'
    unfold Binary32.project
    rw [hGt'.1, hGt]
    simp
  refine ⟨hC.1, (numerical32_order bound.negate _ hLo hC.1).mpr hC.2.1,
    (numerical32_order _ bound hC.1 hHi).mpr hC.2.2,
    fun hNaN => by unfold Binary32.project; rw [hNaN]; rfl,
    hLtFn, hGtFn, ?_, ?_, ?_⟩
  · intro hFin hLt
    exact hLtFn (by rw [numerical32_less raw bound.negate hFin hLo]; exact decide_eq_true hLt)
  · intro hFin hGt
    exact hGtFn (by rw [numerical32_less bound raw hHi hFin]; exact decide_eq_true hGt)
  · intro hFin hLoR hHiR
    exact Symmetric32.symmetric_project_identity sym raw
      ⟨hFin, (numerical32_order bound.negate raw hLo hFin).mp hLoR,
        (numerical32_order raw bound hFin hHi).mp hHiR⟩

theorem mul32_in_unit (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (haB : -1 ≤ numerical32 a ∧ numerical32 a ≤ 1)
    (hbB : -1 ≤ numerical32 b ∧ numerical32 b ≤ 1) :
    (a.mul b).Finite ∧ -1 ≤ numerical32 (a.mul b) ∧ numerical32 (a.mul b) ≤ 1 := by
  have hAbsProd : |numerical32 a * numerical32 b| ≤ 1 := by
    rw [abs_mul]
    have h1 := mul_le_mul (abs_le.mpr haB) (abs_le.mpr hbB) (abs_nonneg _) zero_le_one
    rwa [mul_one] at h1
  have hProd : -1 ≤ numerical32 a * numerical32 b ∧ numerical32 a * numerical32 b ≤ 1 :=
    abs_le.mp hAbsProd
  have hAbs : |numerical32 a * numerical32 b| ≤ 512 := hAbsProd.trans (by norm_num)
  have hFin := (AcornVerif.CurrentRounding.binary32_rounded_mul a b ha hb hAbs).1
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

theorem mul32_zero_left (b : Binary32) (hb : b.Finite) :
    (Binary32.zero.mul b).Finite ∧ numerical32 (Binary32.zero.mul b) = 0 := by
  have hzFin : Binary32.zero.Finite := by decide
  have hzVal : numerical32 Binary32.zero = 0 := by decide
  have hAbs : |numerical32 Binary32.zero * numerical32 b| ≤ 512 := by
    rw [hzVal, zero_mul, abs_zero]; norm_num
  have hFin := (AcornVerif.CurrentRounding.binary32_rounded_mul .zero b hzFin hb hAbs).1
  have hRne := binary32_mul_roundNearestEven .zero b hzFin hb hFin
  rw [hzVal, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hRne
  exact ⟨hFin, Rat.cast_eq_zero.mp hRne⟩

theorem mul32_zero_right (a : Binary32) (ha : a.Finite) :
    (a.mul Binary32.zero).Finite ∧ numerical32 (a.mul Binary32.zero) = 0 := by
  have hzFin : Binary32.zero.Finite := by decide
  have hzVal : numerical32 Binary32.zero = 0 := by decide
  have hAbs : |numerical32 a * numerical32 Binary32.zero| ≤ 512 := by
    rw [hzVal, mul_zero, abs_zero]; norm_num
  have hFin := (AcornVerif.CurrentRounding.binary32_rounded_mul a .zero ha hzFin hAbs).1
  have hRne := binary32_mul_roundNearestEven a .zero ha hzFin hFin
  rw [hzVal, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hRne
  exact ⟨hFin, Rat.cast_eq_zero.mp hRne⟩

theorem mul32_zero_val_left (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hz : numerical32 a = 0) :
    (a.mul b).Finite ∧ numerical32 (a.mul b) = 0 := by
  have hAbs : |numerical32 a * numerical32 b| ≤ 512 := by
    rw [hz, zero_mul, abs_zero]; norm_num
  have hFin := (AcornVerif.CurrentRounding.binary32_rounded_mul a b ha hb hAbs).1
  have hRne := binary32_mul_roundNearestEven a b ha hb hFin
  rw [hz, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hRne
  exact ⟨hFin, Rat.cast_eq_zero.mp hRne⟩

theorem mul32_zero_val_right (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hz : numerical32 b = 0) :
    (a.mul b).Finite ∧ numerical32 (a.mul b) = 0 := by
  have hAbs : |numerical32 a * numerical32 b| ≤ 512 := by
    rw [hz, mul_zero, abs_zero]; norm_num
  have hFin := (AcornVerif.CurrentRounding.binary32_rounded_mul a b ha hb hAbs).1
  have hRne := binary32_mul_roundNearestEven a b ha hb hFin
  rw [hz, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hRne
  exact ⟨hFin, Rat.cast_eq_zero.mp hRne⟩

end Internal

theorem ratExp_pos (β : Rat) : 0 < ratExp β := by
  unfold ratExp
  by_cases h : β ≤ 0
  · rw [ite_eq_left h]
    have hd : (0 : Rat) < ratExpDenom (-β) :=
      lt_of_lt_of_le zero_lt_one (Internal.ratExpDenom_ge_one (x := -β) (neg_nonneg.mpr h))
    exact div_pos one_pos hd
  · rw [ite_eq_right h]; linarith only [h]

theorem ratExp_strictMono {β₁ β₂ : Rat} (h : β₁ < β₂) : ratExp β₁ < ratExp β₂ := by
  unfold ratExp
  by_cases h2 : β₂ ≤ 0
  · have h1 : β₁ ≤ 0 := le_trans (le_of_lt h) h2
    rw [ite_eq_left h1, ite_eq_left h2]
    have hd2 : (0 : Rat) < ratExpDenom (-β₂) :=
      lt_of_lt_of_le zero_lt_one (Internal.ratExpDenom_ge_one (x := -β₂) (neg_nonneg.mpr h2))
    have hlt : ratExpDenom (-β₂) < ratExpDenom (-β₁) :=
      Internal.ratExpDenom_strictMono (neg_nonneg.mpr h2) (neg_lt_neg h)
    exact one_div_lt_one_div_of_lt hd2 hlt
  · by_cases h1 : β₁ ≤ 0
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hd1 : (1 : Rat) ≤ ratExpDenom (-β₁) :=
        Internal.ratExpDenom_ge_one (neg_nonneg.mpr h1)
      have hle1 : (1 : Rat) / ratExpDenom (-β₁) ≤ 1 :=
        (div_le_one (lt_of_lt_of_le zero_lt_one hd1)).mpr hd1
      linarith only [h2, hle1]
    · rw [ite_eq_right h1, ite_eq_right h2]; linarith only [h]

theorem ratExp_zero : ratExp 0 = 1 := by
  unfold ratExp ratExpDenom; norm_num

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

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨b, hb, hEq⟩
    exact hnd.1 (hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hEq ▸ hb)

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
    refine nodup_map_of_inj_on List.nodup_range ?_
    intro k1 hk1 k2 hk2 hEq
    simp only [List.mem_range] at hk1 hk2
    have hOrd : ∀ a b, a < obsDim → b < obsDim → a ≤ b →
        (u * 17 + a * 5) % obsDim = (u * 17 + b * 5) % obsDim → a = b := by
      intro a b ha hb hab hMod
      have hDvd : Dvd.dvd obsDim (5 * (b - a)) := by
        refine ⟨(u * 17 + b * 5) / obsDim - (u * 17 + a * 5) / obsDim, ?_⟩
        have h1 := Nat.div_add_mod (u * 17 + a * 5) obsDim
        have h2 := Nat.div_add_mod (u * 17 + b * 5) obsDim
        rw [Nat.mul_sub_left_distrib 5, Nat.mul_sub_left_distrib obsDim]
        omega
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

private theorem clampNonneg32_props (x : Binary32) :
    (clampNonneg32 x).Finite ∧
      0 ≤ numerical32 (clampNonneg32 x) ∧
      ((¬ x.Finite ∨ numerical32 x ≤ 0) → numerical32 (clampNonneg32 x) = 0) ∧
      (x.Finite → 0 ≤ numerical32 x → clampNonneg32 x = x) := by
  have hxf := admit32_finite x
  have hzf : Binary32.zero.Finite := by decide
  have hzv : numerical32 Binary32.zero = 0 := by decide
  have hUnf : clampNonneg32 x = if numerical32 (admit32 x) < 0 then .zero else admit32 x := by
    unfold clampNonneg32
    dsimp only
    rw [numerical32_less (admit32 x) .zero hxf hzf, hzv]
    simp only [decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hUnf]
    by_cases h : numerical32 (admit32 x) < 0
    · rw [ite_eq_left h]; exact hzf
    · rw [ite_eq_right h]; exact hxf
  · rw [hUnf]
    by_cases h : numerical32 (admit32 x) < 0
    · rw [ite_eq_left h, hzv]
    · rw [ite_eq_right h]; exact not_lt.mp h
  · intro hNp
    rw [hUnf]
    rcases hNp with hNf | hLe0
    · rw [admit32_of_not_finite x hNf, hzv]
      simp [hzv]
    · by_cases hxFin : x.Finite
      · rw [admit32_of_finite x hxFin]
        by_cases hLt : numerical32 x < 0
        · rw [ite_eq_left hLt, hzv]
        · rw [ite_eq_right hLt]; linarith only [hLe0, hLt]
      · rw [admit32_of_not_finite x hxFin, hzv]
        simp [hzv]
  · intro hxFin hGe0
    rw [hUnf, admit32_of_finite x hxFin, ite_eq_right (not_lt.mpr hGe0)]

theorem perturbationUtil32_props (σ ws : Binary32) :
    (perturbationUtil32 σ ws).Finite ∧
      0 ≤ numerical32 (perturbationUtil32 σ ws) ∧
      ((¬ σ.Finite ∨ numerical32 σ ≤ 0 ∨ ¬ ws.Finite ∨ numerical32 ws ≤ 0) →
        numerical32 (perturbationUtil32 σ ws) = 0) ∧
      (σ.Finite → 0 ≤ numerical32 σ → ws.Finite → 0 ≤ numerical32 ws → (σ.mul ws).Finite →
        (numerical32 (perturbationUtil32 σ ws) : ℝ) =
          roundNearestEven Format.binary32 ((numerical32 σ : ℝ) * (numerical32 ws : ℝ))) := by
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
        (mul_nonneg (Rat.cast_nonneg.mpr hσ.2.1) (Rat.cast_nonneg.mpr hws.2.1))
    · rw [admit32_of_not_finite _ hFin]
      decide
  refine ⟨admit32_finite _, hNonneg, ?_, ?_⟩
  · intro hZero
    unfold perturbationUtil32
    rcases hZero with hσNf | hσLe | hwsNf | hwsLe
    · have hm := Internal.mul32_zero_val_left (clampNonneg32 σ) (clampNonneg32 ws) hσ.1 hws.1
        (hσ.2.2.1 (Or.inl hσNf))
      rw [admit32_of_finite _ hm.1]; exact hm.2
    · have hm := Internal.mul32_zero_val_left (clampNonneg32 σ) (clampNonneg32 ws) hσ.1 hws.1
        (hσ.2.2.1 (Or.inr hσLe))
      rw [admit32_of_finite _ hm.1]; exact hm.2
    · have hm := Internal.mul32_zero_val_right (clampNonneg32 σ) (clampNonneg32 ws) hσ.1 hws.1
        (hws.2.2.1 (Or.inl hwsNf))
      rw [admit32_of_finite _ hm.1]; exact hm.2
    · have hm := Internal.mul32_zero_val_right (clampNonneg32 σ) (clampNonneg32 ws) hσ.1 hws.1
        (hws.2.2.1 (Or.inr hwsLe))
      rw [admit32_of_finite _ hm.1]; exact hm.2
  · intro hσFin hσ0 hwsFin hws0 hMulFin
    unfold perturbationUtil32
    rw [hσ.2.2.2 hσFin hσ0, hws.2.2.2 hwsFin hws0, admit32_of_finite _ hMulFin]
    exact binary32_mul_roundNearestEven σ ws hσFin hwsFin hMulFin

theorem perturbationUtil32_mono :
    (∀ σ₁ σ₂ ws : Binary32, σ₁.Finite → σ₂.Finite → ws.Finite →
      0 ≤ numerical32 σ₁ → numerical32 σ₁ ≤ numerical32 σ₂ → 0 ≤ numerical32 ws →
      (σ₁.mul ws).Finite → (σ₂.mul ws).Finite →
      numerical32 (perturbationUtil32 σ₁ ws) ≤ numerical32 (perturbationUtil32 σ₂ ws)) ∧
    (∀ σ ws₁ ws₂ : Binary32, σ.Finite → ws₁.Finite → ws₂.Finite →
      0 ≤ numerical32 σ → 0 ≤ numerical32 ws₁ → numerical32 ws₁ ≤ numerical32 ws₂ →
      (σ.mul ws₁).Finite → (σ.mul ws₂).Finite →
      numerical32 (perturbationUtil32 σ ws₁) ≤ numerical32 (perturbationUtil32 σ ws₂)) ∧
    (∀ σ₁ σ₂ ws : Binary32, σ₁.Finite → σ₂.Finite → ws.Finite →
      0 ≤ numerical32 σ₁ → numerical32 σ₁ < numerical32 σ₂ → 0 < numerical32 ws →
      (σ₁.mul ws).Finite → (σ₂.mul ws).Finite →
      ulp Format.binary32 ((numerical32 σ₂ : ℝ) * (numerical32 ws : ℝ)) <
        ((numerical32 σ₂ : ℝ) - (numerical32 σ₁ : ℝ)) * (numerical32 ws : ℝ) →
      numerical32 (perturbationUtil32 σ₁ ws) < numerical32 (perturbationUtil32 σ₂ ws)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ₁ σ₂ ws h1 h2 hw h10 h12 hw0 hm1 hm2
    apply (Rat.cast_le (K := ℝ)).mp
    rw [(perturbationUtil32_props σ₁ ws).2.2.2 h1 h10 hw hw0 hm1,
      (perturbationUtil32_props σ₂ ws).2.2.2 h2 (le_trans h10 h12) hw hw0 hm2]
    exact roundNearestEven_mono Format.binary32
      (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr h12) (Rat.cast_nonneg.mpr hw0))
  · intro σ ws₁ ws₂ hσ h1 h2 hσ0 h10 h12 hm1 hm2
    apply (Rat.cast_le (K := ℝ)).mp
    rw [(perturbationUtil32_props σ ws₁).2.2.2 hσ hσ0 h1 h10 hm1,
      (perturbationUtil32_props σ ws₂).2.2.2 hσ hσ0 h2 (le_trans h10 h12) hm2]
    exact roundNearestEven_mono Format.binary32
      (mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr h12) (Rat.cast_nonneg.mpr hσ0))
  · intro σ₁ σ₂ ws h1 h2 hw h10 h12 hw0 hm1 hm2 hGap
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [(perturbationUtil32_props σ₁ ws).2.2.2 h1 h10 hw (le_of_lt hw0) hm1,
      (perturbationUtil32_props σ₂ ws).2.2.2 h2 (le_trans h10 (le_of_lt h12)) hw (le_of_lt hw0) hm2]
    let x : ℝ := (numerical32 σ₁ : ℝ) * (numerical32 ws : ℝ)
    let y : ℝ := (numerical32 σ₂ : ℝ) * (numerical32 ws : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg (Rat.cast_nonneg.mpr h10) (Rat.cast_nonneg.mpr (le_of_lt hw0))
    have hxy : x ≤ y := mul_le_mul_of_nonneg_right
      ((Rat.cast_le (K := ℝ)).mpr (le_of_lt h12)) (Rat.cast_nonneg.mpr (le_of_lt hw0))
    have hUlp := ulp_mono Format.binary32 hx0 hxy
    have hEx := (abs_le.mp (roundNearestEven_half_ulp Format.binary32 x)).2
    have hEy := (abs_le.mp (roundNearestEven_half_ulp Format.binary32 y)).1
    have hDiff : y - x = ((numerical32 σ₂ : ℝ) - (numerical32 σ₁ : ℝ)) * (numerical32 ws : ℝ) := by
      dsimp only [x, y]; ring
    linarith only [hGap, hUlp, hEx, hEy, hDiff]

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
    let raw := (admit32 wb).add ((admit32 fm).mul (admit32 wu))
    let res := biasTransfer32 cfg wb fm wu
    res.Finite ∧
      -numerical32 cfg.weightBound ≤ numerical32 res ∧
      numerical32 res ≤ numerical32 cfg.weightBound ∧
      (raw.isNaN = true → res = .zero) ∧
      (raw.less cfg.weightBound.negate = true → res = cfg.weightBound.negate) ∧
      (cfg.weightBound.less raw = true → res = cfg.weightBound) ∧
      (raw.Finite → numerical32 raw < -numerical32 cfg.weightBound → res = cfg.weightBound.negate) ∧
      (raw.Finite → numerical32 cfg.weightBound < numerical32 raw → res = cfg.weightBound) ∧
      (raw.Finite → -numerical32 cfg.weightBound ≤ numerical32 raw →
        numerical32 raw ≤ numerical32 cfg.weightBound → res = raw) := by
  intro cfg raw res
  have hHiFin : cfg.weightBound.Finite := by change defaultWeightBound.Finite; decide
  have hLoFin : cfg.weightBound.negate.Finite := by change defaultWeightBound.negate.Finite; decide
  have hHiVal : numerical32 cfg.weightBound = 512 := Internal.defaultWeightBound_val
  have hLoVal : numerical32 cfg.weightBound.negate = -512 := by
    change numerical32 defaultWeightBound.negate = -512
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hNegEq : numerical32 cfg.weightBound.negate = -numerical32 cfg.weightBound := by
    rw [hLoVal, hHiVal]
  have hPr := Internal.project32_exact cfg.weightBound raw hHiFin hLoFin
    (by linarith only [hLoVal]) (by linarith only [hHiVal])
  rw [hNegEq] at hPr
  exact hPr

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
      rw [Internal.defaultTieWindow_val]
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

private theorem abs32_finite (x : Binary32) (hx : x.Finite) : (abs32 x).Finite := by
  unfold abs32
  change ((x.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat < 0x7f800000
  have ha : ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff := rfl
  rw [UInt32.and_assoc, ha]
  exact hx

private theorem abs32_sign_zero (x : Binary32) :
    Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) (abs32 x).bits.toBitVec =
      0#1 := by
  apply BitVec.eq_of_toNat_eq
  unfold abs32
  change ((x.bits &&& 0x7fffffff).toNat >>> 31) % 2 = 0
  have hm : (x.bits &&& 0x7fffffff).toNat < 2 ^ 31 := Binary32.magnitude_lt x
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hm]

theorem abs32_finite_and_val (x : Binary32) (hx : x.Finite) :
    (abs32 x).Finite ∧ numerical32 (abs32 x) = |numerical32 x| := by
  have hFin := abs32_finite x hx
  refine ⟨hFin, ?_⟩
  rw [numerical32_units (abs32 x) hFin, numerical32_units x hx, abs32_sign_zero]
  have hSign0 : Float.Model.UnpackedFloat.Sign.ofBitVec 0#1 = .positive := rfl
  rw [hSign0]
  have hMag : Conversion.magnitudeUnits32 (abs32 x) = Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32 Binary32.magnitude abs32
    have ha : ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff := rfl
    rw [UInt32.and_assoc, ha]
  rw [hMag]
  have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num : (0 : ℚ) < 2) _
  have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_nonneg (Nat.cast_nonneg _) hPowPos.le
  cases Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) x.bits.toBitVec) with
  | positive =>
    rw [signCoefficient, one_mul, abs_of_nonneg hnn]
  | negative =>
    rw [signCoefficient, signCoefficient, neg_mul, one_mul, neg_mul, abs_neg, abs_of_nonneg hnn]

private theorem binary32_sub_finite_of_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hBound : |numerical32 a - numerical32 b| ≤ 512) : (a.sub b).Finite := by
  have ln := (canonical32 a ha).2.1
  have rn := (canonical32 b hb).2.1
  have hOp := AcornVerif.CurrentOperations.model_sub_dyadic_local
    Format.binary32 (decoded32 a) (decoded32 b) ln rn 9
    (by
      have h9 : (2 : ℚ) ^ (9 : Int) = 512 := by norm_num
      rw [h9]
      exact hBound)
  have hErr : |unpackedValue
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
      (numerical32 a - numerical32 b)| ≤ 1 := by
    have hR : (2 : ℚ) ^ (max ((9 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent) / 2 ≤ 1 := by
      norm_num [Format.mantissaBits, Format.minExponent]
    exact hOp.2.trans hR
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 10
      (by decide)
    have hTri := abs_add_le
      (unpackedValue
        (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
        (numerical32 a - numerical32 b)) (numerical32 a - numerical32 b)
    rw [sub_add_cancel] at hTri
    have h10 : (2 : ℚ) ^ (10 : Int) = 1024 := by norm_num
    rw [h10]
    linarith only [hTri, hErr, hBound]
  have hDec : decoded32 (a.sub b) =
      Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b) := by
    change Float.Model.UnpackedFloat.unpack Format.binary32
      (Float.Model.UnpackedFloat.pack Format.binary32
        (Float.Model.UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits a.bits).unpack
          (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite _).mp (by rw [hDec]; exact model_normalized_finite _ _ hOp.1)

theorem maxEmaUpdate_props (lv oneMinusLv vOld mag : Binary32) :
    let res := maxEmaUpdate defaultR2A2CapOps lv oneMinusLv vOld mag
    res.Finite ∧
      0 ≤ numerical32 res ∧
      numerical32 (abs32 (admit32 mag)) ≤ numerical32 res ∧
      (mag.Finite → |numerical32 mag| ≤ numerical32 res) ∧
      (mag.Finite → 0 ≤ numerical32 mag → numerical32 mag ≤ numerical32 res) ∧
      (lv.Finite → oneMinusLv.Finite →
        numerical32 (maxEmaUpdate defaultR2A2CapOps lv oneMinusLv .zero .zero) = 0) ∧
      maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero .zero = .zero := by
  let m := abs32 (admit32 mag)
  let vDec := admit32 ((oneMinusLv.mul (admit32 vOld)).add (lv.mul m))
  have hm := abs32_finite_and_val (admit32 mag) (admit32_finite mag)
  have hmNonneg : 0 ≤ numerical32 m := by
    dsimp only [m]; rw [hm.2]; exact abs_nonneg _
  have hvFin : vDec.Finite := admit32_finite _
  have hResEq : maxEmaUpdate defaultR2A2CapOps lv oneMinusLv vOld mag =
      if vDec.less m then m else vDec := rfl
  have hResFin : (maxEmaUpdate defaultR2A2CapOps lv oneMinusLv vOld mag).Finite := by
    rw [hResEq]
    split
    · exact hm.1
    · exact hvFin
  have hDom :
      numerical32 m ≤ numerical32 (maxEmaUpdate defaultR2A2CapOps lv oneMinusLv vOld mag) := by
    rw [hResEq, numerical32_less vDec m hvFin hm.1]
    by_cases hLt : numerical32 vDec < numerical32 m
    · simp [hLt]
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact not_lt.mp hLt
  refine ⟨hResFin, le_trans hmNonneg hDom, hDom, ?_, ?_, ?_, by decide⟩
  · intro hMagFin
    have hmEq : numerical32 m = |numerical32 mag| := by
      dsimp only [m]
      rw [hm.2, admit32_of_finite mag hMagFin]
    rwa [← hmEq]
  · intro hMagFin hMagNonneg
    have hmEq : numerical32 m = numerical32 mag := by
      dsimp only [m]
      rw [hm.2, admit32_of_finite mag hMagFin, abs_of_nonneg hMagNonneg]
    rwa [← hmEq]
  · intro hLvFin hOneMinusFin
    have hAd0 : admit32 .zero = .zero := by decide
    have hAbs0 : abs32 .zero = .zero := by decide
    have hZFin : Binary32.zero.Finite := by decide
    have hZVal : numerical32 Binary32.zero = 0 := by decide
    have hM1 := Internal.mul32_zero_right oneMinusLv hOneMinusFin
    have hM2 := Internal.mul32_zero_right lv hLvFin
    have hAddAbs : |numerical32 (oneMinusLv.mul .zero) + numerical32 (lv.mul .zero)| ≤
        8589934592 := by
      rw [hM1.2, hM2.2, add_zero, abs_zero]; norm_num
    have hAddFin := (binary32_rounded_add _ _ hM1.1 hM2.1 hAddAbs).1
    have hAddRne := binary32_add_roundNearestEven _ _ hM1.1 hM2.1 hAddFin
    rw [hM1.2, hM2.2, Rat.cast_zero, add_zero, roundNearestEven_zero] at hAddRne
    have hAddVal : numerical32 ((oneMinusLv.mul .zero).add (lv.mul .zero)) = 0 :=
      Rat.cast_eq_zero.mp hAddRne
    unfold maxEmaUpdate
    change numerical32
      (let m0 := abs32 (admit32 .zero)
       let vd := admit32 ((oneMinusLv.mul (admit32 .zero)).add (lv.mul m0))
       if vd.less m0 then m0 else vd) = 0
    dsimp only
    rw [hAd0, hAbs0, admit32_of_finite _ hAddFin, numerical32_less _ .zero hAddFin hZFin,
      hAddVal, hZVal]
    simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hAddVal

theorem maxEmaNorm_props (normMin g vNew : Binary32) :
    let res := maxEmaNorm defaultR2A2CapOps normMin g vNew
    res.Finite ∧
      -1 ≤ numerical32 res ∧
      numerical32 res ≤ 1 ∧
      (vNew.less normMin = true → res = .zero) ∧
      (vNew.Finite → normMin.Finite → numerical32 vNew < numerical32 normMin → res = .zero) := by
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  have hNegOneFin : Binary32.one.negate.Finite := by decide
  have hOneFin : Binary32.one.Finite := by decide
  have hNegOneVal : numerical32 Binary32.one.negate = -1 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  have hOneVal : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
  have hSat := Internal.saturate32_exact Binary32.one.negate Binary32.one
    (admit32 (g.div vNew)) hNegOneFin hOneFin (by rw [hNegOneVal, hOneVal]; norm_num)
  rw [hNegOneVal, hOneVal] at hSat
  dsimp only
  by_cases hLt : vNew.less normMin = true
  · have hEq : maxEmaNorm defaultR2A2CapOps normMin g vNew = .zero := by
      unfold maxEmaNorm; simp [hLt]
    rw [hEq]
    exact ⟨hZFin, by rw [hZVal]; norm_num, by rw [hZVal]; norm_num, fun _ => rfl,
      fun _ _ _ => rfl⟩
  · have hLtF : vNew.less normMin = false := Bool.eq_false_iff.mpr hLt
    have hEq : maxEmaNorm defaultR2A2CapOps normMin g vNew =
        (admit32 (g.div vNew)).saturate Binary32.one.negate Binary32.one := by
      unfold maxEmaNorm; simp [hLtF]; rfl
    rw [hEq]
    refine ⟨hSat.1, hSat.2.1, hSat.2.2.1, fun h => absurd h hLt, ?_⟩
    intro hv hn hNum
    rw [numerical32_less vNew normMin hv hn] at hLtF
    exact absurd (decide_eq_true hNum) (by rw [hLtF]; decide)

theorem applyRewNorm_props (cfg : Config) (sigmaR r : Binary32) :
    let res := applyRewNorm defaultR2A2CapOps cfg sigmaR r
    (abs32 r == .zero → res = (sigmaR, .zero)) ∧
    ((r = .zero ∨ r = ⟨0x80000000⟩) → res = (sigmaR, .zero)) ∧
    (sigmaR.Finite → res.1.Finite) ∧
    (abs32 r ≠ .zero → res.1.Finite ∧ 0 ≤ numerical32 res.1) ∧
    res.2.Finite ∧
    -1 ≤ numerical32 res.2 ∧
    numerical32 res.2 ≤ 1 := by
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  dsimp only
  by_cases hEq : (abs32 r == .zero) = true
  · have hRes : applyRewNorm defaultR2A2CapOps cfg sigmaR r = (sigmaR, .zero) := by
      unfold applyRewNorm; simp [hEq]
    rw [hRes]
    have hAbsEq : abs32 r = .zero := beq_iff_eq.mp hEq
    exact ⟨fun _ => rfl, fun _ => rfl, fun h => h, fun hNe => absurd hAbsEq hNe,
      hZFin, by rw [hZVal]; norm_num, by rw [hZVal]; norm_num⟩
  · have hEqF : (abs32 r == .zero) = false := Bool.eq_false_iff.mpr hEq
    let s' := maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV sigmaR (abs32 r)
    have hRes : applyRewNorm defaultR2A2CapOps cfg sigmaR r =
        (s', maxEmaNorm defaultR2A2CapOps cfg.normMin r s') := by
      unfold applyRewNorm; simp [hEqF, s']
    rw [hRes]
    have hUpd := maxEmaUpdate_props cfg.lambdaV cfg.oneMinusLambdaV sigmaR (abs32 r)
    have hNrm := maxEmaNorm_props cfg.normMin r s'
    refine ⟨fun h => absurd h hEq, ?_, fun _ => hUpd.1, fun _ => ⟨hUpd.1, hUpd.2.1⟩,
      hNrm.1, hNrm.2.1, hNrm.2.2.1⟩
    intro hZ
    rcases hZ with rfl | rfl
    · have h0 : (abs32 Binary32.zero == Binary32.zero) = true := by decide
      exact absurd h0 hEq
    · have h0 : (abs32 ⟨0x80000000⟩ == Binary32.zero) = true := by decide
      exact absurd h0 hEq

theorem applyRewNorm_unit_from_zero (w : WireInterface) :
    applyRewNorm defaultR2A2CapOps (Config.forWire w) .zero Binary32.one =
      (Binary32.one, Binary32.one) ∧
    applyRewNorm defaultR2A2CapOps (Config.forWire w) .zero Binary32.one.negate =
      (Binary32.one, Binary32.one.negate) := by
  have hPos :
      (let ar := abs32 Binary32.one
       if ar == .zero then (Binary32.zero, Binary32.zero)
       else
         let s' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero ar
         (s', maxEmaNorm defaultR2A2CapOps defaultNormMin Binary32.one s')) =
      (Binary32.one, Binary32.one) := by decide
  have hNeg :
      (let ar := abs32 Binary32.one.negate
       if ar == .zero then (Binary32.zero, Binary32.zero)
       else
         let s' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero ar
         (s', maxEmaNorm defaultR2A2CapOps defaultNormMin Binary32.one.negate s')) =
      (Binary32.one, Binary32.one.negate) := by decide
  exact ⟨hPos, hNeg⟩

theorem computeDb_props (cfg : Config) (td xi hi vOld : Binary32) :
    let res := computeDb defaultR2A2CapOps cfg td xi hi vOld
    (abs32 xi == .zero → res = (vOld, .zero)) ∧
    ((xi = .zero ∨ xi = ⟨0x80000000⟩) → res = (vOld, .zero)) ∧
    res.2.Finite ∧
    (vOld.Finite → res.1.Finite) ∧
    (abs32 xi ≠ .zero → res.1.Finite ∧ 0 ≤ numerical32 res.1) := by
  have hZFin : Binary32.zero.Finite := by decide
  dsimp only
  by_cases hEq : (abs32 xi == .zero) = true
  · have hRes : computeDb defaultR2A2CapOps cfg td xi hi vOld = (vOld, .zero) := by
      unfold computeDb; simp [hEq]
    rw [hRes]
    have hAbsEq : abs32 xi = .zero := beq_iff_eq.mp hEq
    exact ⟨fun _ => rfl, fun _ => rfl, hZFin, fun h => h, fun hNe => absurd hAbsEq hNe⟩
  · have hEqF : (abs32 xi == .zero) = false := Bool.eq_false_iff.mpr hEq
    let g := admit32 ((td.mul xi).mul hi)
    let vNew := maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV vOld (abs32 g)
    let u := maxEmaNorm defaultR2A2CapOps cfg.normMin g vNew
    let lin := admit32 (cfg.metaStep.mul u)
    let dB := admit32 (lin.sub (admit32 (cfg.itoKappa.mul (lin.mul lin))))
    have hRes : computeDb defaultR2A2CapOps cfg td xi hi vOld = (vNew, dB) := by
      unfold computeDb
      rw [ite_eq_right hEq]
      rfl
    rw [hRes]
    have hUpd := maxEmaUpdate_props cfg.lambdaV cfg.oneMinusLambdaV vOld (abs32 g)
    refine ⟨fun h => absurd h hEq, ?_, admit32_finite _, fun _ => hUpd.1,
      fun _ => ⟨hUpd.1, hUpd.2.1⟩⟩
    intro hZ
    rcases hZ with rfl | rfl
    · have h0 : (abs32 Binary32.zero == Binary32.zero) = true := by decide
      exact absurd h0 hEq
    · have h0 : (abs32 ⟨0x80000000⟩ == Binary32.zero) = true := by decide
      exact absurd h0 hEq

theorem computeDb_default_ito_bounded (w : WireInterface) (td xi hi vOld : Binary32) :
    let cfg := Config.forWire w
    let res := computeDb defaultR2A2CapOps cfg td xi hi vOld
    let g := admit32 ((td.mul xi).mul hi)
    let vNew := maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV vOld (abs32 g)
    let u := maxEmaNorm defaultR2A2CapOps cfg.normMin g vNew
    let lin := defaultMetaStep.mul u
    let ito := defaultItoKappa.mul (lin.mul lin)
    res.2.Finite ∧
      |numerical32 res.2| ≤ 1 / 10 ∧
      (abs32 xi ≠ .zero →
        lin.Finite ∧ (lin.mul lin).Finite ∧ ito.Finite ∧ (lin.sub ito).Finite ∧
        res.2 = lin.sub ito ∧ numerical32 res.2 ≤ numerical32 lin) := by
  intro cfg res g vNew u lin ito
  have hZFin : Binary32.zero.Finite := by decide
  have hZVal : numerical32 Binary32.zero = 0 := by decide
  have hMsFin : defaultMetaStep.Finite := by decide
  have hMsVal : numerical32 defaultMetaStep = 5368709 / 67108864 := by
    change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 5368709 / 67108864; norm_num
  have hKapFin : defaultItoKappa.Finite := by decide
  have hKapVal : numerical32 defaultItoKappa = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  have hU := maxEmaNorm_props cfg.normMin g vNew
  have hUAbs : |numerical32 u| ≤ 1 := abs_le.mpr ⟨hU.2.1, hU.2.2.1⟩
  have hLinProdAbs : |numerical32 defaultMetaStep * numerical32 u| ≤ 5368709 / 67108864 := by
    rw [abs_mul, hMsVal, abs_of_nonneg (by norm_num)]
    nlinarith
  have hLinFin : lin.Finite :=
    (binary32_rounded_mul defaultMetaStep u hMsFin hU.1
      (le_trans hLinProdAbs (by norm_num))).1
  have hLinRel := binary32_mul_relative defaultMetaStep u hMsFin hU.1 hLinFin
  have hLinAbs : |numerical32 lin| ≤ 9 / 100 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical32 lin)
      (numerical32 defaultMetaStep * numerical32 u)
    have hSmall : (1 : ℚ) / 2 ^ 24 * (5368709 / 67108864) + 1 / 2 ^ 150 ≤ 1 / 10000 := by
      norm_num
    have hMulLe : (1 : ℚ) / 2 ^ 24 * |numerical32 defaultMetaStep * numerical32 u| ≤
        (1 : ℚ) / 2 ^ 24 * (5368709 / 67108864) :=
      mul_le_mul_of_nonneg_left hLinProdAbs (by norm_num)
    linarith only [hTri, hLinRel, hMulLe, hSmall, hLinProdAbs]
  have hSqProdAbs : |numerical32 lin * numerical32 lin| ≤ 81 / 10000 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (numerical32 lin)]
  have hSqFin : (lin.mul lin).Finite :=
    (binary32_rounded_mul lin lin hLinFin hLinFin (le_trans hSqProdAbs (by norm_num))).1
  have hSqNonneg : 0 ≤ numerical32 (lin.mul lin) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary32_mul_roundNearestEven lin lin hLinFin hLinFin hSqFin]
    exact roundNearestEven_nonneg Format.binary32 (mul_self_nonneg _)
  have hSqRel := binary32_mul_relative lin lin hLinFin hLinFin hSqFin
  have hSqLe : numerical32 (lin.mul lin) ≤ 9 / 1000 := by
    have hTri := (abs_le.mp hSqRel).2
    have hSmall : (1 : ℚ) / 2 ^ 24 * (81 / 10000) + 1 / 2 ^ 150 ≤ 1 / 10000 := by norm_num
    have hMulLe : (1 : ℚ) / 2 ^ 24 * |numerical32 lin * numerical32 lin| ≤
        (1 : ℚ) / 2 ^ 24 * (81 / 10000) :=
      mul_le_mul_of_nonneg_left hSqProdAbs (by norm_num)
    have hProdLe := (abs_le.mp hSqProdAbs).2
    linarith only [hTri, hMulLe, hSmall, hProdLe]
  have hItoProdAbs : |numerical32 defaultItoKappa * numerical32 (lin.mul lin)| ≤ 9 / 2000 := by
    rw [abs_mul, hKapVal, abs_of_nonneg (by norm_num), abs_of_nonneg hSqNonneg]
    linarith only [hSqLe]
  have hItoFin : ito.Finite :=
    (binary32_rounded_mul defaultItoKappa (lin.mul lin) hKapFin hSqFin
      (le_trans hItoProdAbs (by norm_num))).1
  have hItoNonneg : 0 ≤ numerical32 ito := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary32_mul_roundNearestEven defaultItoKappa (lin.mul lin) hKapFin
      hSqFin hItoFin]
    exact roundNearestEven_nonneg Format.binary32
      (mul_nonneg (by rw [hKapVal]; norm_num) (Rat.cast_nonneg.mpr hSqNonneg))
  have hItoRel := binary32_mul_relative defaultItoKappa (lin.mul lin) hKapFin hSqFin hItoFin
  have hItoLe : numerical32 ito ≤ 5 / 1000 := by
    have hTri := (abs_le.mp hItoRel).2
    have hSmall : (1 : ℚ) / 2 ^ 24 * (9 / 2000) + 1 / 2 ^ 150 ≤ 1 / 10000 := by norm_num
    have hMulLe : (1 : ℚ) / 2 ^ 24 * |numerical32 defaultItoKappa * numerical32 (lin.mul lin)| ≤
        (1 : ℚ) / 2 ^ 24 * (9 / 2000) :=
      mul_le_mul_of_nonneg_left hItoProdAbs (by norm_num)
    have hProdLe := (abs_le.mp hItoProdAbs).2
    linarith only [hTri, hMulLe, hSmall, hProdLe]
  have hDiffAbs : |numerical32 lin - numerical32 ito| ≤ 95 / 1000 := by
    have hLinB := abs_le.mp hLinAbs
    rw [abs_le]
    exact ⟨by linarith only [hLinB.1, hItoLe], by linarith only [hLinB.2, hItoNonneg]⟩
  have hSubFin : (lin.sub ito).Finite :=
    binary32_sub_finite_of_small lin ito hLinFin hItoFin (le_trans hDiffAbs (by norm_num))
  have hSubRel := binary32_sub_relative lin ito hLinFin hItoFin hSubFin
  have hSubAbs : |numerical32 (lin.sub ito)| ≤ 1 / 10 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical32 (lin.sub ito))
      (numerical32 lin - numerical32 ito)
    have hSmall : (1 : ℚ) / 2 ^ 24 * (95 / 1000) + 1 / 2 ^ 150 ≤ 1 / 1000 := by norm_num
    have hMulLe : (1 : ℚ) / 2 ^ 24 * |numerical32 lin - numerical32 ito| ≤
        (1 : ℚ) / 2 ^ 24 * (95 / 1000) :=
      mul_le_mul_of_nonneg_left hDiffAbs (by norm_num)
    linarith only [hTri, hSubRel, hMulLe, hSmall, hDiffAbs]
  have hSubLeLin : numerical32 (lin.sub ito) ≤ numerical32 lin := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [binary32_sub_roundNearestEven lin ito hLinFin hItoFin hSubFin]
    calc
      roundNearestEven Format.binary32 ((numerical32 lin : ℝ) - (numerical32 ito : ℝ))
          ≤ roundNearestEven Format.binary32 (numerical32 lin : ℝ) :=
        roundNearestEven_mono Format.binary32
          (sub_le_self (numerical32 lin : ℝ) (Rat.cast_nonneg.mpr hItoNonneg))
      _ = (numerical32 lin : ℝ) := roundNearestEven_exact32 lin hLinFin
  cases hEq : (abs32 xi == .zero) with
  | true =>
    have hRes0 : res = (vOld, .zero) := (computeDb_props cfg td xi hi vOld).1 hEq
    rw [hRes0]
    refine ⟨hZFin, by rw [hZVal, abs_zero]; norm_num,
      fun hNe => absurd (beq_iff_eq.mp hEq) hNe⟩
  | false =>
    have hRes2Eq : res.2 = lin.sub ito := by
      dsimp only [res, computeDb]
      simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      have hMsCfg : cfg.metaStep = defaultMetaStep := rfl
      have hKapCfg : cfg.itoKappa = defaultItoKappa := rfl
      change admit32 ((admit32 (cfg.metaStep.mul u)).sub
        (admit32 (cfg.itoKappa.mul ((admit32 (cfg.metaStep.mul u)).mul
          (admit32 (cfg.metaStep.mul u)))))) = lin.sub ito
      rw [hMsCfg, hKapCfg, admit32_of_finite lin hLinFin, admit32_of_finite ito hItoFin,
        admit32_of_finite (lin.sub ito) hSubFin]
    rw [hRes2Eq]
    exact ⟨hSubFin, hSubAbs, fun _ => ⟨hLinFin, hSqFin, hItoFin, hSubFin, rfl, hSubLeLin⟩⟩

theorem sparseUnitSteps_props (cfg : Config) (td wOut pPre qPre spLr vSpOld : Binary32)
    (unitIdx : Nat) :
    let res := sparseUnitSteps defaultR2A2CapOps cfg td wOut pPre qPre spLr vSpOld unitIdx
    res.1.Finite ∧
      res.2.1.Finite ∧
      res.2.2.Finite ∧
      0 ≤ numerical32 res.2.2 ∧
      (spLr.Finite → -1 ≤ numerical32 spLr → numerical32 spLr ≤ 1 →
        -1 ≤ numerical32 res.1 ∧ numerical32 res.1 ≤ 1 ∧
        -1 ≤ numerical32 res.2.1 ∧ numerical32 res.2.1 ≤ 1) := by
  have hAux : ∀ gP gQ : Binary32,
      let gMag := if (abs32 gP).less (abs32 gQ) then abs32 gQ else abs32 gP
      let vSp' := maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV vSpOld gMag
      let stepP := admitOp defaultR2A2CapOps
        (spLr.mul (maxEmaNorm defaultR2A2CapOps cfg.normMin gP vSp'))
      let stepQ := admitOp defaultR2A2CapOps
        (spLr.mul (maxEmaNorm defaultR2A2CapOps cfg.normMin gQ vSp'))
      stepP.Finite ∧ stepQ.Finite ∧ vSp'.Finite ∧ 0 ≤ numerical32 vSp' ∧
        (spLr.Finite → -1 ≤ numerical32 spLr → numerical32 spLr ≤ 1 →
          -1 ≤ numerical32 stepP ∧ numerical32 stepP ≤ 1 ∧
          -1 ≤ numerical32 stepQ ∧ numerical32 stepQ ≤ 1) := by
    intro gP gQ
    dsimp only
    let gMag := if (abs32 gP).less (abs32 gQ) then abs32 gQ else abs32 gP
    let vSp' := maxEmaUpdate defaultR2A2CapOps cfg.lambdaV cfg.oneMinusLambdaV vSpOld gMag
    have hUpd := maxEmaUpdate_props cfg.lambdaV cfg.oneMinusLambdaV vSpOld gMag
    have hNormP := maxEmaNorm_props cfg.normMin gP vSp'
    have hNormQ := maxEmaNorm_props cfg.normMin gQ vSp'
    refine ⟨admit32_finite _, admit32_finite _, hUpd.1, hUpd.2.1, ?_⟩
    intro hLrFin hLrLo hLrHi
    have hMP := Internal.mul32_in_unit spLr _ hLrFin hNormP.1 ⟨hLrLo, hLrHi⟩
      ⟨hNormP.2.1, hNormP.2.2.1⟩
    have hMQ := Internal.mul32_in_unit spLr _ hLrFin hNormQ.1 ⟨hLrLo, hLrHi⟩
      ⟨hNormQ.2.1, hNormQ.2.2.1⟩
    change -1 ≤ numerical32 (admit32 _) ∧ numerical32 (admit32 _) ≤ 1 ∧
      -1 ≤ numerical32 (admit32 _) ∧ numerical32 (admit32 _) ≤ 1
    rw [admit32_of_finite _ hMP.1, admit32_of_finite _ hMQ.1]
    exact ⟨hMP.2.1, hMP.2.2, hMQ.2.1, hMQ.2.2⟩
  dsimp only
  unfold sparseUnitSteps
  cases unitKindOf unitIdx <;> exact hAux _ _

private theorem setB32_size_eq (arr : Array Binary32) (k : Nat) (v : Binary32) :
    (setB32 arr k v).size = arr.size := by
  unfold setB32
  split
  · exact Array.size_set ..
  · rfl

private theorem setB32_getElem?_self (arr : Array Binary32) (k : Nat) (v : Binary32)
    (hLt : k < arr.size) : (setB32 arr k v)[k]? = some v := by
  unfold setB32
  simp [hLt]

private theorem setB32_getElem?_ne (arr : Array Binary32) (k j : Nat) (v : Binary32)
    (hNe : k ≠ j) : (setB32 arr k v)[j]? = arr[j]? := by
  unfold setB32
  split
  · rename_i hLt
    by_cases hJ : j < arr.size
    · have hJ' : j < (arr.set k v hLt).size := by simpa [Array.size_set] using hJ
      rw [Array.getElem?_eq_getElem hJ', Array.getElem?_eq_getElem hJ,
        Array.getElem_set_ne hLt hJ hNe]
    · have hJ' : ¬ j < (arr.set k v hLt).size := by simpa [Array.size_set] using hJ
      rw [Array.getElem?_eq_none (not_lt.mp hJ'), Array.getElem?_eq_none (not_lt.mp hJ)]
  · rfl

theorem updateBlockBetas_h1f_inactive_preserved (ops : R2A2CapOps) (cfg : Config) (block : Block)
    (count base : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (i : Nat) (hi : i < count) (hInact : abs32 (getB32 xs i) == .zero) :
    let res := (updateBlockBetasCosted ops cfg block count base td xs betas hs vs).val
    res.2.1[base + i]? = res.1[base + i]? ∧
      res.2.2.2[base + i]? = vs[base + i]? := by
  have hDecayPres : ∀ (rem start : Nat) (bArr : Array Binary32) (dDecay : Binary32),
      (foldNatRecCosted rem start bArr fun arr k =>
        let idx := base + k
        let next :=
          if abs32 (getB32 xs k) != .zero then
            setB32 arr idx (updateBetaOp ops cfg block (getB32 arr idx) dDecay)
          else arr
        CostedWith.op .metaBeta next).val[base + i]? = bArr[base + i]? := by
    intro rem
    induction rem with
    | zero =>
      intro start bArr dDecay
      unfold foldNatRecCosted
      rw [CostedWith.op_val]
    | succ rem ih =>
      intro start bArr dDecay
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      rw [ih]
      by_cases hEq : start = i
      · subst hEq
        have hBne : (abs32 (getB32 xs start) != .zero) = false := by
          simp [bne, hInact]
        simp [hBne]
      · split
        · exact setB32_getElem?_ne bArr (base + start) (base + i) _ (by omega)
        · rfl
  have hVPres : ∀ (rem start : Nat) (acc : Array Binary32 × Binary32 × Array Binary32),
      (foldNatRecCosted rem start acc fun (bArr, s, vArr) k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb ops cfg td xi (getB32 hs idx) (getB32 vArr idx)
        let bNew := updateBetaOp ops cfg block (getB32 bArr idx) dB
        let term := admitOp ops ((stepSizeOp ops bNew).mul (xi.mul xi))
        CostedWith.op .metaBeta
          (setB32 bArr idx bNew, admitOp ops (s.add term),
            setB32 vArr idx vNew)).val.2.2[base + i]? =
        acc.2.2[base + i]? := by
    intro rem
    induction rem with
    | zero =>
      intro start acc
      unfold foldNatRecCosted
      rw [CostedWith.op_val]
    | succ rem ih =>
      intro start acc
      rcases acc with ⟨bArr, s, vArr⟩
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val]
      dsimp only
      rw [ih]
      by_cases hEq : start = i
      · subst hEq
        have hDb : computeDb ops cfg td (getB32 xs start) (getB32 hs (base + start))
            (getB32 vArr (base + start)) = (getB32 vArr (base + start), .zero) := by
          unfold computeDb
          simp [hInact]
        rw [hDb]
        dsimp only
        rw [CostedWith.op_val]
        dsimp only
        by_cases hLt : base + start < vArr.size
        · rw [setB32_getElem?_self vArr (base + start) _ hLt]
          unfold getB32
          simp only [hLt, ↓reduceDIte]
          exact (Array.getElem?_eq_getElem hLt).symm
        · unfold setB32
          simp [hLt]
      · rw [CostedWith.op_val]
        dsimp only
        exact setB32_getElem?_ne vArr (base + start) (base + i) _ (by omega)
  unfold updateBlockBetasCosted foldNatCosted
  simp only [costedBind_val]
  have hV := hVPres count 0 (betas, .zero, vs)
  generalize hP :
    (foldNatRecCosted count 0 (betas, .zero, vs) fun (bArr, acc, vArr) k =>
      let idx := base + k
      let xi := getB32 xs k
      let (vNew, dB) := computeDb ops cfg td xi (getB32 hs idx) (getB32 vArr idx)
      let bNew := updateBetaOp ops cfg block (getB32 bArr idx) dB
      let term := admitOp ops ((stepSizeOp ops bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta
        (setB32 bArr idx bNew, admitOp ops (acc.add term), setB32 vArr idx vNew)).val = p
  rw [hP] at hV
  rcases p with ⟨betas1, eff, vs1⟩
  dsimp only at hV ⊢
  rw [CostedWith.ite_val]
  split
  · simp only [costedBind_val, CostedWith.op_val]
    exact ⟨hDecayPres count 0 betas1 _, hV⟩
  · simp only [CostedWith.op_val]
    exact ⟨trivial, hV⟩

theorem replaceGtSparse_zeros_vSp (ops : R2A2CapOps) (cfg : Config) (u : Nat)
    (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) :
    (u < sp.vSp.size → (replaceGtSparseCosted ops cfg u sp rng).val.1.vSp[u]? = some .zero) ∧
      ∀ u', u' ≠ u → (replaceGtSparseCosted ops cfg u sp rng).val.1.vSp[u']? = sp.vSp[u']? := by
  unfold replaceGtSparseCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact ⟨fun hu => setB32_getElem?_self sp.vSp u .zero hu,
    fun u' hNe => setB32_getElem?_ne sp.vSp u u' .zero (Ne.symm hNe)⟩

theorem replaceGtHead_zeros_vNl (ops : R2A2CapOps) (cfg : Config) (actCount u : Nat)
    (fm : Binary32) (hd : ReadoutParams) (hu : u < cfg.bankSize) :
    (∀ a < actCount, a * cfg.bankSize + u < hd.vNl.size →
      (replaceGtHeadCosted ops cfg actCount u fm hd).val.vNl[a * cfg.bankSize + u]? =
        some .zero) ∧
    (∀ j, (∀ a < actCount, a * cfg.bankSize + u ≠ j) →
      (replaceGtHeadCosted ops cfg actCount u fm hd).val.vNl[j]? = hd.vNl[j]?) := by
  let bNl0 := updateBetaOp ops cfg .nonlinear (Portable.ln cfg.alphaInitNl) .zero
  have hInv : ∀ (rem start : Nat) (cur : ReadoutParams),
      cur.vNl.size = hd.vNl.size →
      (∀ a < start, a * cfg.bankSize + u < hd.vNl.size →
        cur.vNl[a * cfg.bankSize + u]? = some .zero) →
      let out := (foldNatRecCosted rem start cur fun c a =>
        let idx := a * cfg.bankSize + u
        let wbNew := biasTransferOp ops cfg (getB32 c.wBias a) fm (getB32 c.wNl idx)
        CostedWith.op .gtReplace
          { c with
            wBias := setB32 c.wBias a wbNew
            wNl := setB32 c.wNl idx .zero
            betaNl := setB32 c.betaNl idx bNl0
            hNl := setB32 c.hNl idx .zero
            vNl := setB32 c.vNl idx .zero }).val
      (∀ a < start + rem, a * cfg.bankSize + u < hd.vNl.size →
        out.vNl[a * cfg.bankSize + u]? = some .zero) ∧
      (∀ j, (∀ a, start ≤ a → a < start + rem → a * cfg.bankSize + u ≠ j) →
        out.vNl[j]? = cur.vNl[j]?) := by
    intro rem
    induction rem with
    | zero =>
      intro start cur _ hPrev
      unfold foldNatRecCosted
      rw [CostedWith.op_val]
      exact ⟨fun a ha hLt => hPrev a (by omega) hLt, fun _ _ => rfl⟩
    | succ rem ih =>
      intro start cur hSz hPrev
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hNextSz : (setB32 cur.vNl (start * cfg.bankSize + u) .zero).size = hd.vNl.size := by
        rw [setB32_size_eq, hSz]
      have hNextPrev : ∀ a < start + 1, a * cfg.bankSize + u < hd.vNl.size →
          (setB32 cur.vNl (start * cfg.bankSize + u) .zero)[a * cfg.bankSize + u]? =
            some .zero := by
        intro a ha hLt
        by_cases hEq : a = start
        · subst hEq
          exact setB32_getElem?_self cur.vNl _ .zero (by omega)
        · have hIdxNe : start * cfg.bankSize + u ≠ a * cfg.bankSize + u := by
            intro hSame
            have hMulEq : start * cfg.bankSize = a * cfg.bankSize := by omega
            have hPos : 0 < cfg.bankSize := by omega
            exact hEq (Nat.eq_of_mul_eq_mul_right hPos hMulEq).symm
          rw [setB32_getElem?_ne cur.vNl _ _ .zero hIdxNe]
          exact hPrev a (by omega) hLt
      let nextCur : ReadoutParams :=
        { cur with
          wBias := setB32 cur.wBias start
            (biasTransferOp ops cfg (getB32 cur.wBias start) fm
              (getB32 cur.wNl (start * cfg.bankSize + u)))
          wNl := setB32 cur.wNl (start * cfg.bankSize + u) .zero
          betaNl := setB32 cur.betaNl (start * cfg.bankSize + u) bNl0
          hNl := setB32 cur.hNl (start * cfg.bankSize + u) .zero
          vNl := setB32 cur.vNl (start * cfg.bankSize + u) .zero }
      have hRec := ih (start + 1) nextCur hNextSz hNextPrev
      refine ⟨fun a ha hLt => hRec.1 a (by omega) hLt, fun j hj => ?_⟩
      rw [hRec.2 j (fun a ha1 ha2 => hj a (by omega) (by omega))]
      exact setB32_getElem?_ne cur.vNl (start * cfg.bankSize + u) j .zero
        (hj start le_rfl (by omega))
  unfold replaceGtHeadCosted foldNatCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hRes := hInv actCount 0 hd rfl (fun a ha => by omega)
  refine ⟨fun a ha hLt => hRes.1 a (by omega) hLt,
    fun j hj => hRes.2 j (fun a _ ha => hj a (by omega))⟩

theorem applyGtReplacement_zeros_selfScale (w : WireInterface) (ops : R2A2CapOps)
    (state : AgentState w) (u : Nat)
    (hReplaced : (applyGtReplacementCosted ops state).val.2 = some u)
    (huSp : u < state.sparse.vSp.size) (huK : u < state.cfg.bankSize)
    (hVNlSize : w.iface.maxActions.word.toNat * state.cfg.bankSize ≤ state.head.vNl.size) :
    (applyGtReplacementCosted ops state).val.1.sparse.vSp[u]? = some .zero ∧
    ∀ a < w.iface.maxActions.word.toNat,
      (applyGtReplacementCosted ops state).val.1.head.vNl[a * state.cfg.bankSize + u]? =
        some .zero := by
  unfold applyGtReplacementCosted at hReplaced ⊢
  dsimp only at hReplaced ⊢
  generalize
    (if state.cfg.maturity ≤ state.stepCount then
      ((admitOp ops state.gtAccrual).add
        (admitOp ops (state.cfg.replaceRate.mul
          (Binary32.ofUInt64 state.cfg.bankSize.toUInt64)))).saturate .zero Binary32.one
    else admitOp ops state.gtAccrual) = gtA at hReplaced ⊢
  rw [CostedWith.ite_val] at hReplaced ⊢
  cases hLt : gtA.less Binary32.one with
  | true =>
    simp only [hLt, ↓reduceIte, CostedWith.op_val] at hReplaced
    cases hReplaced
  | false =>
    simp only [hLt, Bool.false_eq_true, ↓reduceIte, costedBind_val] at hReplaced ⊢
    cases hVic : (findGtVictimCosted ops state true).val with
    | none =>
      simp only [hVic, CostedWith.op_val] at hReplaced
      cases hReplaced
    | some u' =>
      simp only [hVic, costedBind_val, CostedWith.op_val] at hReplaced ⊢
      have huEq : u' = u := Option.some.inj hReplaced
      subst huEq
      refine ⟨(replaceGtSparse_zeros_vSp ops state.cfg u' state.sparse state.rng).1 huSp, ?_⟩
      intro a ha
      have hIdxLt : a * state.cfg.bankSize + u' < state.head.vNl.size := by
        have hMul : (a + 1) * state.cfg.bankSize ≤
            w.iface.maxActions.word.toNat * state.cfg.bankSize :=
          Nat.mul_le_mul_right state.cfg.bankSize ha
        rw [Nat.succ_mul] at hMul
        omega
      exact (replaceGtHead_zeros_vNl ops state.cfg w.iface.maxActions.word.toNat u'
        (getB32 state.stats.fMean u') state.head huK).1 a ha hIdxLt

end AcornVerif.Intent.R2A2CapImplementation
