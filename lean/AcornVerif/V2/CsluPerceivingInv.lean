module

public import AcornVerif.V2.CsluPerceivingDynPart1
public import AcornVerif.V2.CsluPerceivingRep

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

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
open AcornVerif.V2.CsluZeroObs

theorem sum_g0Val_even_le : ∑ k ∈ Finset.range 8, g0Val (2 * k) ≤ 145 / 128 := by
  have hLe : ∑ k ∈ Finset.range 8, g0Val (2 * k) ≤
      ∑ k ∈ Finset.range 8, initGateUpper (2 * k) :=
    Finset.sum_le_sum fun k hk => by
      have h := (g0Val_all_bounds (2 * k) (by have := Finset.mem_range.mp hk; omega)).2.1
      have hD : 2 * (2 * k / 2) = 2 * k := by omega
      rwa [hD] at h
  have hSum : ∑ k ∈ Finset.range 8, initGateUpper (2 * k) = 145 / 128 := by
    unfold initGateUpper; norm_num [Finset.sum_range_succ]
  rw [hSum] at hLe; exact hLe

theorem sum_g0Val_all_le : ∑ i ∈ Finset.range 16, g0Val i ≤ 23 / 10 := by
  have hPair : ∑ i ∈ Finset.range 16, g0Val i = 2 * ∑ k ∈ Finset.range 8, g0Val (2 * k) := by
    have hRec : ∀ n, ∑ i ∈ Finset.range (2 * n), g0Val i =
        2 * ∑ k ∈ Finset.range n, g0Val (2 * k) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hOdd : g0Val (2 * n + 1) = g0Val (2 * n) := by
          rw [g0Val_eq_pair (2 * n + 1), show 2 * ((2 * n + 1) / 2) = 2 * n by omega]
        rw [hOdd]; ring
    exact hRec 8
  rw [hPair]; linarith only [sum_g0Val_even_le]


theorem isZero64_cases {x : Binary64} (hx : IsZero64 x) :
    x = PortableTrig.zero64 ∨ x = ⟨0x8000000000000000⟩ := by
  have hU : (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0 := by
    have hNum := numerical64_units x hx.1
    rw [hx.2] at hNum
    cases hSg : _root_.Float.Model.UnpackedFloat.Sign.ofBitVec
        (_root_.Float.Model.UnpackedFloat.unpackSign
          (spec := _root_.Float.Model.Format.binary64) x.bits.toBitVec)
    · rw [hSg, signCoefficient, mul_assoc, neg_one_mul] at hNum
      exact neg_eq_zero.mp hNum.symm
    · rw [hSg, signCoefficient, mul_assoc, one_mul] at hNum
      exact hNum.symm
  have hPow : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos zero_lt_two _
  have hMag : Conversion.magnitudeUnits64 x = 0 :=
    Nat.cast_eq_zero.mp ((mul_eq_zero.mp hU).resolve_right (ne_of_gt hPow))
  rw [Conversion.fields64_units] at hMag; dsimp only at hMag
  have hExp0 : ((x.bits >>> 52) &&& 0x7ff).toNat = 0 := by
    by_contra hNe
    rw [ite_eq_right hNe] at hMag
    have hPos : 0 < (2 ^ 52 + (x.bits &&& 0xfffffffffffff).toNat) *
        2 ^ (((x.bits >>> 52) &&& 0x7ff).toNat - 1) :=
      Nat.mul_pos (Nat.add_pos_left (Nat.two_pow_pos 52) _) (Nat.two_pow_pos _)
    exact Nat.ne_of_gt hPos hMag
  rw [ite_eq_left hExp0] at hMag
  have hFracMod : x.bits.toNat % 2 ^ 52 = 0 := by
    have hM : (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 := rfl
    rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag; exact hMag
  have hExpMod : (x.bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := by
    have hM : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := rfl
    have hS : (52 : UInt64).toNat % 64 = 52 := rfl
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hS, Nat.shiftRight_eq_div_pow, hM,
      Nat.and_two_pow_sub_one_eq_mod] at hExp0; exact hExp0
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 0x8000000000000000 := by omega
  rcases hCases with h0 | h1
  · left; cases x with | mk b =>
      change Binary64.mk b = Binary64.mk 0
      congr 1; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
  · right; cases x with | mk b =>
      congr 1; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)


theorem narrow_err_le_s (y : Binary64) (hy : y.Finite) (k : Int) (err : ℚ)
    (hkLo : -126 ≤ k) (hkHi : k ≤ 11) (hErr : (2 : ℚ) ^ (k - 24) ≤ err)
    (hyB : |numerical64 y| ≤ (2 : ℚ) ^ k) :
    (Conversion.narrow y).Finite ∧ |numerical32 (Conversion.narrow y) - numerical64 y| ≤ err := by
  have hY2k : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ k := by
    have hR := Rat.cast_le (K := ℝ).mpr hyB
    simpa [Rat.cast_zpow] using hR
  have h2kLe : (2 : ℝ) ^ k ≤ 2048 := by
    have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (11 : Int) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkHi
    exact h1.trans (by norm_num)
  have hNar := narrow_finite_and_error y hy h2kLe hY2k
  have hUlp := ulp32_le_of_abs_le_zpow hkLo hY2k
  have hHalf : (2 : ℝ) ^ (k - 23) / 2 = (2 : ℝ) ^ (k - 24) := by
    rw [show k - 23 = (k - 24) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  refine ⟨hNar.1, ?_⟩
  have hRaw : |numerical32 (Conversion.narrow y) - numerical64 y| ≤ (2 : ℚ) ^ (k - 24) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat]
    linarith [hNar.2, hUlp, hHalf]
  exact hRaw.trans hErr


def percFeats0 (seed : UInt64) : Array Binary32 :=
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg
  let obs := (encodeObsCosted rOps cfg.baseCfg perceivingPlusObs).val
  (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps (percInit seed) obs
    (Array.replicate 16 .zero)).val.1

def percFeats1 (seed : UInt64) : Array Binary32 :=
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg
  let obs := (encodeObsCosted rOps cfg.baseCfg perceivingMinusObs).val
  (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps (percInit seed) obs
    (Array.replicate 16 .zero)).val.1

structure PercInv1 (seed : UInt64) (a0 : Fin 2)
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  stepCount_eq : s.stepCount = 1
  actRng_eq : s.actRng = Rng.advance 2 (csluSeedToRng seed)
  sigmaR_zero : s.sigmaR = .zero
  gtAccrualP0_zero : s.gtAccrualP0 = .zero
  gtAccrualP1_zero : s.gtAccrualP1 = .zero
  head_eq : s.head = (percInit seed).head
  memHead_eq : s.memHead = (percInit seed).memHead
  sparse_eq : s.sparse = (percInit seed).sparse
  cross_eq : s.cross = (percInit seed).cross
  mem_params_eq : s.mem.params = (percInit seed).mem.params
  mem_inIdx_eq : s.mem.wiring.inIdx = (percInit seed).mem.wiring.inIdx
  eSizes : s.mem.traces.eBg.size = 16 ∧ s.mem.traces.eBv.size = 16 ∧
    s.mem.traces.eWg.size = 256 ∧ s.mem.traces.eWv.size = 256
  vBg_eq : s.mem.traces.vBg = (percInit seed).mem.traces.vBg
  vBv_eq : s.mem.traces.vBv = (percInit seed).mem.traces.vBv
  vWg_eq : s.mem.traces.vWg = (percInit seed).mem.traces.vWg
  vWv_eq : s.mem.traces.vWv = (percInit seed).mem.traces.vWv
  hCur_zero : ∀ i, getB32 s.mem.dyn.hCur i = .zero
  eBg_zero : ∀ i, IsZero32 (getB32 s.mem.traces.eBg i)
  eWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.eWg idx)
  eBv_props : ∀ i, i < 16 → (getB32 s.mem.traces.eBv i).Finite ∧
    |numerical32 (getB32 s.mem.traces.eBv i) - g0Val i| ≤ 2 / 100000
  eWv_props : ∀ u k, u < 16 → k < 16 →
    (getB32 s.mem.traces.eWv (u * 16 + k)).Finite ∧
    (percSlotKind u k = 0 → IsZero32 (getB32 s.mem.traces.eWv (u * 16 + k))) ∧
    (percSlotKind u k ≠ 0 →
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k)) - g0Val u * numerical32 cPos32| ≤
        2 / 100000)
  eWv_sym : ∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 →
    percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
    getB32 s.mem.traces.eWv (u * 16 + k1) = getB32 s.mem.traces.eWv (u * 16 + k2)
  prev_eq : ∃ pr : Acorn.Cslu.CsluPrevRecord 2, s.prev = some pr ∧
    pr.base.action = a0 ∧ IsZero32 pr.base.qVal ∧
    (∀ i, getB32 pr.base.obs i =
      if 32 ≤ i ∧ i < 36 then cPos32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) ∧
    (∀ u, u < 32 → getB32 pr.base.feats u = getB32 (percFeats0 seed) u) ∧
    (∀ u, u < 32 → (getB32 pr.base.feats u).Finite ∧
      |numerical32 (getB32 pr.base.feats u)| ≤ percB0 u) ∧
    (∀ u, 32 ≤ u → u < 64 →
      getB32 pr.base.feats u = .zero ∨ getB32 pr.base.feats u = ⟨0x80000000⟩) ∧
    (∀ u, 32 ≤ u → u < 64 →
      (percPool1Support (u - 32) = false → getB32 pr.base.pPre u = .zero) ∧
      (percPool1Support (u - 32) = true → getB32 pr.base.pPre u = cPos32)) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 pr.base.qPre u = .zero) ∧
    (∀ i, getB32 pr.prevH i = .zero)

structure PercInv2 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  stepCount_eq : s.stepCount = 2
  actRng_eq : s.actRng = Rng.advance 4 (csluSeedToRng seed)
  sigmaR_one : s.sigmaR = Binary32.one
  gtAccrualP0_zero : s.gtAccrualP0 = .zero
  gtAccrualP1_zero : s.gtAccrualP1 = .zero
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.memHead.wMem.size = 32 ∧ s.memHead.betaMem.size = 32 ∧
    s.sparse.valW.size = 512 ∧ s.sparse.valB.size = 64 ∧ s.sparse.gateW.size = 512 ∧
    s.sparse.gateB.size = 64 ∧ s.sparse.vSp.size = 64 ∧ s.cross.gateWMem.size = 512 ∧
    s.mem.params.bg.size = 16 ∧ s.mem.params.bv.size = 16 ∧ s.mem.params.wg.size = 256 ∧
    s.mem.params.wv.size = 256 ∧ s.mem.traces.eBg.size = 16 ∧ s.mem.traces.eBv.size = 16 ∧
    s.mem.traces.eWg.size = 256 ∧ s.mem.traces.eWv.size = 256 ∧
    s.mem.traces.vBg.size = 16 ∧ s.mem.traces.vBv.size = 16 ∧
    s.mem.traces.vWg.size = 256 ∧ s.mem.traces.vWv.size = 256
  mem_inIdx_eq : s.mem.wiring.inIdx = (percInit seed).mem.wiring.inIdx
  cross_idx_eq : s.cross.pool1ValIdx = (percInit seed).cross.pool1ValIdx
  wBias_a0 : getB32 s.head.wBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  wBias_a1 : getB32 s.head.wBias (otherFin2 a0).val = .zero
  betaBias_a0 : getB32 s.head.betaBias a0.val = r2a2BetaBiasInitConst
  betaBias_a1 : getB32 s.head.betaBias (otherFin2 a0).val = r2a2BetaBiasInitConst
  hBias_a1 : getB32 s.head.hBias (otherFin2 a0).val = .zero
  vBias_a1 : getB32 s.head.vBias (otherFin2 a0).val = .zero
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  hLin_a1_zero : ∀ k, k < 64 → getB32 s.head.hLin ((otherFin2 a0).val * 64 + k) = .zero
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  hNl_a1_zero : ∀ k, k < 64 → getB32 s.head.hNl ((otherFin2 a0).val * 64 + k) = .zero
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  wLin_a0 : ∀ k, k < 64 → getB32 s.head.wLin (a0.val * 64 + k) =
    if 32 ≤ k ∧ k < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ k ∧ k < 52 then (if rPos then wStepP else wStepM)
    else .zero
  wLin_a1 : ∀ k, k < 64 → getB32 s.head.wLin ((otherFin2 a0).val * 64 + k) = .zero
  wNl_p0_a0 : ∀ u, u < 32 → (getB32 s.head.wNl (a0.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u)| ≤ 1 / 100000
  wNl_p0_a1 : ∀ u, u < 32 → getB32 s.head.wNl ((otherFin2 a0).val * 64 + u) = .zero
  wNl_p1 : ∀ a : Fin 2, ∀ u, 32 ≤ u → u < 64 →
    (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    numerical32 (getB32 s.head.wNl (a.val * 64 + u)) = percWNl0 seed a u ∧
    (a = otherFin2 a0 →
      getB32 s.head.wNl (a.val * 64 + u) = getB32 (percInit seed).head.wNl (a.val * 64 + u))
  wMem_eq : ∀ a : Fin 2, ∀ i, i < 16 → (getB32 s.memHead.wMem (a.val * 16 + i)).Finite ∧
    numerical32 (getB32 s.memHead.wMem (a.val * 16 + i)) = percW0 seed a i ∧
    (i % 2 = 1 → getB32 s.memHead.wMem (a.val * 16 + i) = .zero) ∧
    (a = otherFin2 a0 →
      getB32 s.memHead.wMem (a.val * 16 + i) =
        getB32 (percInit seed).memHead.wMem (a.val * 16 + i))
  betaMem_bound : ∀ a : Fin 2, ∀ i, i < 16 → (getB32 s.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ≤ -440 / 100
  valW_eq : ∀ k, (getB32 s.sparse.valW k).Finite ∧
    numerical32 (getB32 s.sparse.valW k) = numerical32 (getB32 (percInit seed).sparse.valW k) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 s.sparse.valW (u * 8) = Binary32.one)
  gateW_eq : ∀ k, (getB32 s.sparse.gateW k).Finite ∧
    numerical32 (getB32 s.sparse.gateW k) = numerical32 (getB32 (percInit seed).sparse.gateW k)
  valB_zero : ∀ u, getB32 s.sparse.valB u = .zero
  gateB_props : ∀ u, u < 64 → (getB32 s.sparse.gateB u).Finite ∧
    |numerical32 (getB32 s.sparse.gateB u)| ≤ 1 / 100 ∧
    (u < 32 → getB32 s.sparse.gateB u = .zero) ∧
    (32 ≤ u → percPool1Support (u - 32) = false → getB32 s.sparse.gateB u = .zero) ∧
    (32 ≤ u → percPool1Support (u - 32) = true →
      let w0 := getB32 (percInit seed).head.wNl (a0.val * 64 + u)
      let st1 := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        (if rPos then Binary32.one else perceivingNegOne32) w0 cPos32 .zero spLrConst .zero true
      |numerical32 (getB32 s.sparse.gateB u) - numerical32 st1.2.1| ≤ 1 / 1000000 ∧
      getB32 s.sparse.vSp u = st1.2.2)
  vSp_bound : ∀ u, u < 64 → (getB32 s.sparse.vSp u).Finite ∧
    0 ≤ numerical32 (getB32 s.sparse.vSp u) ∧ numerical32 (getB32 s.sparse.vSp u) ≤ 1
  gwMem_eq : ∀ u i, u < 32 → i < 16 → (getB32 s.cross.gateWMem (u * 16 + i)).Finite ∧
    numerical32 (getB32 s.cross.gateWMem (u * 16 + i)) = percGW0 seed u i
  bg_eq : ∀ i, i < 16 → (getB32 s.mem.params.bg i).Finite ∧
    numerical32 (getB32 s.mem.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i)
  wg_zero : ∀ idx, getB32 s.mem.params.wg idx = .zero
  vWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.vWg idx)
  vBg_zero : ∀ i, i < 16 → IsZero32 (getB32 s.mem.traces.vBg i)
  bv_props : ∀ i, i < 16 →
    let j1 : ℚ := if i % 2 = 0 then percW0 seed a0 i
                  else percOddC seed a0 i + percOddM seed a0 i
    let gp1 : ℚ := rSign rPos * j1 * g0Val i
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 502 / 10000 ∧
    (|gp1| + 1 / 10000) *
      |numerical32 (getB32 s.mem.params.bv i) - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
      (92 / 100000) * (|gp1| + 1 / 10000) +
        (if i % 2 = 0 then 2 / 10000000 else 12 / 10000000) ∧
    (getB32 s.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vBv i) ∧
    numerical32 (getB32 s.mem.traces.vBv i) ≤ 1 ∧
    |numerical32 (getB32 s.mem.traces.vBv i) - abs gp1| ≤ 3 / 100000
  wv_props : ∀ u k, u < 16 → k < 16 →
    let idx := u * 16 + k
    let j1 : ℚ := if u % 2 = 0 then percW0 seed a0 u
                  else percOddC seed a0 u + percOddM seed a0 u
    let gp1 : ℚ := rSign rPos * j1 * (g0Val u * numerical32 cPos32)
    (getB32 s.mem.params.wv idx).Finite ∧ |numerical32 (getB32 s.mem.params.wv idx)| ≤ 502 / 10000 ∧
    (percSlotKind u k = 0 → getB32 s.mem.params.wv idx = .zero ∧
      IsZero32 (getB32 s.mem.traces.vWv idx)) ∧
    (percSlotKind u k ≠ 0 →
      (|gp1| + 1 / 10000) *
        |numerical32 (getB32 s.mem.params.wv idx) - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) +
          (if u % 2 = 0 then 2 / 10000000 else 12 / 10000000) ∧
      |numerical32 (getB32 s.mem.traces.vWv idx) - abs gp1| ≤ 3 / 100000) ∧
    (getB32 s.mem.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vWv idx) ∧
    numerical32 (getB32 s.mem.traces.vWv idx) ≤ 1
  wv_sym : ∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 →
    percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
    |numerical32 (getB32 s.mem.params.wv (u * 16 + k1)) -
      numerical32 (getB32 s.mem.params.wv (u * 16 + k2))| ≤ 2 / 1000000 ∧
    numerical32 (getB32 s.mem.traces.vWv (u * 16 + k1)) =
      numerical32 (getB32 s.mem.traces.vWv (u * 16 + k2))
  hCur_zero : ∀ i, getB32 s.mem.dyn.hCur i = .zero
  eBg_zero : ∀ i, IsZero32 (getB32 s.mem.traces.eBg i)
  eWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.eWg idx)
  eBv_props : ∀ i, i < 16 → (getB32 s.mem.traces.eBv i).Finite ∧
    |numerical32 (getB32 s.mem.traces.eBv i) - g0Val i * (2 - g0Val i)| ≤ 5 / 100000
  eWv_props : ∀ u k, u < 16 → k < 16 →
    (getB32 s.mem.traces.eWv (u * 16 + k)).Finite ∧
    (percSlotKind u k = 0 → IsZero32 (getB32 s.mem.traces.eWv (u * 16 + k))) ∧
    (percSlotKind u k = 1 →
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k)) -
        (-(g0Val u * g0Val u * numerical32 cPos32))| ≤ 5 / 100000) ∧
    (percSlotKind u k = 2 →
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k)) -
        g0Val u * (2 - g0Val u) * numerical32 cPos32| ≤ 5 / 100000)
  prev_eq : ∃ pr : Acorn.Cslu.CsluPrevRecord 2, s.prev = some pr ∧
    pr.base.action = otherFin2 a0 ∧ IsZero32 pr.base.qVal ∧
    (∀ i, getB32 pr.base.obs i =
      if 32 ≤ i ∧ i < 36 then cNeg32 else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) ∧
    (∀ u, u < 32 → getB32 pr.base.feats u = getB32 (percFeats1 seed) u) ∧
    (∀ u, u < 32 → (getB32 pr.base.feats u).Finite ∧
      |numerical32 (getB32 pr.base.feats u)| ≤ percB0 u) ∧
    (∀ u, 32 ≤ u → u < 64 →
      getB32 pr.base.feats u = .zero ∨ getB32 pr.base.feats u = ⟨0x80000000⟩) ∧
    (∀ u, 32 ≤ u → u < 64 →
      (percPool1Support (u - 32) = false → getB32 pr.base.pPre u = .zero) ∧
      (u = 38 ∨ u = 51 → getB32 pr.base.pPre u = cNeg32) ∧
      (u = 41 ∨ u = 54 → getB32 pr.base.pPre u = cPos32)) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 pr.base.qPre u = .zero) ∧
    (∀ i, getB32 pr.prevH i = .zero)

structure PercInv3 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  stepCount_eq : s.stepCount = 3
  actRng_eq : s.actRng = Rng.advance 6 (csluSeedToRng seed)
  sigmaR_one : s.sigmaR = Binary32.one
  gtAccrualP0_zero : s.gtAccrualP0 = .zero
  gtAccrualP1_zero : s.gtAccrualP1 = .zero
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.memHead.wMem.size = 32 ∧ s.memHead.betaMem.size = 32 ∧
    s.sparse.valW.size = 512 ∧ s.sparse.valB.size = 64 ∧ s.sparse.gateW.size = 512 ∧
    s.sparse.gateB.size = 64 ∧ s.sparse.vSp.size = 64 ∧ s.cross.gateWMem.size = 512 ∧
    s.mem.params.bg.size = 16 ∧ s.mem.params.bv.size = 16 ∧ s.mem.params.wg.size = 256 ∧
    s.mem.params.wv.size = 256 ∧ s.mem.traces.eBg.size = 16 ∧ s.mem.traces.eBv.size = 16 ∧
    s.mem.traces.eWg.size = 256 ∧ s.mem.traces.eWv.size = 256 ∧
    s.mem.traces.vBg.size = 16 ∧ s.mem.traces.vBv.size = 16 ∧
    s.mem.traces.vWg.size = 256 ∧ s.mem.traces.vWv.size = 256
  mem_inIdx_eq : s.mem.wiring.inIdx = (percInit seed).mem.wiring.inIdx
  cross_idx_eq : s.cross.pool1ValIdx = (percInit seed).cross.pool1ValIdx
  wBias_a0 : getB32 s.head.wBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  wBias_a1 : (getB32 s.head.wBias (otherFin2 a0).val).Finite ∧
    6217 / 100000 ≤ rSign rPos * numerical32 (getB32 s.head.wBias (otherFin2 a0).val) ∧
    rSign rPos * numerical32 (getB32 s.head.wBias (otherFin2 a0).val) ≤ 626 / 10000
  betaBias_a0 : getB32 s.head.betaBias a0.val = r2a2BetaBiasInitConst
  betaBias_a1 : (getB32 s.head.betaBias (otherFin2 a0).val).Finite ∧
    numerical32 (getB32 s.head.betaBias (otherFin2 a0).val) = numerical32 r2a2BetaBiasInitConst
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  wLin_a0 : ∀ k, k < 64 → getB32 s.head.wLin (a0.val * 64 + k) =
    if 32 ≤ k ∧ k < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ k ∧ k < 52 then (if rPos then wStepP else wStepM)
    else .zero
  wLin_a1 : ∀ k, k < 64 → (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)).Finite ∧
    (32 ≤ k ∧ k < 36 →
      |numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) -
        (-rSign rPos * numerical32 cPos32 / 512)| ≤ 15 / 1000000) ∧
    (48 ≤ k ∧ k < 52 →
      |numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) -
        (rSign rPos * numerical32 cPos32 / 512)| ≤ 15 / 1000000) ∧
    (¬ (32 ≤ k ∧ k < 36) → ¬ (48 ≤ k ∧ k < 52) →
      numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) = 0)
  wNl_p0_a0 : ∀ u, u < 32 → (getB32 s.head.wNl (a0.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u)| ≤ 1 / 100000
  wNl_p0_a1 : ∀ u, u < 32 → (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u)| ≤ 3 / 100000
  wNl_p1 : ∀ a : Fin 2, ∀ u, 32 ≤ u → u < 64 →
    (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    numerical32 (getB32 s.head.wNl (a.val * 64 + u)) = percWNl0 seed a u
  wMem_eq : ∀ a : Fin 2, ∀ i, i < 16 → (getB32 s.memHead.wMem (a.val * 16 + i)).Finite ∧
    numerical32 (getB32 s.memHead.wMem (a.val * 16 + i)) = percW0 seed a i ∧
    (i % 2 = 1 → getB32 s.memHead.wMem (a.val * 16 + i) = .zero)
  betaMem_bound : ∀ a : Fin 2, ∀ i, i < 16 → (getB32 s.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ≤ -429 / 100
  valW_eq : ∀ k, (getB32 s.sparse.valW k).Finite ∧
    numerical32 (getB32 s.sparse.valW k) = numerical32 (getB32 (percInit seed).sparse.valW k) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 s.sparse.valW (u * 8) = Binary32.one)
  gateW_eq : ∀ k, (getB32 s.sparse.gateW k).Finite ∧
    numerical32 (getB32 s.sparse.gateW k) = numerical32 (getB32 (percInit seed).sparse.gateW k)
  valB_zero : ∀ u, getB32 s.sparse.valB u = .zero
  gateB_props : ∀ u, u < 64 → (getB32 s.sparse.gateB u).Finite ∧
    |numerical32 (getB32 s.sparse.gateB u)| ≤ 2 / 100 ∧
    (u < 32 → getB32 s.sparse.gateB u = .zero) ∧
    (32 ≤ u → percPool1Support (u - 32) = false → getB32 s.sparse.gateB u = .zero) ∧
    ((u = 38 ∨ u = 51) →
      -(2 / 100000) ≤ rSign rPos * percWNl0 seed a0 u *
        numerical32 (getB32 s.sparse.gateB u)) ∧
    ((u = 41 ∨ u = 54) → |numerical32 (getB32 s.sparse.gateB u)| ≤ 19 / 10000)
  vSp_bound : ∀ u, u < 64 → (getB32 s.sparse.vSp u).Finite ∧
    0 ≤ numerical32 (getB32 s.sparse.vSp u) ∧ numerical32 (getB32 s.sparse.vSp u) ≤ 1024
  gwMem_eq : ∀ u i, u < 32 → i < 16 → (getB32 s.cross.gateWMem (u * 16 + i)).Finite ∧
    numerical32 (getB32 s.cross.gateWMem (u * 16 + i)) = percGW0 seed u i
  bg_eq : ∀ i, i < 16 → (getB32 s.mem.params.bg i).Finite ∧
    numerical32 (getB32 s.mem.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i)
  wg_zero : ∀ idx, getB32 s.mem.params.wg idx = .zero
  vWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.vWg idx)
  vBg_zero : ∀ i, i < 16 → IsZero32 (getB32 s.mem.traces.vBg i)
  bv_even : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 101 / 1000 ∧
    |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 s.mem.params.bv i)| ≤
      (14 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000 ∧
    (getB32 s.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vBv i) ∧
    numerical32 (getB32 s.mem.traces.vBv i) ≤ 1 ∧
    (99 / 100) * (|percW0 seed a0 i| * g0Val i * (2 - g0Val i)) - 1 / 100000 ≤
      numerical32 (getB32 s.mem.traces.vBv i)
  bv_odd : ∀ i, i < 16 → i % 2 = 1 →
    let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
    let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 101 / 1000 ∧
    -(14 / 10000) * (|j1| * g0Val i) - 6 / 1000000 ≤
      rSign rPos * j1 * g0Val i * numerical32 (getB32 s.mem.params.bv i) ∧
    (|j2| ≤ 283 / 10000 →
      -(55 / 100000) * g0Val i - 6 / 1000000 ≤
        rSign rPos * j2 * g0Val i * numerical32 (getB32 s.mem.params.bv i)) ∧
    (283 / 10000 < |j2| →
      -(14 / 10000) * (|j2| * g0Val i) - 6 / 1000000 ≤
        rSign rPos * j2 * g0Val i * numerical32 (getB32 s.mem.params.bv i)) ∧
    (getB32 s.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vBv i) ∧
    numerical32 (getB32 s.mem.traces.vBv i) ≤ 1
  wv_inactive : ∀ u k, u < 16 → k < 16 → percSlotKind u k = 0 →
    getB32 s.mem.params.wv (u * 16 + k) = .zero ∧
    IsZero32 (getB32 s.mem.traces.vWv (u * 16 + k))
  wv_even : ∀ u k, u < 16 → k < 16 → u % 2 = 0 →
    let idx := u * 16 + k
    let w0 := percW0 seed a0 u
    (getB32 s.mem.params.wv idx).Finite ∧ |numerical32 (getB32 s.mem.params.wv idx)| ≤ 101 / 1000 ∧
    (getB32 s.mem.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vWv idx) ∧
    numerical32 (getB32 s.mem.traces.vWv idx) ≤ 1 ∧
    (percSlotKind u k = 1 →
      0 ≤ rSign rPos * w0 * numerical32 (getB32 s.mem.params.wv idx) + 1 / 100000 ∧
      (2 / 10000 ≤ |w0| * g0Val u →
        265 / 10000 * |w0| ≤ rSign rPos * w0 * numerical32 (getB32 s.mem.params.wv idx)) ∧
      (97 / 100) * (|w0| * g0Val u * numerical32 cPos32) - 31 / 1000000 ≤
        numerical32 (getB32 s.mem.traces.vWv idx)) ∧
    (percSlotKind u k = 2 →
      |w0| * g0Val u * |numerical32 (getB32 s.mem.params.wv idx)| ≤
        (14 / 10000) * (|w0| * g0Val u) + 8 / 1000000 ∧
      (99 / 100) * (|w0| * g0Val u * (2 - g0Val u) * numerical32 cPos32) - 1 / 100000 ≤
        numerical32 (getB32 s.mem.traces.vWv idx))
  wv_odd : ∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 → u % 2 = 1 →
    percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
    let wc := getB32 s.mem.params.wv (u * 16 + k1)
    let wm := getB32 s.mem.params.wv (u * 16 + k2)
    let j1 : ℚ := percOddC seed a0 u + percOddM seed a0 u
    let j2 : ℚ := percOddC seed a0 u - percOddM seed a0 u
    wc.Finite ∧ |numerical32 wc| ≤ 101 / 1000 ∧ wm.Finite ∧ |numerical32 wm| ≤ 101 / 1000 ∧
    |numerical32 wc + numerical32 wm| ≤ 156 / 1000 ∧
    |-numerical32 wc + numerical32 wm| ≤ 101 / 1000 ∧
    (getB32 s.mem.traces.vWv (u * 16 + k1)).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.vWv (u * 16 + k1)) ∧
    numerical32 (getB32 s.mem.traces.vWv (u * 16 + k1)) ≤ 1 ∧
    (getB32 s.mem.traces.vWv (u * 16 + k2)).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.vWv (u * 16 + k2)) ∧
    numerical32 (getB32 s.mem.traces.vWv (u * 16 + k2)) ≤ 1 ∧
    -(26 / 10000) * (|j1| * g0Val u * numerical32 cPos32) - 6 / 1000000 ≤
      rSign rPos * j1 * g0Val u * numerical32 cPos32 * (numerical32 wc + numerical32 wm) ∧
    -(10 / 10000) * (|j2| * g0Val u * numerical32 cPos32) - 2 / 1000000 ≤
      rSign rPos * j2 * g0Val u * numerical32 cPos32 * (-numerical32 wc + numerical32 wm)
  hCur_props : ∀ i, i < 16 → (getB32 s.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s.mem.dyn.hCur i)| ≤ g0Val i * (503 / 10000) ∧
    (i % 2 = 0 →
      -(1 / 10000) * (|percW0 seed a0 i| * g0Val i) - 2 / 1000000 ≤
        rSign rPos * percW0 seed a0 i * numerical32 (getB32 s.mem.dyn.hCur i) ∧
      (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
        (31 / 1000) * |percW0 seed a0 i| * g0Val i ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 s.mem.dyn.hCur i))) ∧
    (i % 2 = 1 →
      let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i;
      -(1 / 10000) * (|j1| * g0Val i) - 2 / 1000000 ≤
        rSign rPos * j1 * numerical32 (getB32 s.mem.dyn.hCur i))
  eBg_props : ∀ i, i < 16 → (getB32 s.mem.traces.eBg i).Finite ∧
    |numerical32 (getB32 s.mem.traces.eBg i)| ≤ 2 / 100
  eWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.eWg idx)
  eBv_props : ∀ i, i < 16 → (getB32 s.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.eBv i) ∧
    numerical32 (getB32 s.mem.traces.eBv i) ≤ 9 / 10 ∧
    numerical32 (getB32 s.mem.traces.eBv i) ≤ (3 / 2) * (g0Val i * (2 - g0Val i)) + 1 / 10000
  eWv_props : ∀ u k, u < 16 → k < 16 → (getB32 s.mem.traces.eWv (u * 16 + k)).Finite ∧
    |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k))| ≤ 1 ∧
    (percSlotKind u k = 0 → IsZero32 (getB32 s.mem.traces.eWv (u * 16 + k))) ∧
    (percSlotKind u k = 1 →
      numerical32 (getB32 s.mem.traces.eWv (u * 16 + k)) ≤ 6 / 100000 ∧
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k))| ≤
        g0Val u * numerical32 cPos32 + 1 / 10000) ∧
    (percSlotKind u k = 2 →
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k))| ≤
        g0Val u * (2 - g0Val u) * numerical32 cPos32 + 1 / 10000)
  prev_eq : ∃ pr : Acorn.Cslu.CsluPrevRecord 2, s.prev = some pr ∧
    pr.base.action = otherFin2 a0 ∧
    pr.base.qVal.Finite ∧
    -(53 / 10000) ≤ rSign rPos * numerical32 pr.base.qVal ∧
    rSign rPos * numerical32 pr.base.qVal ≤ 2 / 10000 ∧
    (∀ i, getB32 pr.base.obs i = .zero) ∧
    (∀ u, u < 64 → getB32 pr.base.feats u = .zero ∨ getB32 pr.base.feats u = ⟨0x80000000⟩) ∧
    (∀ u, getB32 pr.base.pPre u = .zero) ∧
    (∀ u, u < 64 → (getB32 pr.base.qPre u).Finite ∧ (u < 32 → getB32 pr.base.qPre u = .zero)) ∧
    pr.prevH = s.mem.dyn.hCur

structure PercInv4 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  stepCount_eq : s.stepCount = 4
  actRng_eq : s.actRng = Rng.advance 8 (csluSeedToRng seed)
  sigmaR_one : s.sigmaR = Binary32.one
  gtAccrualP0_zero : s.gtAccrualP0 = .zero
  gtAccrualP1_zero : s.gtAccrualP1 = .zero
  sizes : s.head.wBias.size = 2 ∧ s.head.betaBias.size = 2 ∧ s.head.hBias.size = 2 ∧
    s.head.vBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.memHead.wMem.size = 32 ∧ s.memHead.betaMem.size = 32 ∧
    s.sparse.valW.size = 512 ∧ s.sparse.valB.size = 64 ∧ s.sparse.gateW.size = 512 ∧
    s.sparse.gateB.size = 64 ∧ s.sparse.vSp.size = 64 ∧ s.cross.gateWMem.size = 512 ∧
    s.mem.params.bg.size = 16 ∧ s.mem.params.bv.size = 16 ∧ s.mem.params.wg.size = 256 ∧
    s.mem.params.wv.size = 256 ∧ s.mem.traces.eBg.size = 16 ∧ s.mem.traces.eBv.size = 16 ∧
    s.mem.traces.eWg.size = 256 ∧ s.mem.traces.eWv.size = 256 ∧
    s.mem.traces.vBg.size = 16 ∧ s.mem.traces.vBv.size = 16 ∧
    s.mem.traces.vWg.size = 256 ∧ s.mem.traces.vWv.size = 256
  mem_inIdx_eq : s.mem.wiring.inIdx = (percInit seed).mem.wiring.inIdx
  cross_idx_eq : s.cross.pool1ValIdx = (percInit seed).cross.pool1ValIdx
  wBias_a0 : getB32 s.head.wBias a0.val = if rPos then r2a2BiasPos1Const else r2a2BiasNeg1Const
  wBias_a1 : (getB32 s.head.wBias (otherFin2 a0).val).Finite ∧
    655 / 10000 ≤ rSign rPos * numerical32 (getB32 s.head.wBias (otherFin2 a0).val) ∧
    rSign rPos * numerical32 (getB32 s.head.wBias (otherFin2 a0).val) ≤ 673 / 10000
  betaBias_a0 : getB32 s.head.betaBias a0.val = r2a2BetaBiasInitConst
  betaLin_init : ∀ i, i < 128 → getB32 s.head.betaLin i = r2a2BetaLinInitConst
  vLin_zero : ∀ i, getB32 s.head.vLin i = .zero
  betaNl_init : ∀ i, i < 128 → getB32 s.head.betaNl i = r2a2BetaLinInitConst
  vNl_zero : ∀ i, getB32 s.head.vNl i = .zero
  wLin_a0 : ∀ k, k < 64 → getB32 s.head.wLin (a0.val * 64 + k) =
    if 32 ≤ k ∧ k < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ k ∧ k < 52 then (if rPos then wStepP else wStepM)
    else .zero
  wLin_a1 : ∀ k, k < 64 → (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)).Finite ∧
    (32 ≤ k ∧ k < 36 →
      |numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) -
        (-rSign rPos * numerical32 cPos32 / 512)| ≤ 15 / 1000000) ∧
    (48 ≤ k ∧ k < 52 →
      |numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) -
        (rSign rPos * numerical32 cPos32 / 512)| ≤ 15 / 1000000) ∧
    (¬ (32 ≤ k ∧ k < 36) → ¬ (48 ≤ k ∧ k < 52) →
      numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) = 0)
  wNl_p0_a0 : ∀ u, u < 32 → (getB32 s.head.wNl (a0.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u)| ≤ 1 / 100000
  wNl_p0_a1 : ∀ u, u < 32 → (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u)| ≤ 3 / 100000
  wNl_p1 : ∀ a : Fin 2, ∀ u, 32 ≤ u → u < 64 →
    (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    numerical32 (getB32 s.head.wNl (a.val * 64 + u)) = percWNl0 seed a u
  wMem_a0 : ∀ i, i < 16 → (getB32 s.memHead.wMem (a0.val * 16 + i)).Finite ∧
    numerical32 (getB32 s.memHead.wMem (a0.val * 16 + i)) = percW0 seed a0 i ∧
    (i % 2 = 1 → getB32 s.memHead.wMem (a0.val * 16 + i) = .zero)
  wMem_a1 : ∀ i, i < 16 → (getB32 s.memHead.wMem ((otherFin2 a0).val * 16 + i)).Finite ∧
    |numerical32 (getB32 s.memHead.wMem ((otherFin2 a0).val * 16 + i)) -
      percW0 seed (otherFin2 a0) i| ≤ 1 / 10000
  betaMem_bound : ∀ a : Fin 2, ∀ i, i < 16 → (getB32 s.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ≤ -418 / 100
  valW_eq : ∀ k, (getB32 s.sparse.valW k).Finite ∧
    numerical32 (getB32 s.sparse.valW k) = numerical32 (getB32 (percInit seed).sparse.valW k) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 s.sparse.valW (u * 8) = Binary32.one)
  gateW_eq : ∀ k, (getB32 s.sparse.gateW k).Finite ∧
    numerical32 (getB32 s.sparse.gateW k) = numerical32 (getB32 (percInit seed).sparse.gateW k)
  valB_bound : ∀ u, u < 64 → (getB32 s.sparse.valB u).Finite ∧
    (u < 32 → u % 2 = 0 → getB32 s.sparse.valB u = .zero) ∧
    (u < 32 → |numerical32 (getB32 s.sparse.valB u)| ≤ 96 / 10000) ∧
    (32 ≤ u → getB32 s.sparse.valB u = .zero)
  gateB_props : ∀ u, u < 64 → (getB32 s.sparse.gateB u).Finite ∧
    (u < 32 → u % 2 = 0 → getB32 s.sparse.gateB u = .zero) ∧
    (u < 32 → |numerical32 (getB32 s.sparse.gateB u)| ≤ 96 / 10000) ∧
    (32 ≤ u → |numerical32 (getB32 s.sparse.gateB u)| ≤ 2 / 100) ∧
    (32 ≤ u → percPool1Support (u - 32) = false →
      numerical32 (getB32 s.sparse.gateB u) = 0) ∧
    ((u = 38 ∨ u = 51) →
      -(2 / 100000) ≤ rSign rPos * percWNl0 seed a0 u *
        numerical32 (getB32 s.sparse.gateB u)) ∧
    ((u = 41 ∨ u = 54) → |numerical32 (getB32 s.sparse.gateB u)| ≤ 19 / 10000)
  vSp_bound : ∀ u, u < 64 → (getB32 s.sparse.vSp u).Finite ∧
    0 ≤ numerical32 (getB32 s.sparse.vSp u) ∧ numerical32 (getB32 s.sparse.vSp u) ≤ 1024
  gwMem_eq : ∀ u i, u < 32 → i < 16 → (getB32 s.cross.gateWMem (u * 16 + i)).Finite ∧
    numerical32 (getB32 s.cross.gateWMem (u * 16 + i)) = percGW0 seed u i
  bg_props : ∀ i, i < 16 → (getB32 s.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      3 / 100 ∧
    (i % 2 = 1 →
      numerical32 (getB32 s.mem.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i))
  wg_zero : ∀ idx, getB32 s.mem.params.wg idx = .zero
  vWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.vWg idx)
  vBg_bound : ∀ i, i < 16 → (getB32 s.mem.traces.vBg i).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.vBg i) ∧ numerical32 (getB32 s.mem.traces.vBg i) ≤ 1024
  bv_even : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 11 / 100 ∧
    |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 s.mem.params.bv i)| ≤
      (80 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000 ∧
    (getB32 s.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vBv i) ∧
    numerical32 (getB32 s.mem.traces.vBv i) ≤ 1024 ∧
    (96 / 100) * (|percW0 seed a0 i| * g0Val i * (2 - g0Val i)) - 11 / 1000000 ≤
      numerical32 (getB32 s.mem.traces.vBv i)
  bv_odd : ∀ i, i < 16 → i % 2 = 1 →
    let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
    let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 101 / 1000 ∧
    -(14 / 10000) * (|j1| * g0Val i) - 6 / 1000000 ≤
      rSign rPos * j1 * g0Val i * numerical32 (getB32 s.mem.params.bv i) ∧
    (|j2| ≤ 283 / 10000 →
      -(55 / 100000) * g0Val i - 6 / 1000000 ≤
        rSign rPos * j2 * g0Val i * numerical32 (getB32 s.mem.params.bv i)) ∧
    (283 / 10000 < |j2| →
      -(14 / 10000) * (|j2| * g0Val i) - 6 / 1000000 ≤
        rSign rPos * j2 * g0Val i * numerical32 (getB32 s.mem.params.bv i)) ∧
    (getB32 s.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vBv i) ∧
    numerical32 (getB32 s.mem.traces.vBv i) ≤ 1024
  wv_inactive : ∀ u k, u < 16 → k < 16 → percSlotKind u k = 0 →
    getB32 s.mem.params.wv (u * 16 + k) = .zero ∧
    (getB32 s.mem.traces.vWv (u * 16 + k)).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.vWv (u * 16 + k)) ∧
    numerical32 (getB32 s.mem.traces.vWv (u * 16 + k)) ≤ 1024
  wv_even : ∀ u k, u < 16 → k < 16 → u % 2 = 0 →
    let idx := u * 16 + k
    let w0 := percW0 seed a0 u
    (getB32 s.mem.params.wv idx).Finite ∧ |numerical32 (getB32 s.mem.params.wv idx)| ≤ 11 / 100 ∧
    (getB32 s.mem.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 s.mem.traces.vWv idx) ∧
    numerical32 (getB32 s.mem.traces.vWv idx) ≤ 1024 ∧
    (percSlotKind u k = 1 →
      -(1 / 1000) * |w0| - 2 / 100000 ≤
        rSign rPos * w0 * numerical32 (getB32 s.mem.params.wv idx) ∧
      (2 / 10000 ≤ |w0| * g0Val u →
        258 / 10000 * |w0| ≤ rSign rPos * w0 * numerical32 (getB32 s.mem.params.wv idx)) ∧
      (94 / 100) * (|w0| * g0Val u * numerical32 cPos32) - 35 / 1000000 ≤
        numerical32 (getB32 s.mem.traces.vWv idx)) ∧
    (percSlotKind u k = 2 →
      |w0| * g0Val u * |numerical32 (getB32 s.mem.params.wv idx)| ≤
        (60 / 10000) * (|w0| * g0Val u) + 8 / 1000000 ∧
      (96 / 100) * (|w0| * g0Val u * (2 - g0Val u) * numerical32 cPos32) - 11 / 1000000 ≤
        numerical32 (getB32 s.mem.traces.vWv idx))
  wv_odd : ∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 → u % 2 = 1 →
    percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
    let wc := getB32 s.mem.params.wv (u * 16 + k1)
    let wm := getB32 s.mem.params.wv (u * 16 + k2)
    let j1 : ℚ := percOddC seed a0 u + percOddM seed a0 u
    let j2 : ℚ := percOddC seed a0 u - percOddM seed a0 u
    wc.Finite ∧ |numerical32 wc| ≤ 101 / 1000 ∧ wm.Finite ∧ |numerical32 wm| ≤ 101 / 1000 ∧
    |numerical32 wc + numerical32 wm| ≤ 156 / 1000 ∧
    |-numerical32 wc + numerical32 wm| ≤ 101 / 1000 ∧
    (getB32 s.mem.traces.vWv (u * 16 + k1)).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.vWv (u * 16 + k1)) ∧
    numerical32 (getB32 s.mem.traces.vWv (u * 16 + k1)) ≤ 1024 ∧
    (getB32 s.mem.traces.vWv (u * 16 + k2)).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.vWv (u * 16 + k2)) ∧
    numerical32 (getB32 s.mem.traces.vWv (u * 16 + k2)) ≤ 1024 ∧
    -(26 / 10000) * (|j1| * g0Val u * numerical32 cPos32) - 6 / 1000000 ≤
      rSign rPos * j1 * g0Val u * numerical32 cPos32 * (numerical32 wc + numerical32 wm) ∧
    -(10 / 10000) * (|j2| * g0Val u * numerical32 cPos32) - 2 / 1000000 ≤
      rSign rPos * j2 * g0Val u * numerical32 cPos32 * (-numerical32 wc + numerical32 wm)
  hCur_props : ∀ i, i < 16 → (getB32 s.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s.mem.dyn.hCur i)| ≤
      g0Val i * (1 - g0Val i) * (503 / 10000) + g0Val i * (102 / 1000) + 1 / 100000 ∧
    (i % 2 = 0 →
      |percW0 seed a0 i| * |numerical32 (getB32 s.mem.dyn.hCur i)| ≤
        |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (503 / 10000) +
          |percW0 seed a0 i| * g0Val i * (15 / 10000) + 8 / 1000000 ∧
      -(15 / 10000) * (|percW0 seed a0 i| * g0Val i) - 9 / 1000000 ≤
        rSign rPos * percW0 seed a0 i * numerical32 (getB32 s.mem.dyn.hCur i) ∧
      (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
        (27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i) - 9 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 s.mem.dyn.hCur i))) ∧
    (i % 2 = 1 →
      let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
      -(20 / 10000) * (|j1| * g0Val i) - 9 / 1000000 ≤
        rSign rPos * j1 * numerical32 (getB32 s.mem.dyn.hCur i) ∧
      (|j2| ≤ 283 / 10000 →
        -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) -
          (55 / 100000) * g0Val i - 9 / 1000000 ≤
          rSign rPos * j2 * numerical32 (getB32 s.mem.dyn.hCur i)) ∧
      (283 / 10000 < |j2| →
        -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) -
          (14 / 10000) * (|j2| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * j2 * numerical32 (getB32 s.mem.dyn.hCur i)))
  eBg_props : ∀ i, i < 16 → (getB32 s.mem.traces.eBg i).Finite ∧
    |numerical32 (getB32 s.mem.traces.eBg i)| ≤ 1 / 10
  eWg_zero : ∀ idx, IsZero32 (getB32 s.mem.traces.eWg idx)
  eBv_props : ∀ i, i < 16 → (getB32 s.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s.mem.traces.eBv i) ∧
    numerical32 (getB32 s.mem.traces.eBv i) ≤ 1 ∧
    numerical32 (getB32 s.mem.traces.eBv i) ≤ (5 / 2) * (g0Val i * (2 - g0Val i)) + 2 / 10000
  eWv_props : ∀ u k, u < 16 → k < 16 → (getB32 s.mem.traces.eWv (u * 16 + k)).Finite ∧
    |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k))| ≤ 1 ∧
    (percSlotKind u k = 0 → IsZero32 (getB32 s.mem.traces.eWv (u * 16 + k))) ∧
    (percSlotKind u k = 1 →
      numerical32 (getB32 s.mem.traces.eWv (u * 16 + k)) ≤ 1 / 10000 ∧
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k))| ≤
        g0Val u * numerical32 cPos32 + 2 / 10000) ∧
    (percSlotKind u k = 2 →
      |numerical32 (getB32 s.mem.traces.eWv (u * 16 + k))| ≤
        g0Val u * (2 - g0Val u) * numerical32 cPos32 + 2 / 10000)
  prev_eq : ∃ pr : Acorn.Cslu.CsluPrevRecord 2, s.prev = some pr ∧
    pr.base.action = a0 ∧
    pr.base.qVal.Finite ∧
    621 / 10000 ≤ rSign rPos * numerical32 pr.base.qVal ∧
    rSign rPos * numerical32 pr.base.qVal ≤ 663 / 10000 ∧
    (∀ i, getB32 pr.base.obs i = .zero) ∧
    (∀ u, u < 64 → getB32 pr.base.feats u = .zero ∨ getB32 pr.base.feats u = ⟨0x80000000⟩) ∧
    (∀ u, getB32 pr.base.pPre u = .zero) ∧
    (∀ u, u < 64 → (getB32 pr.base.qPre u).Finite ∧ (u < 32 → getB32 pr.base.qPre u = .zero)) ∧
    pr.prevH = s.mem.dyn.hCur

structure PercInv5 (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface) : Prop where
  cfg_eq : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  stepCount_eq : s.stepCount = 5
  actRng_eq : s.actRng = Rng.advance 10 (csluSeedToRng seed)
  sigmaR_one : s.sigmaR = Binary32.one
  gtAccrualP0_zero : s.gtAccrualP0 = .zero
  gtAccrualP1_zero : s.gtAccrualP1 = .zero
  sizes : s.head.wBias.size = 2 ∧ s.head.wLin.size = 128 ∧ s.head.wNl.size = 128 ∧
    s.memHead.wMem.size = 32 ∧ s.sparse.valW.size = 512 ∧ s.sparse.valB.size = 64 ∧
    s.sparse.gateW.size = 512 ∧ s.sparse.gateB.size = 64 ∧ s.cross.gateWMem.size = 512 ∧
    s.mem.params.bg.size = 16 ∧ s.mem.params.bv.size = 16 ∧ s.mem.params.wg.size = 256 ∧
    s.mem.params.wv.size = 256
  mem_inIdx_eq : s.mem.wiring.inIdx = (percInit seed).mem.wiring.inIdx
  cross_idx_eq : s.cross.pool1ValIdx = (percInit seed).cross.pool1ValIdx
  wBias_a0 : (getB32 s.head.wBias a0.val).Finite ∧
    619 / 10000 ≤ rSign rPos * numerical32 (getB32 s.head.wBias a0.val) ∧
    rSign rPos * numerical32 (getB32 s.head.wBias a0.val) ≤ 627 / 10000
  wBias_a1 : (getB32 s.head.wBias (otherFin2 a0).val).Finite ∧
    655 / 10000 ≤ rSign rPos * numerical32 (getB32 s.head.wBias (otherFin2 a0).val) ∧
    rSign rPos * numerical32 (getB32 s.head.wBias (otherFin2 a0).val) ≤ 673 / 10000
  wLin_a0 : ∀ k, k < 64 → getB32 s.head.wLin (a0.val * 64 + k) =
    if 32 ≤ k ∧ k < 36 then (if rPos then wStepP else wStepM)
    else if 48 ≤ k ∧ k < 52 then (if rPos then wStepP else wStepM)
    else .zero
  wLin_a1 : ∀ k, k < 64 → (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)).Finite ∧
    (32 ≤ k ∧ k < 36 →
      |numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) -
        (-rSign rPos * numerical32 cPos32 / 512)| ≤ 15 / 1000000) ∧
    (48 ≤ k ∧ k < 52 →
      |numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) -
        (rSign rPos * numerical32 cPos32 / 512)| ≤ 15 / 1000000) ∧
    (¬ (32 ≤ k ∧ k < 36) → ¬ (48 ≤ k ∧ k < 52) →
      numerical32 (getB32 s.head.wLin ((otherFin2 a0).val * 64 + k)) = 0)
  wNl_p0_a0 : ∀ u, u < 32 → (getB32 s.head.wNl (a0.val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl (a0.val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats0 seed) u)| ≤ 1 / 100000
  wNl_p0_a1 : ∀ u, u < 32 → (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u)).Finite ∧
    |numerical32 (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u))| ≤ percB0 u / 500 ∧
    |numerical32 (getB32 s.head.wNl ((otherFin2 a0).val * 64 + u)) -
      rSign rPos * (1 / 512) * numerical32 (getB32 (percFeats1 seed) u)| ≤ 3 / 100000
  wNl_p1 : ∀ a : Fin 2, ∀ u, 32 ≤ u → u < 64 →
    (getB32 s.head.wNl (a.val * 64 + u)).Finite ∧
    numerical32 (getB32 s.head.wNl (a.val * 64 + u)) = percWNl0 seed a u
  wMem_a0 : ∀ i, i < 16 → (getB32 s.memHead.wMem (a0.val * 16 + i)).Finite ∧
    |numerical32 (getB32 s.memHead.wMem (a0.val * 16 + i)) - percW0 seed a0 i| ≤ 2 / 100000
  wMem_a1 : ∀ i, i < 16 → (getB32 s.memHead.wMem ((otherFin2 a0).val * 16 + i)).Finite ∧
    |numerical32 (getB32 s.memHead.wMem ((otherFin2 a0).val * 16 + i)) -
      percW0 seed (otherFin2 a0) i| ≤ 1 / 10000
  valW_eq : ∀ k, (getB32 s.sparse.valW k).Finite ∧
    numerical32 (getB32 s.sparse.valW k) = numerical32 (getB32 (percInit seed).sparse.valW k) ∧
    (∀ u, 32 ≤ u → u < 64 → getB32 s.sparse.valW (u * 8) = Binary32.one)
  gateW_eq : ∀ k, (getB32 s.sparse.gateW k).Finite ∧
    numerical32 (getB32 s.sparse.gateW k) = numerical32 (getB32 (percInit seed).sparse.gateW k)
  valB_bound : ∀ u, u < 64 → (getB32 s.sparse.valB u).Finite ∧
    (u < 32 → u % 2 = 0 → getB32 s.sparse.valB u = .zero) ∧
    (u < 32 → |numerical32 (getB32 s.sparse.valB u)| ≤ 192 / 10000) ∧
    (32 ≤ u → getB32 s.sparse.valB u = .zero)
  gateB_props : ∀ u, u < 64 → (getB32 s.sparse.gateB u).Finite ∧
    (u < 32 → u % 2 = 0 → getB32 s.sparse.gateB u = .zero) ∧
    (u < 32 → |numerical32 (getB32 s.sparse.gateB u)| ≤ 192 / 10000) ∧
    (32 ≤ u → |numerical32 (getB32 s.sparse.gateB u)| ≤ 2 / 100) ∧
    (32 ≤ u → percPool1Support (u - 32) = false →
      numerical32 (getB32 s.sparse.gateB u) = 0) ∧
    ((u = 38 ∨ u = 51) →
      -(2 / 100000) ≤ rSign rPos * percWNl0 seed a0 u *
        numerical32 (getB32 s.sparse.gateB u)) ∧
    ((u = 41 ∨ u = 54) → |numerical32 (getB32 s.sparse.gateB u)| ≤ 19 / 10000)
  gwMem_eq : ∀ u i, u < 32 → i < 16 → (getB32 s.cross.gateWMem (u * 16 + i)).Finite ∧
    numerical32 (getB32 s.cross.gateWMem (u * 16 + i)) = percGW0 seed u i
  bg_props : ∀ i, i < 16 → (getB32 s.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      6 / 100 ∧
    (i % 2 = 1 →
      numerical32 (getB32 s.mem.params.bg i) = numerical32 (Acorn.Cslu.initBgForUnit i))
  wg_zero : ∀ idx, getB32 s.mem.params.wg idx = .zero
  bv_even : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 12 / 100 ∧
    |percW0 seed a0 i| * g0Val i * |numerical32 (getB32 s.mem.params.bv i)| ≤
      (95 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000
  bv_odd : ∀ i, i < 16 → i % 2 = 1 →
    let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
    let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
    (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ 101 / 1000 ∧
    -(14 / 10000) * (|j1| * g0Val i) - 6 / 1000000 ≤
      rSign rPos * j1 * g0Val i * numerical32 (getB32 s.mem.params.bv i) ∧
    (|j2| ≤ 283 / 10000 →
      -(55 / 100000) * g0Val i - 6 / 1000000 ≤
        rSign rPos * j2 * g0Val i * numerical32 (getB32 s.mem.params.bv i)) ∧
    (283 / 10000 < |j2| →
      -(14 / 10000) * (|j2| * g0Val i) - 6 / 1000000 ≤
        rSign rPos * j2 * g0Val i * numerical32 (getB32 s.mem.params.bv i))
  wv_inactive : ∀ u k, u < 16 → k < 16 → percSlotKind u k = 0 →
    getB32 s.mem.params.wv (u * 16 + k) = .zero
  wv_even : ∀ u k, u < 16 → k < 16 → u % 2 = 0 →
    let idx := u * 16 + k
    let w0 := percW0 seed a0 u
    (getB32 s.mem.params.wv idx).Finite ∧ |numerical32 (getB32 s.mem.params.wv idx)| ≤ 13 / 100 ∧
    (percSlotKind u k = 1 →
      -(16 / 10000) * |w0| - 2 / 100000 ≤
        rSign rPos * w0 * numerical32 (getB32 s.mem.params.wv idx) ∧
      (2 / 10000 ≤ |w0| * g0Val u →
        25 / 1000 * |w0| ≤ rSign rPos * w0 * numerical32 (getB32 s.mem.params.wv idx))) ∧
    (percSlotKind u k = 2 →
      |w0| * g0Val u * |numerical32 (getB32 s.mem.params.wv idx)| ≤
        (67 / 10000) * (|w0| * g0Val u) + 8 / 1000000)
  wv_odd : ∀ u k1 k2, u < 16 → k1 < 16 → k2 < 16 → u % 2 = 1 →
    percSlotKind u k1 = 1 → percSlotKind u k2 = 2 →
    let wc := getB32 s.mem.params.wv (u * 16 + k1)
    let wm := getB32 s.mem.params.wv (u * 16 + k2)
    let j1 : ℚ := percOddC seed a0 u + percOddM seed a0 u
    let j2 : ℚ := percOddC seed a0 u - percOddM seed a0 u
    wc.Finite ∧ |numerical32 wc| ≤ 101 / 1000 ∧ wm.Finite ∧ |numerical32 wm| ≤ 101 / 1000 ∧
    |numerical32 wc + numerical32 wm| ≤ 156 / 1000 ∧
    |-numerical32 wc + numerical32 wm| ≤ 101 / 1000 ∧
    -(26 / 10000) * (|j1| * g0Val u * numerical32 cPos32) - 6 / 1000000 ≤
      rSign rPos * j1 * g0Val u * numerical32 cPos32 * (numerical32 wc + numerical32 wm) ∧
    -(10 / 10000) * (|j2| * g0Val u * numerical32 cPos32) - 2 / 1000000 ≤
      rSign rPos * j2 * g0Val u * numerical32 cPos32 * (-numerical32 wc + numerical32 wm)
  hCur_props : ∀ i, i < 16 → (getB32 s.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s.mem.dyn.hCur i)| ≤
      g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
        g0Val i * (2 - g0Val i) * (115 / 1000) + 2 / 100000 ∧
    (i % 2 = 0 →
      |percW0 seed a0 i| * |numerical32 (getB32 s.mem.dyn.hCur i)| ≤
        |percW0 seed a0 i| * g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
          |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (20 / 10000) +
          |percW0 seed a0 i| * g0Val i * (85 / 10000) + 20 / 1000000 ∧
      -(18 / 10000) * (|percW0 seed a0 i| * g0Val i) - 17 / 1000000 ≤
        rSign rPos * percW0 seed a0 i * numerical32 (getB32 s.mem.dyn.hCur i)) ∧
    (i % 2 = 1 →
      let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
      |numerical32 (getB32 s.mem.dyn.hCur i)| ≤
        g0Val i * (1 - g0Val i) ^ 2 * (503 / 10000) +
          g0Val i * (2 - g0Val i) * (102 / 1000) + 2 / 100000 ∧
      -(20 / 10000) * (|j1| * g0Val i * (1 - g0Val i)) -
        (14 / 10000) * (|j1| * g0Val i) - (1 - g0Val i) * (9 / 1000000) - 7 / 1000000 ≤
        rSign rPos * j1 * numerical32 (getB32 s.mem.dyn.hCur i) ∧
      (|j2| ≤ 283 / 10000 →
        -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) ^ 2 -
          (55 / 100000) * g0Val i * (2 - g0Val i) - 16 / 1000000 ≤
          rSign rPos * j2 * numerical32 (getB32 s.mem.dyn.hCur i)) ∧
      (283 / 10000 < |j2| →
        -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) ^ 2 -
          (14 / 10000) * (|j2| * g0Val i * (2 - g0Val i)) - 16 / 1000000 ≤
          rSign rPos * j2 * numerical32 (getB32 s.mem.dyn.hCur i)))


theorem percW0_abs_le (seed : UInt64) (a0 : Fin 2) (i : Nat) (hi : i < 16) :
    |percW0 seed a0 i| ≤ 885 / 10000 := by
  have hI := cslu_init_perc_props seed
  unfold percW0
  by_cases hEv : i % 2 = 0
  · have hW := hI.wMem i hi hEv
    rcases a0 with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simpa using hW.2.2.1
    · simpa using hW.2.2.2.1
  · rw [hI.wMemOdd a0 i hi (by omega), b32_zero_num, abs_zero]; norm_num

private theorem percOddTerm_abs_le (seed : UInt64) (a0 : Fin 2) (u pu i : Nat)
    (hu1 : 32 ≤ u) (hu2 : u < 64) (hpu : pu < 32) (hi : i < 16) :
    |percWNl0 seed a0 u * percTanhC * percGW0 seed pu i| ≤ 1415 / 100000 := by
  have hI := cslu_init_perc_props seed
  have hW : |percWNl0 seed a0 u| ≤ 620 / 10000 := by
    unfold percWNl0
    rcases a0 with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simpa using (hI.wNlP1 u hu1 hu2).2.2.1
    · simpa using (hI.wNlP1 u hu1 hu2).2.2.2.1
  have hT := percTanhC_bounds
  have hTA : |percTanhC| ≤ 643 / 1000 := by
    rw [abs_of_nonneg (by linarith only [hT.2.1])]; exact hT.2.2
  have hG : |percGW0 seed pu i| ≤ 3537 / 10000 := (hI.gateWMem pu i hpu hi).2.2
  rw [abs_mul, abs_mul]
  have h1 : |percWNl0 seed a0 u| * |percTanhC| ≤ (620 / 10000) * (643 / 1000) :=
    mul_le_mul hW hTA (abs_nonneg _) (by norm_num)
  exact (mul_le_mul h1 hG (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem percOddC_abs_le (seed : UInt64) (a0 : Fin 2) (i : Nat) (hi : i < 16) :
    |percOddC seed a0 i| ≤ 283 / 10000 := by
  unfold percOddC
  have h1 := percOddTerm_abs_le seed a0 38 6 i (by omega) (by omega) (by omega) hi
  have h2 := percOddTerm_abs_le seed a0 51 19 i (by omega) (by omega) (by omega) hi
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

theorem percOddM_abs_le (seed : UInt64) (a0 : Fin 2) (i : Nat) (hi : i < 16) :
    |percOddM seed a0 i| ≤ 283 / 10000 := by
  unfold percOddM
  have h1 := percOddTerm_abs_le seed a0 41 9 i (by omega) (by omega) (by omega) hi
  have h2 := percOddTerm_abs_le seed a0 54 22 i (by omega) (by omega) (by omega) hi
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])


theorem perc1_rew_admit (rPos : Bool) :
    Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (if rPos then Binary32.one else perceivingNegOne32) =
      if rPos then Binary32.one else perceivingNegOne32 := by
  cases rPos <;> unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps <;> decide

theorem perc1_rew_fin (rPos : Bool) :
    (if rPos then Binary32.one else perceivingNegOne32).Finite := by
  cases rPos <;> decide

theorem perc1_rew_val (rPos : Bool) :
    numerical32 (if rPos then Binary32.one else perceivingNegOne32) = rSign rPos := by
  cases rPos
  · simp only [rSign, Bool.false_eq_true, ↓reduceIte]
    rw [show perceivingNegOne32 = Binary32.one.negate by decide, negOne32_val]
  · simp only [rSign, ↓reduceIte]; exact b32_one_num

theorem perc1_rew_cases (rPos : Bool) :
    (if rPos then Binary32.one else perceivingNegOne32) = .zero ∨
    (if rPos then Binary32.one else perceivingNegOne32) = Binary32.one ∨
    (if rPos then Binary32.one else perceivingNegOne32) = Binary32.one.negate := by
  cases rPos
  · right; right; decide
  · right; left; rfl

theorem perc1_rew_rn (rPos : Bool) (bcfg : Config)
    (h1 : bcfg.lambdaV = defaultLambdaV)
    (h2 : bcfg.oneMinusLambdaV = defaultOneMinusLambdaV)
    (h3 : bcfg.normMin = defaultNormMin) :
    applyRewNorm defaultR2A2CapOps bcfg Binary32.one
      (if rPos then Binary32.one else perceivingNegOne32) =
      (Binary32.one, if rPos then Binary32.one else perceivingNegOne32) := by
  unfold applyRewNorm; dsimp only; rw [h1, h2, h3]
  cases rPos <;> decide

theorem perc3_wStep_fin_bound (rPos : Bool) :
    (if rPos then wStepP else wStepM).Finite ∧
    |numerical32 (if rPos then wStepP else wStepM)| ≤ 1 := by
  cases rPos
  · exact ⟨wStepM_fin, by simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num]; norm_num⟩
  · exact ⟨wStepP_fin, by simp only [↓reduceIte, wStepP_num]; norm_num⟩

theorem perc3_wStep_num_ne_zero (rPos : Bool) :
    numerical32 (if rPos then wStepP else wStepM) ≠ 0 := by
  cases rPos <;> simp only [Bool.false_eq_true, ↓reduceIte, wStepM_num, wStepP_num] <;> norm_num


theorem rtrlTrace32_zero_of_zero (ePrev g dLoc : Binary32)
    (he : IsZero32 ePrev) (hg : g.Finite) (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 1)
    (hd : IsZero32 dLoc) :
    IsZero32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc) := by
  unfold Acorn.Cslu.rtrlTrace32; dsimp only
  rw [admit32_of_finite ePrev he.1, admit32_of_finite g hg, admit32_of_finite dLoc hd.1]
  have hWG := Conversion.widen_finite g hg
  have hWGV := numerical_widen_exact g hg
  have hOm := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g) one64_finite hWG
    (by rw [one64_val, hWGV, abs_le]; constructor <;> linarith only [hg0, hg1])
  have hWEZ : IsZero64 (Conversion.widen ePrev) :=
    ⟨Conversion.widen_finite ePrev he.1, (numerical_widen_exact ePrev he.1).trans he.2⟩
  have hWDZ : IsZero64 (Conversion.widen dLoc) :=
    ⟨Conversion.widen_finite dLoc hd.1, (numerical_widen_exact dLoc hd.1).trans hd.2⟩
  have hMul := mul64_zero_right hOm.1 hWEZ
  have hNar : IsZero32 (Conversion.narrow
      (((PortableTrig.one64.sub (Conversion.widen g)).mul (Conversion.widen ePrev)).add
        (Conversion.widen dLoc))) := by
    rcases isZero64_cases hMul with h0 | h0 <;> rcases isZero64_cases hWDZ with h1 | h1 <;>
      rw [h0, h1]
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  rw [admit32_of_finite _ hNar.1]
  exact hNar

theorem cPos32_bounds_s :
    76 / 100 ≤ numerical32 cPos32 ∧ numerical32 cPos32 ≤ 77 / 100 := by
  rw [cPos32_num]; constructor <;> norm_num

theorem negZero32_num_s : numerical32 ⟨0x80000000⟩ = 0 := by decide

theorem r2a2BetaBiasInit_bounds_s :
    -16 ≤ numerical32 r2a2BetaBiasInitConst ∧
    numerical32 r2a2BetaBiasInitConst ≤ numerical32 r2a2BetaBiasMaxConst ∧
    numerical32 r2a2BetaBiasInitConst ≤ -253 / 100 := by
  rw [r2a2BetaBiasInit_num, r2a2BetaBiasMax_num]; refine ⟨by norm_num, by norm_num, by norm_num⟩


theorem forwardBankCslu_pPre_size {w : WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs hNext : Array Binary32) (hBSz : state.cfg.baseCfg.bankSize = 64) :
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state obs hNext).val.2.1.size =
      64 := by
  unfold Acorn.Cslu.forwardBankCsluCosted foldNatCosted; dsimp only; rw [hBSz]
  have hLoop : ∀ rem start (acc : Array Binary32 × Array Binary32 × Array Binary32),
      start + rem = 64 → acc.2.1.size = start →
      (foldNatRecCosted rem start acc fun (fs, ps, qs) k =>
        CostedWith.bind
          (CostedWith.ite (decide (k < 64 / 2))
            (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg
              state.sparse obs k)
            (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg
              state.sparse state.cross obs hNext k))
          fun (f, p, q) =>
            CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q)).val.2.1.size = 64 := by
    intro rem; induction rem with
    | zero =>
      intro start acc hS hSz; unfold foldNatRecCosted; rw [CostedWith.op_val]; omega
    | succ rem ih =>
      intro start acc hS hSz
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      exact ih (start + 1) _ (by omega) (by simp [hSz])
  exact hLoop 64 0 (Array.mkEmpty 64, Array.mkEmpty 64, Array.mkEmpty 64) rfl rfl


theorem updateBlockBetas_signedZero_xs (cfg : Config) (block : Block) (count base nTot : Nat)
    (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBound : base + count ≤ nTot)
    (hXs : ∀ i, i < count → getB32 xs i = .zero ∨ getB32 xs i = ⟨0x80000000⟩)
    (hBetas : ∀ i, i < nTot → getB32 betas i = r2a2BetaLinInitConst)
    (hVs : ∀ i, getB32 vs i = .zero)
    (hBetaMin : cfg.betaMin = defaultBetaMin)
    (hBetaMax : cfg.betaMaxOf block = r2a2BetaLinMaxConst)
    (hEta : cfg.etaOf block = defaultEtaLin ∨ cfg.etaOf block = defaultEtaNl) :
    let res := (updateBlockBetasCosted defaultR2A2CapOps cfg block count base td xs betas hs vs).val
    (∀ i, i < nTot → getB32 res.1 i = r2a2BetaLinInitConst) ∧
    (∀ i, i < nTot → getB32 res.2.1 i = r2a2BetaLinInitConst) ∧
    res.2.2.1 = Binary32.one ∧
    (∀ i, getB32 res.2.2.2 i = .zero) := by
  have hDbZero : ∀ xi hi vOld, xi = .zero ∨ xi = ⟨0x80000000⟩ →
      computeDb defaultR2A2CapOps cfg td xi hi vOld = (vOld, .zero) := fun xi _ _ hXi => by
    unfold computeDb
    have hAbs : (abs32 xi == .zero) = true := by rcases hXi with rfl | rfl <;> decide
    rw [ite_eq_left hAbs]
  have hUpdBeta : updateBetaOp defaultR2A2CapOps cfg block r2a2BetaLinInitConst .zero =
      r2a2BetaLinInitConst := by
    dsimp only [updateBetaOp, defaultR2A2CapOps, updateBeta32]
    rw [hBetaMin, hBetaMax]; decide
  have hTermZero : ∀ (xi : Binary32), xi = .zero ∨ xi = ⟨0x80000000⟩ →
      admitOp defaultR2A2CapOps
        (Binary32.zero.add (admitOp defaultR2A2CapOps
          ((stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst).mul (xi.mul xi)))) = .zero := by
    intro xi hXi
    rw [show stepSizeOp defaultR2A2CapOps r2a2BetaLinInitConst = r2a2AlphaLinInitConst from
      r2a2_stepSize_linInit]
    rcases hXi with rfl | rfl <;> (unfold admitOp defaultR2A2CapOps; decide)
  have hSetConst : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, i < nTot → getB32 arr i = r2a2BetaLinInitConst) →
      ∀ i, i < nTot → getB32 (setB32 arr idx r2a2BetaLinInitConst) i = r2a2BetaLinInitConst := by
    intro arr idx hA i hi
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i _ hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i hi
    · rw [getB32_setB32_ne arr idx i _ hEq]; exact hA i hi
  have hSetZero : ∀ (arr : Array Binary32) (idx : Nat),
      (∀ i, getB32 arr i = .zero) →
      ∀ i, getB32 (setB32 arr idx .zero) i = .zero := by
    intro arr idx hA i
    by_cases hEq : i = idx
    · subst hEq
      by_cases hLt : i < arr.size
      · exact getB32_setB32_eq arr i .zero hLt
      · unfold setB32; rw [dite_eq_right hLt]; exact hA i
    · rw [getB32_setB32_ne arr idx i .zero hEq]; exact hA i
  have hLoop : ∀ rem i (bArr vArr : Array Binary32), i + rem = count →
      (∀ j, j < nTot → getB32 bArr j = r2a2BetaLinInitConst) →
      (∀ j, getB32 vArr j = .zero) →
      let out := foldNatRec rem i (bArr, Binary32.zero, vArr) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 p.2.2 idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 p.1 idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 p.1 idx bNew, admitOp defaultR2A2CapOps (p.2.1.add term), setB32 p.2.2 idx vNew))
      (∀ j, j < nTot → getB32 out.1 j = r2a2BetaLinInitConst) ∧
      out.2.1 = .zero ∧
      (∀ j, getB32 out.2.2 j = .zero) := by
    intro rem; induction rem with
    | zero => intro _ bArr vArr _ hB hV; exact ⟨hB, rfl, hV⟩
    | succ rem ih =>
      intro i bArr vArr hSum hB hV
      unfold foldNatRec; dsimp only
      have hIdxLt : base + i < nTot := by omega
      have hILt : i < count := by omega
      rw [hV (base + i), hDbZero _ _ _ (hXs i hILt), hB (base + i) hIdxLt, hUpdBeta,
        hTermZero _ (hXs i hILt)]
      exact ih (i + 1) _ _ (by omega) (hSetConst bArr _ hB) (hSetZero vArr _ hV)
  unfold updateBlockBetasCosted
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  simp only [CostedWith.op_val]
  have hL := hLoop count 0 betas vs (Nat.zero_add count) hBetas hVs
  have hNotLt : (cfg.etaOf block).less
      (foldNatRec count 0 (betas, Binary32.zero, vs) (fun p k =>
        let idx := base + k
        let xi := getB32 xs k
        let (vNew, dB) := computeDb defaultR2A2CapOps cfg td xi (getB32 hs idx) (getB32 p.2.2 idx)
        let bNew := updateBetaOp defaultR2A2CapOps cfg block (getB32 p.1 idx) dB
        let term := admitOp defaultR2A2CapOps ((stepSizeOp defaultR2A2CapOps bNew).mul (xi.mul xi))
        (setB32 p.1 idx bNew, admitOp defaultR2A2CapOps (p.2.1.add term),
          setB32 p.2.2 idx vNew))).2.1 =
      false := by
    rw [hL.2.1]
    rcases hEta with h | h <;> rw [h] <;> decide
  rw [CostedWith.ite_val, ite_eq_right (by rw [hNotLt]; exact Bool.false_ne_true),
    CostedWith.op_val]
  exact ⟨hL.1, hL.1, rfl, hL.2.2⟩

theorem csluStep32_small_approx (hPrev g v : Binary32)
    (hh : hPrev.Finite) (hg : g.Finite) (hv : v.Finite)
    (hhB : |numerical32 hPrev| ≤ 1 / 2)
    (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 3 / 4)
    (hvB : |numerical32 v| ≤ 1 / 2) :
    let out := Acorn.Cslu.csluStep32 hPrev g v
    out.Finite ∧
    |numerical32 out - ((1 - numerical32 g) * numerical32 hPrev +
      numerical32 g * numerical32 v)| ≤ 1 / 1000000 := by
  dsimp only
  unfold Acorn.Cslu.csluStep32
  rw [admit32_of_finite hPrev hh, admit32_of_finite g hg, admit32_of_finite v hv]
  have hWH := Conversion.widen_finite hPrev hh
  have hWG := Conversion.widen_finite g hg
  have hWV := Conversion.widen_finite v hv
  have hWHV := numerical_widen_exact hPrev hh
  have hWGV := numerical_widen_exact g hg
  have hWVV := numerical_widen_exact v hv
  have hOm := binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g) one64_finite hWG
    (by rw [one64_val, hWGV, abs_le]; constructor <;> linarith only [hg0, hg1])
  have hOmB : |numerical64 (PortableTrig.one64.sub (Conversion.widen g))| ≤ 11 / 10 := by
    have h1 := abs_le.mp hOm.2; rw [one64_val, hWGV] at h1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hg0, hg1]
  have hL := binary64_mul_finite_error _ (Conversion.widen hPrev) hOm.1 hWH (by
    rw [hWHV, abs_mul]
    exact (mul_le_mul hOmB hhB (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hLErr : |numerical64 ((PortableTrig.one64.sub (Conversion.widen g)).mul
      (Conversion.widen hPrev)) - (1 - numerical32 g) * numerical32 hPrev| ≤ 1 / 100000000 := by
    have h1 := abs_le.mp hL.2; rw [hWHV] at h1
    have h2 := hOm.2; rw [one64_val, hWGV] at h2
    have hM : |(numerical64 (PortableTrig.one64.sub (Conversion.widen g)) -
        (1 - numerical32 g)) * numerical32 hPrev| ≤ 1 / 1000000000 := by
      rw [abs_mul]
      exact (mul_le_mul h2 hhB (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hM' := abs_le.mp hM
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hM'.1, hM'.2]
  have hLB : |numerical64 ((PortableTrig.one64.sub (Conversion.widen g)).mul
      (Conversion.widen hPrev))| ≤ 11 / 20 := by
    have h1 := abs_le.mp hLErr
    have hP : |(1 - numerical32 g) * numerical32 hPrev| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hg1])]
      nlinarith only [hg0, hg1, hhB, abs_nonneg (numerical32 hPrev)]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hProdB : |numerical32 g * numerical32 v| ≤ 3 / 8 := by
    rw [abs_mul, abs_of_nonneg hg0]; nlinarith only [hg0, hg1, hvB, abs_nonneg (numerical32 v)]
  have hR := binary64_mul_finite_error (Conversion.widen g) (Conversion.widen v) hWG hWV
    (by rw [hWGV, hWVV]; exact hProdB.trans (by norm_num))
  have hRB : |numerical64 ((Conversion.widen g).mul (Conversion.widen v))| ≤ 2 / 5 := by
    have h1 := abs_le.mp hR.2; rw [hWGV, hWVV] at h1
    have h2 := abs_le.mp hProdB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  set sum64 := ((PortableTrig.one64.sub (Conversion.widen g)).mul (Conversion.widen hPrev)).add
    ((Conversion.widen g).mul (Conversion.widen v))
  have hAdd := binary64_add_finite_error _ _ hL.1 hR.1 (by
    have hT := abs_add_le
      (numerical64 ((PortableTrig.one64.sub (Conversion.widen g)).mul (Conversion.widen hPrev)))
      (numerical64 ((Conversion.widen g).mul (Conversion.widen v)))
    linarith only [hT, hLB, hRB])
  have hSumErr : |numerical64 sum64 -
      ((1 - numerical32 g) * numerical32 hPrev + numerical32 g * numerical32 v)| ≤
      1 / 10000000 := by
    have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hLErr
    have h3 := abs_le.mp hR.2; rw [hWGV, hWVV] at h3
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hSumB : |numerical64 sum64| ≤ 1 := by
    have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hLB; have h3 := abs_le.mp hRB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hNar := narrow_err_le_s sum64 hAdd.1 0 (1 / 10000000) (by decide) (by decide)
    (by norm_num) (by simpa using hSumB)
  rw [admit32_of_finite _ hNar.1]
  refine ⟨hNar.1, ?_⟩
  have h1 := abs_le.mp hNar.2; have h2 := abs_le.mp hSumErr
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem sum_g0Val_even_mul_one_sub_le :
    ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ≤ 12567 / 16384 := by
  have hLe : ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ≤
      ∑ k ∈ Finset.range 8, initGateUpper (2 * k) * (1 - initGateUpper (2 * k)) :=
    Finset.sum_le_sum fun k hk => by
      have hk8 : k < 8 := Finset.mem_range.mp hk
      have hG := g0Val_all_bounds (2 * k) (by omega)
      have hD : 2 * (2 * k / 2) = 2 * k := by omega
      have hU : g0Val (2 * k) ≤ initGateUpper (2 * k) := by
        have h := hG.2.1; rwa [hD] at h
      have hUHalf : initGateUpper (2 * k) ≤ 1 / 2 := by
        unfold initGateUpper
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
          k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num
      nlinarith only [hG.1, hU, hUHalf]
  have hVal : ∑ k ∈ Finset.range 8, initGateUpper (2 * k) * (1 - initGateUpper (2 * k)) =
      12567 / 16384 := by
    simp [Finset.sum_range_succ, initGateUpper]; norm_num
  linarith only [hLe, hVal]


theorem percSlotKind_odd_exists (u : Nat) (hu : u < 16) (hOdd : u % 2 = 1) :
    (∃ k1, k1 < 16 ∧ percSlotKind u k1 = 1) ∧ (∃ k2, k2 < 16 ∧ percSlotKind u k2 = 2) := by
  revert u; decide

theorem percSlotKind_odd_unique (u k1 k2 : Nat) (hu : u < 16) (hk1 : k1 < 16)
    (hk2 : k2 < 16) (hOdd : u % 2 = 1) (hNe0 : percSlotKind u k1 ≠ 0)
    (hEq : percSlotKind u k1 = percSlotKind u k2) : k1 = k2 := by
  have hAll : (List.range 16).all (fun u =>
      (List.range 16).all (fun k1 =>
        (List.range 16).all (fun k2 =>
          !(u % 2 == 1) || (percSlotKind u k1 == 0) ||
            !(percSlotKind u k1 == percSlotKind u k2) || (k1 == k2)))) = true := by
    decide
  have h1 := List.all_eq_true.mp hAll u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 k1 (List.mem_range.mpr hk1)
  have h3 := List.all_eq_true.mp h2 k2 (List.mem_range.mpr hk2)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h3
  rcases h3 with ((hNo | hZ) | hNe) | hK
  · exact absurd hOdd hNo
  · exact absurd hZ hNe0
  · exact absurd hEq hNe
  · exact hK


end AcornVerif.V2.CsluPerceiving
