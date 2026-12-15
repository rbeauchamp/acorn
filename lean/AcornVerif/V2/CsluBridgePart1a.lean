module

public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.Intent.CsluImplOps

import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung


def csluDefaultProbeSeedList : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def csluDefaultProbeSeedSupport : Finset UInt64 := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}
def csluDefaultProbeSeedDist : AcornVerif.Frame2.SeedDist UInt64 where
  support := csluDefaultProbeSeedSupport
  weight _ := 1 / 10
  nonneg _ _ := by norm_num
  sum_one := by
    have hCard : csluDefaultProbeSeedSupport.card = 10 := by decide
    rw [Finset.sum_const, hCard, nsmul_eq_mul]; norm_num

def csluSeedToRng (seed : UInt64) : Rng.Xoshiro256 :=
  Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)

theorem csluSeedToRng_0 : csluSeedToRng 0 =
    ⟨0x06c45d188009454f, 0xf88bb8a8724c81ec, 0x1b39896a51a8749b, 0x53cb9f0c747ea2ea⟩ := by decide
theorem csluSeedToRng_1 : csluSeedToRng 1 =
    ⟨0x382ff84cb27281e9, 0x6d1db36ccba982d2, 0xb4a0472e578069ae, 0xd31dadbda438bb33⟩ := by decide
theorem csluSeedToRng_2 : csluSeedToRng 2 =
    ⟨0x987bbcbfdd7e532f, 0xc3f2827affe7f664, 0x4fc446b53f17fb29, 0x58bc3cb37bc7b2b3⟩ := by decide
theorem csluSeedToRng_3 : csluSeedToRng 3 =
    ⟨0xf893a2eefb32555e, 0x71c18690ee42c90b, 0x71bb54d8d101b5b9, 0xc34d0bff90150280⟩ := by decide
theorem csluSeedToRng_4 : csluSeedToRng 4 =
    ⟨0x5488e7f7877e2b0b, 0x00da5869f155eb1d, 0xe8ea9e945063547e, 0x715e45650e51900f⟩ := by decide
theorem csluSeedToRng_5 : csluSeedToRng 5 =
    ⟨0xe1eb9bb664460c41, 0xd8ef386f27f10a03, 0xaf637dbb1bad612a, 0x22c3bda8665ee209⟩ := by decide
theorem csluSeedToRng_6 : csluSeedToRng 6 =
    ⟨0xd0d5127a96e8d90d, 0x1ef156bb76650c37, 0x7842841591543f1d, 0xd85ab7a2b154095a⟩ := by decide
theorem csluSeedToRng_7 : csluSeedToRng 7 =
    ⟨0xfed9eeb4936de39d, 0x6f9fb04b092bd30a, 0x260ffb0260bbbe5f, 0x082cfe8866fac366⟩ := by decide
theorem csluSeedToRng_8 : csluSeedToRng 8 =
    ⟨0xb0643a4e15e67e01, 0x893eb7db0dddbdb4, 0x10565dfd638744ca, 0x5ff76408568ac010⟩ := by decide
theorem csluSeedToRng_9 : csluSeedToRng 9 =
    ⟨0xe6984080bab12a02, 0x953aeb70673e29cb, 0x73d33b666a1e21da, 0x3fdabe86cbbeaa11⟩ := by decide

def csluRegimeShiftEmptyObs : StructuredObs 0 0 where
  tokens := []
  tokensBounded := Nat.zero_le 0
  scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate 0 false

def csluRegimeShiftPercept (mask : ActionMask binaryProbeInterface.maxActions)
    (reward : Binary32) : PolyPercept binaryProbeInterface where
  obs := csluRegimeShiftEmptyObs
  available := mask
  reward := reward
  signals := Vector.replicate 0 Binary32.zero

theorem relabelPolyPercept_csluRegimeShift
    (σ : PolyObsRelabel binaryProbeInterface)
    (mask : ActionMask binaryProbeInterface.maxActions) (reward : Binary32) :
    relabelPolyPercept σ (csluRegimeShiftPercept mask reward) =
      csluRegimeShiftPercept mask reward :=
  relabelPolyPercept_binaryProbe σ (csluRegimeShiftPercept mask reward)

def r2a2BiasScalarStep (sigmaR wOld bOld hOld vOld rew qAct qPrev : Binary32) :
    Binary32 × Binary32 × Binary32 × Binary32 × Binary32 :=
  let rewAdm := admit32 rew
  let ar := abs32 rewAdm
  let rn :=
    if ar == .zero then (sigmaR, .zero)
    else
      let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV sigmaR ar
      (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')
  let tdRaw := admit32 (rn.2.add ((defaultGamma.mul qAct).sub qPrev))
  let td := tdRaw.project ⟨0x43800000⟩
  let g := admit32 ((td.mul Binary32.one).mul hOld)
  let vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vOld (abs32 g)
  let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
  let lin := admit32 (defaultMetaStep.mul u)
  let dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
  let b0 := ((admit32 bOld).add (admit32 dB)).saturate defaultBetaMin r2a2BetaBiasMaxConst
  let a0 := stepSize32 b0
  let (bNew, effA) :=
    if defaultEtaBias.less a0 then
      let sc := admit32 (defaultEtaBias.div a0)
      (((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))).saturate
        defaultBetaMin r2a2BetaBiasMaxConst,
       admit32 (a0.mul sc))
    else (b0, a0)
  let stepB := effA.mul td
  let wNew := (wOld.add stepB).saturate defaultWeightBound.negate defaultWeightBound
  let decay := clampNonneg32 (Binary32.one.sub effA)
  let hNew := ((hOld.mul decay).add stepB).saturate defaultWeightBound.negate defaultWeightBound
  (rn.1, wNew, bNew, hNew, vNew)

theorem admitOp_finite (x : Binary32) : (admitOp defaultR2A2CapOps x).Finite := by
  dsimp only [admitOp, defaultR2A2CapOps, admitWord32]
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    unfold isFiniteBits32 at h
    have hlt := x.bits.toNat_lt
    have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
      change (x.bits.toNat >>> 23) &&& 255 = _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
      unfold Binary32.magnitude; rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 31
    have hNe255 : (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 := by
      intro hEq
      have hU : ((x.bits >>> 23) &&& 0xff) = 0xff := UInt32.toNat_inj.mp (hexp.trans hEq)
      rw [hU] at h; exact Bool.noConfusion h
    unfold Binary32.Finite; rw [hmag]; omega
  · rw [ite_eq_right h]; decide

theorem b32_signedZero_mul (z y : Binary32) (hz : z = .zero ∨ z = ⟨0x80000000⟩) (hy : y.Finite) :
    z.mul y = .zero ∨ z.mul y = ⟨0x80000000⟩ := by
  have hzF : z.Finite := by rcases hz with rfl | rfl <;> decide
  have hzN : numerical32 z = 0 := by rcases hz with rfl | rfl <;> decide
  have hAbs : |numerical32 z * numerical32 y| ≤ 512 := by
    rw [hzN, zero_mul, abs_zero]; norm_num
  have hF := (binary32_rounded_mul z y hzF hy hAbs).1
  have hR := binary32_mul_roundNearestEven z y hzF hy hF
  rw [hzN, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  have hNum0 : numerical32 (z.mul y) = 0 := by simpa using hR
  have hZ : Binary32.zero.Finite := by decide
  have hMag0 : (z.mul y).magnitude = 0 := by
    by_contra hNe
    have hK := le_antisymm
      ((numerical32_order (z.mul y) .zero hF hZ).mp (le_of_eq (hNum0.trans (by decide))))
      ((numerical32_order .zero (z.mul y) hZ hF).mp
        (le_of_eq ((by decide : numerical32 .zero = 0).trans hNum0.symm)))
    rw [Binary32.key_eq_negative] at hK
    cases hN : (z.mul y).negative <;> rw [hN] at hK
    · rw [ite_eq_right Bool.false_ne_true] at hK
      exact hNe (Int.ofNat.inj (hK.trans rfl))
    · rw [ite_eq_left rfl] at hK; change _ = (0 : Int) at hK; omega
  have hMod : (z.mul y).bits.toNat % 2 ^ 31 = 0 := by
    have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    have hA : ((z.mul y).bits &&& 0x7fffffff).toNat = 0 := hMag0
    rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hA; exact hA
  have hLt := (z.mul y).bits.toNat_lt
  have hCases : (z.mul y).bits.toNat = 0 ∨ (z.mul y).bits.toNat = 2 ^ 31 := by omega
  rcases hCases with h0 | h1
  · left; cases hE : z.mul y with
    | mk b => rw [hE] at h0; exact congrArg Binary32.mk (UInt32.toNat_inj.mp h0)
  · right; cases hE : z.mul y with
    | mk b => rw [hE] at h1; exact congrArg Binary32.mk (UInt32.toNat_inj.mp (h1.trans (by decide)))

theorem b32_add_signedZero_num (x z : Binary32) (hx : x.Finite)
    (hxB : |numerical32 x| ≤ 1024) (hz : z = .zero ∨ z = ⟨0x80000000⟩) :
    (x.add z).Finite ∧ numerical32 (x.add z) = numerical32 x := by
  have hzF : z.Finite := by rcases hz with rfl | rfl <;> decide
  have hzN : numerical32 z = 0 := by rcases hz with rfl | rfl <;> decide
  have hAbs : |numerical32 x + numerical32 z| ≤ 8589934592 := by
    rw [hzN, add_zero]; exact hxB.trans (by norm_num)
  have hF := (binary32_rounded_add x z hx hzF hAbs).1
  have hR := binary32_add_roundNearestEven x z hx hzF hF
  rw [hzN, Rat.cast_zero, add_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_injective hR⟩

theorem saturate_weightBound_id (x : Binary32) (hx : x.Finite) (hxB : |numerical32 x| ≤ 512) :
    x.saturate defaultWeightBound.negate defaultWeightBound = x := by
  have hLoF : defaultWeightBound.negate.Finite := by decide
  have hHiF : defaultWeightBound.Finite := by decide
  have hLoN : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hHiN : numerical32 defaultWeightBound = 512 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num
  have hB := abs_le.mp hxB
  have hNLtLo : x.less defaultWeightBound.negate = false := by
    rw [numerical32_less x _ hx hLoF, hLoN]; exact decide_eq_false (not_lt.mpr hB.1)
  have hNGtHi : defaultWeightBound.less x = false := by
    rw [numerical32_less _ x hHiF hx, hHiN]; exact decide_eq_false (not_lt.mpr hB.2)
  have hNotNaN : x.isNaN = false := Binary32.finite_not_nan x hx
  rw [Binary32.saturate_eq_less, hNotNaN, hNLtLo, hNGtHi]; rfl

theorem b32_project_256_finite_bound (x : Binary32) :
    (x.project ⟨0x43800000⟩).Finite ∧ |numerical32 (x.project ⟨0x43800000⟩)| ≤ 256 := by
  let b : Binary32 := ⟨0x43800000⟩
  have hbF : b.Finite := by decide
  have hbnF : b.negate.Finite := by decide
  have hbN : numerical32 b = 256 := by
    dsimp only [b]; change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = 256; norm_num
  have hbnN : numerical32 b.negate = -256 := by
    dsimp only [b]; change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = -256; norm_num
  unfold Binary32.project
  by_cases hNaN : x.isNaN = true
  · rw [ite_eq_left hNaN]
    exact ⟨by decide, by rw [show numerical32 Binary32.zero = 0 by decide, abs_zero]; norm_num⟩
  · rw [ite_eq_right hNaN]
    by_cases hHi : b.less x = true
    · rw [ite_eq_left hHi]; exact ⟨hbF, by rw [hbN]; norm_num⟩
    · rw [ite_eq_right hHi]
      by_cases hLo : x.less b.negate = true
      · rw [ite_eq_left hLo]; exact ⟨hbnF, by rw [hbnN]; norm_num⟩
      · rw [ite_eq_right hLo]
        have hNotNaN : x.isNaN = false := Bool.eq_false_iff.mpr hNaN
        have hHi' : ¬ (b.key < x.key) := by
          rw [Binary32.less_eq_key, Binary32.finite_not_nan b hbF, hNotNaN] at hHi
          simpa only [Bool.not_false, Bool.true_and, decide_eq_true_eq] using hHi
        have hLo' : ¬ (x.key < b.negate.key) := by
          rw [Binary32.less_eq_key, hNotNaN, Binary32.finite_not_nan b.negate hbnF] at hLo
          simpa only [Bool.not_false, Bool.true_and, decide_eq_true_eq] using hLo
        have hBk : b.key = 0x43800000 := by decide
        have hBnk : b.negate.key = -0x43800000 := by decide
        have hxF : x.Finite := by
          rw [hBk] at hHi'; rw [hBnk] at hLo'
          rw [Binary32.key_eq_negative] at hHi' hLo'
          unfold Binary32.Finite
          cases hNeg : x.negative <;> rw [hNeg] at hHi' hLo'
          · simp only [Bool.false_eq_true, ↓reduceIte] at hHi'; omega
          · simp only [↓reduceIte] at hLo'; omega
        refine ⟨hxF, abs_le.mpr ⟨?_, ?_⟩⟩
        · rw [← hbnN]; exact (numerical32_order b.negate x hbnF hxF).mpr (not_lt.mp hLo')
        · rw [← hbN]; exact (numerical32_order x b hxF hbF).mpr (not_lt.mp hHi')

theorem selectActionRaw_legal (w : WireInterface) (cfg : Config)
    (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256) :
    mask.allowed[(selectActionRawCosted defaultR2A2CapOps cfg qVals mask rng).val.1] = true := by
  let n := w.iface.maxActions.word.toNat
  let AllLeg (arr : Array (Fin n)) : Prop :=
    ∀ k (hk : k < arr.size), mask.allowed[arr[k]'hk] = true
  have hPush : ∀ (arr : Array (Fin n)) (a : Fin n),
      AllLeg arr → mask.allowed[a] = true → AllLeg (arr.push a) := by
    intro arr a hA hLeg k hk
    by_cases hK : k < arr.size
    · exact Eq.mp (congrArg (fun x => mask.allowed[x] = true) (Array.getElem_push_lt hK).symm)
        (hA k hK)
    · have hEq : k = arr.size := by rw [Array.size_push] at hk; omega
      subst hEq
      exact Eq.mp (congrArg (fun x => mask.allowed[x] = true) Array.getElem_push_eq.symm) hLeg
  have hFold : ∀ qMax rem i (p : Array (Fin n) × Array (Fin n)),
      AllLeg p.1 → AllLeg p.2 →
      let res := foldNatRec rem i p (fun q j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals j) qMax
              then q.1.push a else q.1
            (t', q.2.push a)
          else q
        else q)
      AllLeg res.1 ∧ AllLeg res.2 := by
    intro qMax rem
    induction rem with
    | zero => intro _ _ ht hl; exact ⟨ht, hl⟩
    | succ rem ih =>
      intro i p ht hl
      unfold foldNatRec; dsimp only
      let next : Array (Fin n) × Array (Fin n) :=
        if h : i < n then
          let a : Fin n := ⟨i, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qMax
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p
      have hNext : AllLeg next.1 ∧ AllLeg next.2 := by
        dsimp only [next]
        by_cases hi : i < n
        · rw [dite_eq_left hi]
          by_cases hLeg : mask.allowed[(⟨i, hi⟩ : Fin n)] = true
          · rw [ite_eq_left hLeg]
            refine ⟨?_, hPush p.2 ⟨i, hi⟩ hl hLeg⟩
            by_cases hTie : selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) qMax = true
            · rw [ite_eq_left hTie]; exact hPush p.1 ⟨i, hi⟩ ht hLeg
            · rw [ite_eq_right hTie]; exact ht
          · rw [ite_eq_right hLeg]; exact ⟨ht, hl⟩
        · rw [dite_eq_right hi]; exact ⟨ht, hl⟩
      exact ih (i + 1) next hNext.1 hNext.2
  have hPick : ∀ (arr : Array (Fin n)) (fb : Fin n) (r : Rng.Xoshiro256),
      AllLeg arr → mask.allowed[fb] = true → mask.allowed[(pickFromArray arr fb r).1] = true := by
    intro arr fb r hA hFb
    unfold pickFromArray; dsimp only
    split
    · exact hA _ (Nat.mod_lt _ ‹_›)
    · exact hFb
  unfold selectActionRawCosted
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  simp only [CostedWith.op_val]
  have hFl : mask.allowed[(firstLegalCosted mask).val] = true := by
    have hE := firstLegalCosted_val mask
    simpa only [← hE] using mask.firstLegal_allowed
  let qMax := foldNatRec n 0 (getB32 qVals (firstLegalCosted mask).val.val) (fun best j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if best.less (getB32 qVals j) then getB32 qVals j else best
      else best
    else best)
  have hTL := hFold qMax n 0 (#[], #[])
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun _ hk => absurd hk (Nat.not_lt_zero _))
  split
  · exact hPick _ _ _ hTL.2 hFl
  · exact hPick _ _ _ hTL.1 hFl

theorem selectActionRaw_congr_qVals_ops (ops : R2A2CapOps) (w : WireInterface) (cfg : Config)
    (q1 q2 : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256)
    (hEq : ∀ a : Fin w.iface.maxActions.word.toNat, getB32 q1 a.val = getB32 q2 a.val) :
    (selectActionRawCosted ops cfg q1 mask rng).val =
      (selectActionRawCosted ops cfg q2 mask rng).val := by
  let n := w.iface.maxActions.word.toNat
  have hMaxEq : ∀ rem i (acc : Binary32), i + rem = n →
      foldNatRec rem i acc (fun best j =>
        if h : j < n then
          if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
            if best.less (getB32 q1 j) then getB32 q1 j else best
          else best
        else best) =
      foldNatRec rem i acc (fun best j =>
        if h : j < n then
          if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
            if best.less (getB32 q2 j) then getB32 q2 j else best
          else best
        else best) := by
    intro rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro i acc hSum; unfold foldNatRec; dsimp only
      have hi : i < n := by omega
      rw [dite_eq_left hi, dite_eq_left hi, hEq ⟨i, hi⟩]
      exact ih (i + 1) _ (by omega)
  have hTieEq : ∀ qMax rem i (acc : Array (Fin n) × Array (Fin n)), i + rem = n →
      foldNatRec rem i acc (fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp ops cfg (getB32 q1 j) qMax
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p) =
      foldNatRec rem i acc (fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp ops cfg (getB32 q2 j) qMax
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p) := by
    intro qMax rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro i acc hSum; unfold foldNatRec; dsimp only
      have hi : i < n := by omega
      rw [dite_eq_left hi, dite_eq_left hi, hEq ⟨i, hi⟩]
      exact ih (i + 1) _ (by omega)
  let qMax1 := foldNatRec n 0 (getB32 q1 (firstLegalCosted mask).val.val) (fun best j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if best.less (getB32 q1 j) then getB32 q1 j else best
      else best
    else best)
  let qMax2 := foldNatRec n 0 (getB32 q2 (firstLegalCosted mask).val.val) (fun best j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if best.less (getB32 q2 j) then getB32 q2 j else best
      else best
    else best)
  have hQM : qMax1 = qMax2 := by
    dsimp only [qMax1, qMax2]
    rw [hEq (firstLegalCosted mask).val]
    exact hMaxEq n 0 _ (Nat.zero_add n)
  let tl1 := foldNatRec n 0 (#[], #[]) (fun p j =>
    if h : j < n then
      let a : Fin n := ⟨j, h⟩
      if mask.allowed[a] = true then
        let t' := if selectTieOp ops cfg (getB32 q1 j) qMax1
          then p.1.push a else p.1
        (t', p.2.push a)
      else p
    else p)
  let tl2 := foldNatRec n 0 (#[], #[]) (fun p j =>
    if h : j < n then
      let a : Fin n := ⟨j, h⟩
      if mask.allowed[a] = true then
        let t' := if selectTieOp ops cfg (getB32 q2 j) qMax2
          then p.1.push a else p.1
        (t', p.2.push a)
      else p
    else p)
  have hTL : tl1 = tl2 := by
    dsimp only [tl1, tl2]
    rw [hQM]
    exact hTieEq qMax2 n 0 (#[], #[]) (Nat.zero_add n)
  unfold selectActionRawCosted
  simp only [costedBind_val, foldNatCosted_val]
  unfold foldNat
  simp only [CostedWith.op_val]
  exact congrArg (fun tl : Array (Fin n) × Array (Fin n) =>
    if rng.nextF64.1.less (Conversion.widen (admitOp ops cfg.epsilon)) then
      pickFromArray tl.2 (firstLegalCosted mask).val rng.nextF64.2
    else
      pickFromArray tl.1 (firstLegalCosted mask).val rng.nextF64.2) hTL

theorem selectActionRaw_congr_qVals (w : WireInterface) (cfg : Config)
    (q1 q2 : Array Binary32) (mask : ActionMask w.iface.maxActions) (rng : Rng.Xoshiro256)
    (hEq : ∀ a : Fin w.iface.maxActions.word.toNat, getB32 q1 a.val = getB32 q2 a.val) :
    (selectActionRawCosted defaultR2A2CapOps cfg q1 mask rng).val =
      (selectActionRawCosted defaultR2A2CapOps cfg q2 mask rng).val :=
  selectActionRaw_congr_qVals_ops defaultR2A2CapOps w cfg q1 q2 mask rng hEq

open AcornVerif.CurrentDivision AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

def IsZero32 (x : Binary32) : Prop := x.Finite ∧ numerical32 x = 0
def IsZero64 (y : Binary64) : Prop := y.Finite ∧ numerical64 y = 0

private theorem b32_sub_finite_rel (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hB : |numerical32 a - numerical32 b| ≤ 512) :
    (a.sub b).Finite ∧
      |numerical32 (a.sub b) - (numerical32 a - numerical32 b)| ≤
        |numerical32 a - numerical32 b| / 16777216 + 1 / 2 ^ 150 := by
  have hNx := (model_unpack_format Format.binary32 (by decide) a.bits.toBitVec
    ((model_decoded32_finite a).mpr ha)).1
  have hNy := (model_unpack_format Format.binary32 (by decide) b.bits.toBitVec
    ((model_decoded32_finite b).mpr hb)).1
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 a) (decoded32 b) hNx hNy 9
    (by simpa [numerical32] using hB.trans (by norm_num : (512 : ℚ) ≤ (2 : ℚ) ^ (9 : Int)))
  have hErrLe : (2 : ℚ) ^ max ((9 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent / 2 ≤ 1 := by
    have hM : Format.binary32.mantissaBits = 24 := rfl
    have hE : Format.binary32.minExponent = -149 := rfl
    rw [hM, hE]; norm_num
  have hErr : |unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
      (decoded32 a) (decoded32 b)) - (numerical32 a - numerical32 b)| ≤ 1 :=
    hOp.2.trans hErrLe
  have hValB : |unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
      (decoded32 a) (decoded32 b))| ≤ (2 : ℚ) ^ (10 : Int) := by
    have hTri := abs_sub_abs_le_abs_sub
      (unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)))
      (numerical32 a - numerical32 b)
    linarith [show (513 : ℚ) ≤ (2 : ℚ) ^ (10 : Int) by norm_num]
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 10
      (by decide) hValB
  have hDec : decoded32 (a.sub b) =
      Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b) := by
    change Float.Model.UnpackedFloat.unpack Format.binary32
      (Float.Model.UnpackedFloat.pack Format.binary32
        (Float.Model.UnpackedFloat.sub Format.binary32
          (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact model_unpack_pack_normalized Format.binary32 _ hOp.1 hFits
  have hF : (a.sub b).Finite := (model_decoded32_finite (a.sub b)).mp
    (hDec ▸ model_normalized_finite _ _ hOp.1)
  exact ⟨hF, binary32_sub_relative a b ha hb hF⟩

theorem b32_div_finite_of_unit (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hbNe : numerical32 b ≠ 0) (hB : |numerical32 a / numerical32 b| ≤ 1) :
    (a.div b).Finite := by
  have hNx := (model_unpack_format Format.binary32 (by decide) a.bits.toBitVec
    ((model_decoded32_finite a).mpr ha)).1
  have hNy := (model_unpack_format Format.binary32 (by decide) b.bits.toBitVec
    ((model_decoded32_finite b).mpr hb)).1
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 a) (decoded32 b) hNx hNy
    (by simpa [numerical32] using hbNe) 0 (by simpa [numerical32] using hB)
  have hErrLe : 2 * (2 : ℚ) ^ max ((0 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent ≤ 1 := by
    have hM : Format.binary32.mantissaBits = 24 := rfl
    have hE : Format.binary32.minExponent = -149 := rfl
    rw [hM, hE]; norm_num
  have hErr : |unpackedValue (Float.Model.UnpackedFloat.div Format.binary32
      (decoded32 a) (decoded32 b)) - numerical32 a / numerical32 b| ≤ 1 :=
    hOp.2.trans hErrLe
  have hValB : |unpackedValue (Float.Model.UnpackedFloat.div Format.binary32
      (decoded32 a) (decoded32 b))| ≤ (2 : ℚ) ^ (2 : Int) := by
    have hTri := abs_sub_abs_le_abs_sub
      (unpackedValue (Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b)))
      (numerical32 a / numerical32 b)
    linarith [show (2 : ℚ) ≤ (2 : ℚ) ^ (2 : Int) by norm_num]
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 2
      (by decide) hValB
  have hDec : decoded32 (a.div b) =
      Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b) := by
    change Float.Model.UnpackedFloat.unpack Format.binary32
      (Float.Model.UnpackedFloat.pack Format.binary32
        (Float.Model.UnpackedFloat.div Format.binary32
          (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact model_unpack_pack_normalized Format.binary32 _ hOp.1 hFits
  exact (model_decoded32_finite (a.div b)).mp (hDec ▸ model_normalized_finite _ _ hOp.1)

theorem applyParamSliceCosted_size_eq (ops : Acorn.Cslu.CsluOps) (cfg : Acorn.Cslu.Config)
    (k : Acorn.Cslu.ParamKind) (scale : Binary32) (count : Nat) (th rs : Array Binary32) :
    (Acorn.Cslu.applyParamSliceCosted ops cfg k scale count th rs).val.size = th.size := by
  unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted
  have hRec : ∀ rem start (arr : Array Binary32), arr.size = th.size →
      (foldNatRecCosted rem start arr fun arr idx =>
        let r := getB32 rs idx
        let next :=
          if r == .zero then arr
          else
            let cur := Conversion.widen (Acorn.Cslu.admitCsluOp ops (getB32 arr idx))
            let upd := Conversion.narrow (cur.add
              ((Conversion.widen (Acorn.Cslu.admitCsluOp ops scale)).mul
                (Conversion.widen (Acorn.Cslu.admitCsluOp ops r))))
            setB32 arr idx (ops.clampParam cfg k upd)
        CostedWith.op .sparseBackprop next).val.size = th.size := by
    intro rem; induction rem with
    | zero => intro _ _ h; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact h
    | succ rem ih =>
      intro start arr h
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      apply ih (start + 1); split
      · exact h
      · exact (setB32_size_eq arr _ _).trans h
  exact hRec count 0 th rfl

theorem isZero32_zero : IsZero32 Binary32.zero := ⟨by decide, by decide⟩
theorem isZero64_zero : IsZero64 PortableTrig.zero64 := ⟨by decide, by decide⟩

theorem isZero32_cases {x : Binary32} (hx : IsZero32 x) :
    x = .zero ∨ x = ⟨0x80000000⟩ :=
  AcornVerif.Intent.CsluImplementation.Internal.zero_or_negZero_of_numerical_eq_zero x hx.1 hx.2

theorem isZero32_admit32 {x : Binary32} (hx : IsZero32 x) : IsZero32 (admit32 x) := by
  rcases isZero32_cases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem isZero32_admitNonneg32 {x : Binary32} (hx : IsZero32 x) :
    IsZero32 (Acorn.Cslu.admitNonneg32 x) := by
  rcases isZero32_cases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem abs32_of_isZero32 {x : Binary32} (hx : IsZero32 x) : abs32 x = .zero := by
  rcases isZero32_cases hx with rfl | rfl <;> decide

theorem widen_of_isZero32 {x : Binary32} (hx : IsZero32 x) :
    IsZero64 (Conversion.widen x) :=
  ⟨Conversion.widen_finite x hx.1, (numerical_widen_exact x hx.1).trans hx.2⟩

theorem narrow_of_isZero64 {y : Binary64} (hy : IsZero64 y) :
    IsZero32 (admit32 (Conversion.narrow y)) := by
  have hNar := (AcornVerif.Intent.CsluImplementation.Internal.narrow_finite_and_error y hy.1
    (by norm_num : (1 : ℝ) ≤ 2048)
    (by rw [hy.2, Rat.cast_zero, abs_zero]; norm_num)).1
  rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar]
  refine ⟨hNar, ?_⟩
  have hR := narrow_roundNearestEven y hy.1 hNar
  rw [hy.2, Rat.cast_zero, roundNearestEven_zero] at hR
  exact Rat.cast_eq_zero.mp hR

theorem narrow_finite_err_of_le (y : Binary64) (hy : y.Finite) (k : Int) (err : ℚ)
    (hkLo : -126 ≤ k) (hkHi : k ≤ 11) (hErr : (2 : ℚ) ^ (k - 24) ≤ err)
    (hyB : |numerical64 y| ≤ (2 : ℚ) ^ k) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ err := by
  have hY2k : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ k := by
    have hR := AcornVerif.Intent.CsluImplementation.Internal.cast_abs_le_real hyB
    simpa [Rat.cast_zpow] using hR
  have h2kLe : (2 : ℝ) ^ k ≤ 2048 := by
    have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (11 : Int) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkHi
    exact h1.trans (by norm_num)
  have hNar := AcornVerif.Intent.CsluImplementation.Internal.narrow_finite_and_error y hy
    h2kLe hY2k
  have hUlp := AcornVerif.Intent.CsluImplementation.Internal.ulp32_le_of_abs_le_zpow hkLo hY2k
  have hHalf : (2 : ℝ) ^ (k - 23) / 2 = (2 : ℝ) ^ (k - 24) := by
    rw [show k - 23 = (k - 24) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  refine ⟨hNar.1, ?_⟩
  have hRaw : |numerical32 (Conversion.narrow y) - numerical64 y| ≤ (2 : ℚ) ^ (k - 24) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat]
    linarith [hNar.2, hUlp, hHalf]
  exact hRaw.trans hErr

theorem mul64_zero_left {x y : Binary64} (hx : IsZero64 x) (hy : y.Finite) :
    IsZero64 (x.mul y) := by
  have hMF := (binary64_mul_finite_error x y hx.1 hy
    (by rw [hx.2, zero_mul, abs_zero]; norm_num)).1
  have hMR := binary64_mul_roundNearestEven x y hx.1 hy hMF
  rw [hx.2, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hMR
  exact ⟨hMF, Rat.cast_eq_zero.mp hMR⟩

theorem mul64_zero_right {x y : Binary64} (hx : x.Finite) (hy : IsZero64 y) :
    IsZero64 (x.mul y) := by
  have hMF := (binary64_mul_finite_error x y hx hy.1
    (by rw [hy.2, mul_zero, abs_zero]; norm_num)).1
  have hMR := binary64_mul_roundNearestEven x y hx hy.1 hMF
  rw [hy.2, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hMR
  exact ⟨hMF, Rat.cast_eq_zero.mp hMR⟩

theorem add64_zero_right {x y : Binary64} (hx : x.Finite) (hy : IsZero64 y)
    (hxB : |numerical64 x| ≤ 1024) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x := by
  have hAF := (binary64_add_finite_error x y hx hy.1
    (by rw [hy.2, add_zero]; exact hxB.trans (by norm_num))).1
  have hAR := binary64_add_roundNearestEven x y hx hy.1 hAF
  rw [hy.2, Rat.cast_zero, add_zero, roundNearestEven_exact64 x hx] at hAR
  exact ⟨hAF, Rat.cast_injective hAR⟩

theorem mul32_zero_left_isZero {x y : Binary32} (hx : IsZero32 x) (hy : y.Finite) :
    IsZero32 (x.mul y) := by
  rcases b32_signedZero_mul x y (isZero32_cases hx) hy with h | h <;> rw [h]
  · exact isZero32_zero
  · exact ⟨by decide, by decide⟩

theorem mul32_zero_right_isZero {x y : Binary32} (hx : x.Finite) (hy : IsZero32 y) :
    IsZero32 (x.mul y) := by
  rcases isZero32_cases hy with rfl | rfl
  · rcases b32_mul_zero_isSignedZero x hx with h | h <;> rw [h]
    · exact isZero32_zero
    · exact ⟨by decide, by decide⟩
  · have hyF : (⟨0x80000000⟩ : Binary32).Finite := by decide
    have hyN : numerical32 ⟨0x80000000⟩ = 0 := by decide
    have hMF := (binary32_rounded_mul x ⟨0x80000000⟩ hx hyF
      (by rw [hyN, mul_zero, abs_zero]; norm_num)).1
    have hMR := binary32_mul_roundNearestEven x ⟨0x80000000⟩ hx hyF hMF
    rw [hyN, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hMR
    exact ⟨hMF, Rat.cast_eq_zero.mp hMR⟩

theorem add32_zero_isZero {x y : Binary32} (hx : IsZero32 x) (hy : IsZero32 y) :
    IsZero32 (x.add y) := by
  rcases isZero32_cases hx with rfl | rfl <;>
  rcases isZero32_cases hy with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem clampParam32_isZero (w : WireInterface) (k : Acorn.Cslu.ParamKind) {x : Binary32}
    (hx : IsZero32 x) :
    IsZero32 (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) k x) := by
  have hC := AcornVerif.Intent.CsluImplementation.clampParam32_exact w k x
  have hLo : numerical32 ((Acorn.Cslu.Config.forWire w).paramLo32 k) ≤ 0 := by
    cases k with
    | gateBias =>
      change numerical32 Acorn.Cslu.defaultBgMin ≤ 0
      rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBgMin_val]; norm_num
    | valBias =>
      change numerical32 Acorn.Cslu.defaultBvBound.negate ≤ 0
      have hN : numerical32 Acorn.Cslu.defaultBvBound.negate = -4 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
      rw [hN]; norm_num
    | weight =>
      change numerical32 defaultWeightBound.negate ≤ 0
      have hN : numerical32 defaultWeightBound.negate = -512 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
      rw [hN]; norm_num
  have hHi : 0 ≤ numerical32 ((Acorn.Cslu.Config.forWire w).paramHi32 k) := by
    cases k with
    | gateBias =>
      change 0 ≤ numerical32 Acorn.Cslu.defaultBgMax
      rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBgMax_val]; norm_num
    | valBias =>
      change 0 ≤ numerical32 Acorn.Cslu.defaultBvBound
      rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBvBound_val]; norm_num
    | weight =>
      change 0 ≤ numerical32 defaultWeightBound
      rw [AcornVerif.Intent.R2A2CapImplementation.Internal.defaultWeightBound_val]; norm_num
  have hEq := hC.2.2.2.2.2 hx.1 (hx.2 ▸ hLo) (hx.2 ▸ hHi)
  rw [hEq]; exact hx

theorem b32_sep_of_numerical (w : WireInterface) {lo hi : Binary32}
    (hLoF : lo.Finite) (hHiF : hi.Finite)
    (hLoB : |numerical32 lo| ≤ 16) (hHiB : |numerical32 hi| ≤ 16)
    (hGap : (1 : ℚ) / 10000 ≤ numerical32 hi - numerical32 lo) :
    lo.less hi = true ∧
    hi.less lo = false ∧
    hi.less hi = false ∧
    selectTie32 (Config.forWire w) hi hi = true ∧
    selectTie32 (Config.forWire w) lo hi = false := by
  have hLoLtHi : lo.less hi = true := by
    rw [numerical32_less lo hi hLoF hHiF, decide_eq_true_eq]; linarith
  have hHiNotLtLo : hi.less lo = false := by
    rw [numerical32_less hi lo hHiF hLoF, decide_eq_false_iff_not]; linarith
  have hHiNotLtHi : hi.less hi = false := by
    rw [numerical32_less hi hi hHiF hHiF, decide_eq_false_iff_not]; exact lt_irrefl _
  have hTieHi : selectTie32 (Config.forWire w) hi hi = true := by
    have hIff := AcornVerif.Intent.CsluImplementation.selectTieCslu32_iff w hi hi hHiF hHiF
    have hSub : (hi.sub hi).Finite ∧ numerical32 (hi.sub hi) = 0 := by
      have hF := (b32_sub_finite_rel hi hi hHiF hHiF (by rw [sub_self, abs_zero]; norm_num)).1
      have hR := binary32_sub_roundNearestEven hi hi hHiF hHiF hF
      rw [sub_self, roundNearestEven_zero] at hR
      exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
    exact hIff.mpr ⟨hSub.1, by
      rw [hSub.2, AcornVerif.Intent.R2A2CapImplementation.Internal.defaultTieWindow_val]
      constructor <;> norm_num⟩
  have hNotTie : selectTie32 (Config.forWire w) lo hi = false := by
    by_contra hT
    have hTrue : selectTie32 (Config.forWire w) lo hi = true := by
      cases h : selectTie32 (Config.forWire w) lo hi
      · exact absurd h hT
      · rfl
    have hIff := (AcornVerif.Intent.CsluImplementation.selectTieCslu32_iff w lo hi hLoF hHiF).mp
      hTrue
    have hAbsDiff : |numerical32 hi - numerical32 lo| ≤ 32 := by
      have := abs_sub (numerical32 hi) (numerical32 lo)
      linarith [abs_le.mp hLoB, abs_le.mp hHiB]
    have hSub := b32_sub_finite_rel hi lo hHiF hLoF (hAbsDiff.trans (by norm_num))
    have hTw := AcornVerif.Intent.R2A2CapImplementation.Internal.defaultTieWindow_val
    have hErr := abs_le.mp hSub.2
    have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
    linarith [hGap, hTw, hErr.1, hIff.2.2, hAbsDiff, hP]
  exact ⟨hLoLtHi, hHiNotLtLo, hHiNotLtHi, hTieHi, hNotTie⟩

theorem selectActionRaw_picks_not_worst_gen (w : WireInterface)
    (qVals : Array Binary32) (bad : Fin w.iface.maxActions.word.toNat) (rng : Rng.Xoshiro256)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    (hNoExp : rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps (Config.forWire w).epsilon)) = false)
    (hFin : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 qVals a.val).Finite ∧ |numerical32 (getB32 qVals a.val)| ≤ 16)
    (hGap : ∀ a : Fin w.iface.maxActions.word.toNat, a ≠ bad →
      (1 : ℚ) / 10000 ≤ numerical32 (getB32 qVals a.val) - numerical32 (getB32 qVals bad.val)) :
    (selectActionRawCosted defaultR2A2CapOps (Config.forWire w) qVals
      (ActionMask.all w.iface.maxActions) rng).val.1 ≠ bad := by
  let cfg := Config.forWire w
  let n := w.iface.maxActions.word.toNat
  let mask := ActionMask.all w.iface.maxActions
  have hExOther : ∃ o : Fin n, o ≠ bad := by
    by_cases h0 : bad.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by
        have h1 : (1 : Nat) = bad.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (congrArg Fin.val h).symm⟩
  obtain ⟨other0, hOther0Ne⟩ := hExOther
  have hAllLeg : ∀ a : Fin n, mask.allowed[a] = true := fun a => ActionMask.all_legal a
  let stepMax : Binary32 → Nat → Binary32 := fun b j =>
    if h : j < n then
      if mask.allowed[(⟨j, h⟩ : Fin n)] = true then
        if b.less (getB32 qVals j) then getB32 qVals j else b
      else b
    else b
  have hMaxInv : ∀ rem i (acc : Binary32), i + rem = n →
      (∃ a : Fin n, acc = getB32 qVals a.val) →
      (∃ m : Fin n, foldNatRec rem i acc stepMax = getB32 qVals m.val ∧
        numerical32 acc ≤ numerical32 (getB32 qVals m.val) ∧
        ∀ j : Fin n, i ≤ j.val →
          numerical32 (getB32 qVals j.val) ≤ numerical32 (getB32 qVals m.val)) := by
    intro rem; induction rem with
    | zero =>
      intro i acc hSum ⟨a, hA⟩
      unfold foldNatRec
      exact ⟨a, hA, le_of_eq (congrArg numerical32 hA),
        fun j hj => absurd hj (by have := j.isLt; omega)⟩
    | succ rem ih =>
      intro i acc hSum ⟨a, hA⟩
      unfold foldNatRec
      have hiLt : i < n := by omega
      let x : Fin n := ⟨i, hiLt⟩
      have hStep : stepMax acc i =
          if acc.less (getB32 qVals i) then getB32 qVals i else acc := by
        dsimp only [stepMax]; rw [dite_eq_left hiLt, ite_eq_left (hAllLeg x)]
      rw [hStep]
      have hAccF : acc.Finite := hA ▸ (hFin a).1
      have hXF : (getB32 qVals i).Finite := (hFin x).1
      have hNextValid : ∃ b : Fin n,
          (if acc.less (getB32 qVals i) then getB32 qVals i else acc) = getB32 qVals b.val := by
        split
        · exact ⟨x, rfl⟩
        · exact ⟨a, hA⟩
      have hNextGeAcc : numerical32 acc ≤
          numerical32 (if acc.less (getB32 qVals i) then getB32 qVals i else acc) := by
        by_cases hLt : acc.less (getB32 qVals i) = true
        · rw [ite_eq_left hLt]
          rw [numerical32_less acc (getB32 qVals i) hAccF hXF] at hLt
          exact le_of_lt (of_decide_eq_true hLt)
        · rw [ite_eq_right hLt]
      have hNextGeX : numerical32 (getB32 qVals i) ≤
          numerical32 (if acc.less (getB32 qVals i) then getB32 qVals i else acc) := by
        by_cases hLt : acc.less (getB32 qVals i) = true
        · rw [ite_eq_left hLt]
        · rw [ite_eq_right hLt]
          have hNot : ¬ numerical32 acc < numerical32 (getB32 qVals i) := by
            intro hC
            have hT : acc.less (getB32 qVals i) = true := by
              rw [numerical32_less acc (getB32 qVals i) hAccF hXF]
              exact decide_eq_true hC
            exact hLt hT
          linarith
      obtain ⟨m, hMEq, hMGeNext, hMGeTail⟩ := ih (i + 1) _ (by omega) hNextValid
      refine ⟨m, hMEq, le_trans hNextGeAcc hMGeNext, fun j hj => ?_⟩
      by_cases hJEq : j.val = i
      · rw [hJEq]; exact le_trans hNextGeX hMGeNext
      · exact hMGeTail j (by omega)
  have hQMaxEx : ∃ m : Fin n,
      (foldNatCosted n (getB32 qVals (firstLegalCosted mask).val.val) (fun bestAcc i =>
        CostedWith.op .actionSelect (stepMax bestAcc i))).val = getB32 qVals m.val ∧
      m ≠ bad ∧
      (1 : ℚ) / 10000 ≤
        numerical32 (getB32 qVals m.val) - numerical32 (getB32 qVals bad.val) := by
    rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
    obtain ⟨m, hMEq, _, hMGe⟩ := hMaxInv n 0 (getB32 qVals (firstLegalCosted mask).val.val)
      (Nat.zero_add n) ⟨(firstLegalCosted mask).val, rfl⟩
    have hGeO := hMGe other0 (Nat.zero_le _)
    have hGapO := hGap other0 hOther0Ne
    have hGapM : (1 : ℚ) / 10000 ≤
        numerical32 (getB32 qVals m.val) - numerical32 (getB32 qVals bad.val) := by linarith
    have hMNe : m ≠ bad := fun hEq => by subst hEq; linarith
    exact ⟨m, hMEq, hMNe, hGapM⟩
  obtain ⟨m, hQMax, hMNe, hGapM⟩ := hQMaxEx
  have hSep := b32_sep_of_numerical w (hFin bad).1 (hFin m).1 (hFin bad).2 (hFin m).2 hGapM
  have hTiedInv : ∀ rem i (tAcc lAcc : Array (Fin n)), i + rem = n →
      (∀ k (hk : k < tAcc.size), tAcc[k]'hk ≠ bad) →
      (m.val < i → 0 < tAcc.size) →
      let out := (foldNatRec rem i (tAcc, lAcc) fun p j =>
        if h : j < n then
          let a : Fin n := ⟨j, h⟩
          if mask.allowed[a] = true then
            let t' := if selectTieOp defaultR2A2CapOps cfg (getB32 qVals j) (getB32 qVals m.val)
              then p.1.push a else p.1
            (t', p.2.push a)
          else p
        else p).1
      (∀ k (hk : k < out.size), out[k]'hk ≠ bad) ∧ (0 < out.size) := by
    intro rem; induction rem with
    | zero =>
      intro i _ _ hSum hNoBad hPos
      exact ⟨hNoBad, hPos (by have := m.isLt; omega)⟩
    | succ rem ih =>
      intro i tAcc lAcc hSum hNoBad hPos
      unfold foldNatRec; dsimp only
      have hiLt : i < n := by omega
      let a : Fin n := ⟨i, hiLt⟩
      rw [dite_eq_left hiLt, ite_eq_left (hAllLeg a)]
      by_cases hTie :
          selectTieOp defaultR2A2CapOps cfg (getB32 qVals i) (getB32 qVals m.val) = true
      · rw [ite_eq_left hTie]
        have hANe : a ≠ bad := by
          intro hEq
          have hI : i = bad.val := congrArg Fin.val hEq
          rw [hI] at hTie
          exact Bool.noConfusion (hTie.symm.trans hSep.2.2.2.2)
        have hNoBad' : ∀ k (hk : k < (tAcc.push a).size), (tAcc.push a)[k]'hk ≠ bad := by
          intro k hk
          rw [Array.size_push] at hk
          by_cases hOld : k < tAcc.size
          · rw [Array.getElem_push_lt hOld]; exact hNoBad k hOld
          · have hKEq : k = tAcc.size := by omega
            subst hKEq; rw [Array.getElem_push_eq]; exact hANe
        exact ih (i + 1) (tAcc.push a) (lAcc.push a) (by omega) hNoBad'
          (fun _ => by rw [Array.size_push]; omega)
      · rw [ite_eq_right hTie]
        have hIMNe : i ≠ m.val := by
          intro hEq; rw [hEq] at hTie; exact hTie hSep.2.2.2.1
        exact ih (i + 1) tAcc (lAcc.push a) (by omega) hNoBad (fun hm => hPos (by omega))
  unfold selectActionRawCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hQMax' :
      (foldNatCosted n (getB32 qVals (firstLegalCosted mask).val.val) (fun bestAcc i =>
        CostedWith.op .actionSelect (if h : i < n then
          let a : Fin n := ⟨i, h⟩
          if mask.allowed[a] = true then
            let q := getB32 qVals i
            if bestAcc.less q then q else bestAcc
          else bestAcc
        else bestAcc))).val = getB32 qVals m.val := hQMax
  rw [hQMax', foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
  rw [ite_eq_right (by rw [hNoExp]; exact Bool.false_ne_true)]
  obtain ⟨hNoBad, hPos⟩ := hTiedInv n 0 #[] #[] (Nat.zero_add n)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) (fun h => absurd h (Nat.not_lt_zero _))
  unfold pickFromArray; dsimp only
  rw [dite_eq_left hPos]
  exact hNoBad _ (Nat.mod_lt _ hPos)

theorem unifWeight_default_bound (scale : Binary32) (hSF : scale.Finite)
    (hS0 : 0 ≤ numerical32 scale) (hS1 : numerical32 scale ≤ 1) (rng : Rng.Xoshiro256) :
    let v := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale rng).1
    v.Finite ∧ |numerical32 v| ≤ numerical32 scale + 1 / 1000000 := by
  unfold Acorn.Cslu.unifWeight Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
  dsimp only
  let u := rng.nextF64.1
  have huF : u.Finite := fraction_finite (Rng.Fraction53.ofWord rng.next.1)
  have huB : 0 ≤ numerical64 u ∧ numerical64 u < 1 := by
    have hLt := fraction_word_lt_one (Rng.Fraction53.ofWord rng.next.1)
    change u.bits.toNat < 0x3ff0000000000000 at hLt
    have hSign0 : u.bits &&& 0x8000000000000000 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [word64_sign_exact]
      have hDiv : u.bits.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hDiv, Nat.zero_mul]; rfl
    have huMag : u.magnitude = u.bits.toNat := by
      unfold Binary64.magnitude
      rw [UInt64.toNat_and, show (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have huKey : u.key = (u.bits.toNat : Int) := by
      unfold Binary64.key; rw [hSign0, huMag]; rfl
    have hZ64F : (⟨0⟩ : Binary64).Finite := by decide
    have hZ64N : numerical64 ⟨0⟩ = 0 := by decide
    have hZ64K : (⟨0⟩ : Binary64).key = 0 := by decide
    have hO64F : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide
    have hO64N : numerical64 ⟨0x3ff0000000000000⟩ = 1 := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
    have hO64K : (⟨0x3ff0000000000000⟩ : Binary64).key = 0x3ff0000000000000 := by decide
    refine ⟨?_, ?_⟩
    · rw [← hZ64N]
      exact (numerical64_order ⟨0⟩ u hZ64F huF).mpr (by rw [hZ64K, huKey]; omega)
    · rw [← hO64N]
      have hLe := (numerical64_order u ⟨0x3ff0000000000000⟩ huF hO64F).mpr
        (by rw [huKey, hO64K]; omega)
      have hNe : numerical64 u ≠ numerical64 ⟨0x3ff0000000000000⟩ := fun hEq => by
        have hGe := (numerical64_order ⟨0x3ff0000000000000⟩ u hO64F huF).mp (le_of_eq hEq.symm)
        rw [huKey, hO64K] at hGe; omega
      exact lt_of_le_of_ne hLe hNe
  have h2F := AcornVerif.Intent.CsluImplementation.Internal.two64_finite
  have h2V := AcornVerif.Intent.CsluImplementation.Internal.two64_val
  have h1F := AcornVerif.Intent.CsluImplementation.Internal.one64_finite
  have h1V := AcornVerif.Intent.CsluImplementation.Internal.one64_val
  have hMul2 := binary64_mul_finite_error PortableTrig.two64 u h2F huF (by
    rw [h2V, abs_le]; constructor <;> linarith [huB.1, huB.2])
  have hMul2B : -1 / 1000000000 ≤ numerical64 (PortableTrig.two64.mul u) ∧
      numerical64 (PortableTrig.two64.mul u) ≤ 2 + 1 / 1000000000 := by
    have hE := abs_le.mp hMul2.2; rw [h2V] at hE
    constructor <;> linarith [huB.1, huB.2, hE.1, hE.2]
  have hSub := binary64_sub_finite_error _ PortableTrig.one64 hMul2.1 h1F (by
    rw [h1V, abs_le]; constructor <;> linarith [hMul2B.1, hMul2B.2])
  have hCentB : |numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64)| ≤
      1 + 1 / 100000000 := by
    have hE := abs_le.mp hSub.2; rw [h1V] at hE
    rw [abs_le]; constructor <;> linarith [hMul2B.1, hMul2B.2, hE.1, hE.2]
  have hAdS : (⟨admitWord32 scale.bits⟩ : Binary32) = scale :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite scale hSF
  rw [hAdS]
  have hWSF := Conversion.widen_finite scale hSF
  have hWSV := numerical_widen_exact scale hSF
  have hProdAbs : |numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64) *
      numerical64 (Conversion.widen scale)| ≤ (1 + 1 / 100000000) * numerical32 scale := by
    rw [hWSV, abs_mul, abs_of_nonneg hS0]
    exact mul_le_mul_of_nonneg_right hCentB hS0
  have hSc := binary64_mul_finite_error _ _ hSub.1 hWSF (hProdAbs.trans (by nlinarith))
  have hScB : |numerical64 (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
      (Conversion.widen scale))| ≤ numerical32 scale + 1 / 10000000 := by
    have hE := abs_le.mp hSc.2
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale)))
      (numerical64 ((PortableTrig.two64.mul u).sub PortableTrig.one64) *
        numerical64 (Conversion.widen scale))
    nlinarith [hProdAbs, hE.1, hE.2, hT]
  have hNar := narrow_finite_err_of_le _ hSc.1 1 (1 / 4000000) (by decide) (by decide)
    (by norm_num) (hScB.trans (by norm_num; linarith))
  have hAdNar : (⟨admitWord32 (Conversion.narrow
      (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale))).bits⟩ : Binary32) =
      Conversion.narrow (((PortableTrig.two64.mul u).sub PortableTrig.one64).mul
        (Conversion.widen scale)) :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1
  rw [hAdNar]
  refine ⟨hNar.1, ?_⟩
  have hNarErr := abs_le.mp hNar.2
  have hScR := abs_le.mp hScB
  rw [abs_le]; constructor <;> linarith [hNarErr.1, hNarErr.2, hScR.1, hScR.2]

theorem defaultWmScale_bound :
    Acorn.Cslu.defaultWmScale.Finite ∧
    0 ≤ numerical32 Acorn.Cslu.defaultWmScale ∧
    numerical32 Acorn.Cslu.defaultWmScale ≤ 89 / 1000 := by
  have hV : numerical32 Acorn.Cslu.defaultWmScale = 11863283 / 134217728 := by
    change (1 : ℚ) * 11863283 * (2 : ℚ) ^ (-27 : Int) = 11863283 / 134217728; norm_num
  refine ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩

def initGateUpper (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 64 / 128
  | 1 => 36 / 128
  | 2 => 20 / 128
  | 3 => 12 / 128
  | 4 => 6 / 128
  | 5 => 4 / 128
  | 6 => 2 / 128
  | _ => 1 / 128

private def initGateUpper32 (i : Nat) : Binary32 :=
  match i / 2 with
  | 0 => ⟨0x3f000000⟩
  | 1 => ⟨0x3e900000⟩
  | 2 => ⟨0x3e200000⟩
  | 3 => ⟨0x3dc00000⟩
  | 4 => ⟨0x3d400000⟩
  | 5 => ⟨0x3d000000⟩
  | 6 => ⟨0x3c800000⟩
  | _ => ⟨0x3c000000⟩

set_option maxRecDepth 16384 in
private theorem initGateUpper32_spec (k : Nat) (hk : k < 8) :
    ((initGateUpper32 (2 * k)).Finite ∧
      numerical32 (initGateUpper32 (2 * k)) = initGateUpper (2 * k) ∧
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))).less
        (initGateUpper32 (2 * k)) = true) ∨
    Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k)) =
      initGateUpper32 (2 * k) := by
  have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; decide
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-25 : Int) = 36 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-26 : Int) = 20 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) = 12 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-28 : Int) = 6 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-28 : Int) = 4 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-29 : Int) = 2 / 128; norm_num
  · left; refine ⟨by decide, ?_, by decide⟩
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = 1 / 128; norm_num

theorem initBgForUnit_gate_le (k : Nat) (hk : k < 8) :
    numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))) ≤
      initGateUpper (2 * k) := by
  have hG := (AcornVerif.Intent.CsluImplementation.unitAct32_props
    (Acorn.Cslu.initBgForUnit (2 * k))).1
  rcases initGateUpper32_spec k hk with ⟨hUF, hUV, hLt⟩ | hEq
  · rw [← hUV]
    rw [numerical32_less _ _ hG hUF] at hLt
    exact le_of_lt (of_decide_eq_true hLt)
  · rw [hEq]
    have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) ≤ 64 / 128; norm_num
    · change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-25 : Int) ≤ 36 / 128; norm_num
    · change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-26 : Int) ≤ 20 / 128; norm_num
    · change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) ≤ 12 / 128; norm_num
    · change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-28 : Int) ≤ 6 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-28 : Int) ≤ 4 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-29 : Int) ≤ 2 / 128; norm_num
    · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) ≤ 1 / 128; norm_num

end AcornVerif.V2.CsluBridge
