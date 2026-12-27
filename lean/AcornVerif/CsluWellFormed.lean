module

public import AcornPrimitives.CsluCodec
public import AcornVerif.R2A2CapWork

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

theorem arrayAll_replicate {α : Type} {P : α → Prop} (n : Nat) {v : α} (hv : P v) :
    ArrayAll P (Array.replicate n v) := by
  intro i hi
  rw [Array.getElem_replicate]
  exact hv

theorem arrayAll_empty {α : Type} {P : α → Prop} (cap : Nat) :
    ArrayAll P (Array.mkEmpty cap) := by
  intro i hi
  have hE : (Array.mkEmpty (α := α) cap).size = 0 := rfl
  omega

theorem arrayAll_push {α : Type} {P : α → Prop} {arr : Array α} (h : ArrayAll P arr)
    {v : α} (hv : P v) : ArrayAll P (arr.push v) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hlt : i < arr.size
  · rw [Array.getElem_push_lt hlt]; exact h i hlt
  · have hEq : i = arr.size := by omega
    subst hEq
    rw [Array.getElem_push_eq]
    exact hv

theorem arrayAll_setB32 {P : Binary32 → Prop} {arr : Array Binary32} (h : ArrayAll P arr)
    (idx : Nat) {v : Binary32} (hv : P v) : ArrayAll P (setB32 arr idx v) := by
  unfold setB32
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem arrayAll_setNat {P : Nat → Prop} {arr : Array Nat} (h : ArrayAll P arr)
    (idx : Nat) {v : Nat} (hv : P v) : ArrayAll P (setNat arr idx v) := by
  unfold setNat
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem zero_finite : Binary32.zero.Finite := by decide
theorem zero_nonnegFinite : NonnegFinite Binary32.zero := ⟨by decide, by decide⟩
theorem one_finite : Binary32.one.Finite := by decide
theorem one_nonnegFinite : NonnegFinite Binary32.one := ⟨by decide, by decide⟩

theorem admitNonneg32_nonnegFinite (x : Binary32) : NonnegFinite (admitNonneg32 x) :=
  (nonnegFinite_iff_bits_lt (admitNonneg32 x)).mpr (admitNonneg32_bits_lt x)

theorem admitNonneg32_finite (x : Binary32) : (admitNonneg32 x).Finite :=
  (admitNonneg32_nonnegFinite x).1

private theorem isFiniteBits32_iff_finite (x : Binary32) :
    isFiniteBits32 x.bits = true ↔ x.Finite := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
    rw [UInt32.toNat_and]
    change (x.bits.toNat >>> 23) &&& 255 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  unfold isFiniteBits32 Binary32.Finite
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, hmag]
  change (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 ↔ x.bits.toNat % 2 ^ 31 < 0x7f800000
  omega

theorem admit32_finite (x : Binary32) : (admit32 x).Finite := by
  unfold admit32 admitWord32
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]; exact (isFiniteBits32_iff_finite x).mp h
  · rw [ite_eq_right h]; exact zero_finite

theorem admitCsluOp_default_finite (x : Binary32) :
    (admitCsluOp defaultCsluOps x).Finite := by
  change (admit32 x).Finite
  exact admit32_finite x

theorem ema32Wide_default_finite (om alpha : Binary64) (old : Binary32) (target : Binary64) :
    (ema32Wide defaultCsluOps om alpha old target).Finite :=
  admitCsluOp_default_finite _

theorem emaNonneg32Wide_nonnegFinite (om alpha : Binary64) (old : Binary32) (target : Binary64) :
    NonnegFinite (emaNonneg32Wide om alpha old target) :=
  admitNonneg32_nonnegFinite _

private theorem nonnegFinite_iff_lt_posInf (x : Binary32) :
    NonnegFinite x ↔ x.bits.toNat < 0x7f800000 := by
  rw [nonnegFinite_iff_bits_lt, UInt32.lt_iff_toNat_lt]
  rfl

private theorem abs32_finite (x : Binary32) (hx : x.Finite) : (abs32 x).Finite := by
  have hMag : (abs32 x).magnitude = x.magnitude := by
    unfold abs32 Binary32.magnitude
    have hAnd : (x.bits &&& 0x7fffffff) &&& 0x7fffffff = x.bits &&& 0x7fffffff := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.toBitVec_and, BitVec.and_assoc]
    rw [hAnd]
  unfold Binary32.Finite at hx ⊢
  rwa [hMag]

private theorem abs32_not_negative (x : Binary32) : ¬ (abs32 x).Negative := by
  unfold abs32 Binary32.Negative
  rw [UInt32.toNat_and]
  have hlt : x.bits.toNat &&& (0x7fffffff : UInt32).toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

private theorem abs32_nonnegFinite (x : Binary32) (hx : x.Finite) : NonnegFinite (abs32 x) :=
  ⟨abs32_finite x hx, abs32_not_negative x⟩

private def UnpackedNonneg : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ _ _ => True
  | .infinity .positive => True
  | _ => False

private def UnpackedNonnegFin : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ e _ => (e + 127 + 23).toNat < 255
  | _ => False

private theorem roundWithAccuracy_pos_nonneg (spec : Float.Model.Format) (m : Nat) (e : Int)
    (acc : Float.Model.UnpackedFloat.Accuracy) :
    UnpackedNonneg (Float.Model.UnpackedFloat.roundWithAccuracy spec .positive m e acc) := by
  unfold Float.Model.UnpackedFloat.roundWithAccuracy; dsimp only; split <;> trivial

private theorem packComponents_pos_lt (ee : BitVec 8) (mm : BitVec 23) (hee : ee.toNat < 255) :
    (Float.Model.UnpackedFloat.packComponents Float.Model.Format.binary32 .positive ee mm).toNat <
      0x7f800000 := by
  change (0#1 ++ ee ++ mm).toNat < 0x7f800000
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hmm : mm.toNat < 2 ^ 23 := mm.isLt
  rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_or, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hmm]
  omega

private theorem pack_nonneg_le_posInf (u : Float.Model.UnpackedFloat) (hu : UnpackedNonneg u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat ≤ 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity s => cases s with | negative => cases hu | positive => decide
  | zero s => cases s with | negative => cases hu | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold Float.Model.UnpackedFloat.pack; dsimp only
      split
      · decide
      · rename_i hNotOv
        split
        · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
              (e + ↑Float.Model.Format.binary32.exponentBias +
                ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
            change (e + 127 + 23).toNat % 256 < 255
            change ¬ 256 ≤ (e + 127 + 23).toNat + 1 at hNotOv
            omega
          exact Nat.le_of_lt (packComponents_pos_lt _ _ hee)
        · exact Nat.le_of_lt (packComponents_pos_lt _ _ (by decide))

private theorem unpack_of_le_posInf (b : BitVec 32) (hb : b.toNat ≤ 0x7f800000) :
    UnpackedNonneg (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]; rfl
  unfold Float.Model.UnpackedFloat.unpack; dsimp only; rw [hSignPos]
  split
  · rename_i hExp
    have hExpNat : b.toNat / 2 ^ 23 % 256 = 255 := by
      have h := congrArg BitVec.toNat hExp; change (b.toNat >>> 23) % 256 = 255 at h
      rwa [Nat.shiftRight_eq_div_pow] at h
    have hMant : Float.Model.UnpackedFloat.unpackMantissa (spec := Float.Model.Format.binary32) b = 0#23 := by
      apply BitVec.eq_of_toNat_eq; change b.toNat % 2 ^ 23 = 0; omega
    rw [ite_eq_left hMant]; trivial
  · split
    · split <;> trivial
    · trivial

private theorem pack_nonnegFin_lt_posInf (u : Float.Model.UnpackedFloat) (hu : UnpackedNonnegFin u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat < 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity _ => cases hu
  | zero s => cases s with | negative => cases hu | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold UnpackedNonnegFin at hu
      have hNotOv : ¬ 2 ^ Float.Model.Format.binary32.exponentBits ≤
          (e + ↑Float.Model.Format.binary32.exponentBias +
            ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 := by
        change ¬ 256 ≤ (e + 127 + 23).toNat + 1; omega
      unfold Float.Model.UnpackedFloat.pack; dsimp only; rw [ite_eq_right hNotOv]
      split
      · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
            (e + ↑Float.Model.Format.binary32.exponentBias +
              ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
          change (e + 127 + 23).toNat % 256 < 255; omega
        exact packComponents_pos_lt _ _ hee
      · exact packComponents_pos_lt _ _ (by decide)

private theorem unpack_of_lt_posInf (b : BitVec 32) (hb : b.toNat < 0x7f800000) :
    UnpackedNonnegFin (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]; rfl
  have hExpLt : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat < 255 := by
    change (b.toNat >>> 23) % 256 < 255; rw [Nat.shiftRight_eq_div_pow]; omega
  have hExpNe : Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b ≠
      -1#Float.Model.Format.binary32.exponentBits := by
    intro hExp; have h := congrArg BitVec.toNat hExp
    change (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 255 at h
    omega
  unfold Float.Model.UnpackedFloat.unpack; dsimp only; rw [hSignPos, ite_eq_right hExpNe]
  split
  · rename_i hExpZero
    split
    · trivial
    · unfold UnpackedNonnegFin
      have h0 : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 0 := by
        rw [hExpZero]; rfl
      change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
        (127 + 23) + 1 + 127 + 23).toNat < 255
      rw [h0]; decide
  · unfold UnpackedNonnegFin
    change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
      (127 + 23) + 127 + 23).toNat < 255
    omega

private theorem unpacked_mul_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : UnpackedNonnegFin u₁) (h₂ : UnpackedNonnegFin u₂) :
    UnpackedNonneg (Float.Model.UnpackedFloat.mul Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity _ => cases h₁
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | finite s₁ m₁ e₁ _ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ m₂ e₂ _ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          exact roundWithAccuracy_pos_nonneg Float.Model.Format.binary32 (m₁ * m₂) (e₁ + e₂) .exact

private theorem decreaseExponent_fst_pos (m : Nat) (e target : Int) (hm : 0 < m) :
    0 < (Float.Model.UnpackedFloat.decreaseExponent m e target).1 := by
  unfold Float.Model.UnpackedFloat.decreaseExponent; dsimp only; rw [Nat.shiftLeft_eq]
  exact Nat.mul_pos hm (Nat.two_pow_pos _)

private theorem unpacked_add_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : UnpackedNonneg u₁) (h₂ : UnpackedNonneg u₂) :
    UnpackedNonneg (Float.Model.UnpackedFloat.add Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | finite s₁ m₁ e₁ hm₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ m₂ e₂ hm₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          unfold Float.Model.UnpackedFloat.add; dsimp only
          have hp1 := decreaseExponent_fst_pos m₁ e₁ (min e₁ e₂) hm₁
          have hp2 := decreaseExponent_fst_pos m₂ e₂ (min e₁ e₂) hm₂
          have hSumPos : 0 <
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1 := by
            simp only [Float.Model.UnpackedFloat.Sign.apply]; omega
          have hCmp : compare
              (Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1) 0 = .gt :=
            Int.compare_eq_gt.mpr hSumPos
          unfold Float.Model.UnpackedFloat.normalize
          rw [hCmp]
          exact roundWithAccuracy_pos_nonneg Float.Model.Format.binary32 _ _ .exact

private theorem binary32_mul_le_posInf (a b : Binary32) (ha : NonnegFinite a) (hb : NonnegFinite b) :
    (a.mul b).bits.toNat ≤ 0x7f800000 := by
  have haLt : a.bits.toBitVec.toNat < 0x7f800000 := (nonnegFinite_iff_lt_posInf a).mp ha
  have hbLt : b.bits.toBitVec.toNat < 0x7f800000 := (nonnegFinite_iff_lt_posInf b).mp hb
  have hpA := pack_nonnegFin_lt_posInf _ (unpack_of_lt_posInf a.bits.toBitVec haLt)
  have hpB := pack_nonnegFin_lt_posInf _ (unpack_of_lt_posInf b.bits.toBitVec hbLt)
  exact pack_nonneg_le_posInf _
    (unpacked_mul_nonneg _ _ (unpack_of_lt_posInf _ hpA) (unpack_of_lt_posInf _ hpB))

private theorem binary32_add_le_posInf (a b : Binary32)
    (ha : a.bits.toNat ≤ 0x7f800000) (hb : b.bits.toNat ≤ 0x7f800000) :
    (a.add b).bits.toNat ≤ 0x7f800000 := by
  have hpA := pack_nonneg_le_posInf _ (unpack_of_le_posInf a.bits.toBitVec ha)
  have hpB := pack_nonneg_le_posInf _ (unpack_of_le_posInf b.bits.toBitVec hb)
  exact pack_nonneg_le_posInf _
    (unpacked_add_nonneg _ _ (unpack_of_le_posInf _ hpA) (unpack_of_le_posInf _ hpB))

private theorem admitOp_default_nonnegFinite_of_le_posInf (x : Binary32)
    (hx : x.bits.toNat ≤ 0x7f800000) : NonnegFinite (admitOp defaultR2A2CapOps x) := by
  unfold admitOp defaultR2A2CapOps admitWord32; dsimp only
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    have hFin := (isFiniteBits32_iff_finite x).mp h
    unfold Binary32.Finite Binary32.magnitude at hFin
    rw [UInt32.toNat_and] at hFin
    have hMod : x.bits.toNat &&& (0x7fffffff : UInt32).toNat = x.bits.toNat % 2 ^ 31 :=
      Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
    rw [hMod] at hFin
    exact (nonnegFinite_iff_lt_posInf x).mpr (by omega)
  · rw [ite_eq_right h]; exact zero_nonnegFinite

private theorem maxEmaUpdate_cslu_nonnegFinite (lv om vOld mag : Binary32)
    (hlv : NonnegFinite lv) (hom : NonnegFinite om) (hv : NonnegFinite vOld) :
    NonnegFinite (maxEmaUpdate defaultR2A2CapOps lv om vOld mag) := by
  have hm : NonnegFinite (abs32 (admitOp defaultR2A2CapOps mag)) :=
    abs32_nonnegFinite _ (admit32_finite mag)
  have hvOld : NonnegFinite (admitOp defaultR2A2CapOps vOld) :=
    admitOp_default_nonnegFinite_of_le_posInf vOld (Nat.le_of_lt ((nonnegFinite_iff_lt_posInf vOld).mp hv))
  have h1 := binary32_mul_le_posInf om _ hom hvOld
  have h2 := binary32_mul_le_posInf lv _ hlv hm
  have hDec := admitOp_default_nonnegFinite_of_le_posInf _ (binary32_add_le_posInf _ _ h1 h2)
  unfold maxEmaUpdate; dsimp only; split
  · exact hm
  · exact hDec

private theorem defaultLambdaV_nn : NonnegFinite defaultLambdaV := ⟨by decide, by decide⟩
private theorem defaultOneMinusLambdaV_nn : NonnegFinite defaultOneMinusLambdaV := ⟨by decide, by decide⟩

private theorem applyRewNorm_cslu_nonnegFinite (w : Acorn.Wire.WireInterface)
    (sigmaR rew : Binary32) (hSig : NonnegFinite sigmaR) :
    NonnegFinite (applyRewNorm defaultR2A2CapOps (Config.forWire w).baseCfg sigmaR rew).1 := by
  unfold applyRewNorm; dsimp only; split
  · exact hSig
  · exact maxEmaUpdate_cslu_nonnegFinite _ _ _ _ defaultLambdaV_nn defaultOneMinusLambdaV_nn hSig

private theorem computeDb_cslu_nonnegFinite (w : Acorn.Wire.WireInterface)
    (td xi hi vOld : Binary32) (hv : NonnegFinite vOld) :
    NonnegFinite (computeDb defaultR2A2CapOps (Config.forWire w).baseCfg td xi hi vOld).1 := by
  unfold computeDb; split
  · exact hv
  · exact maxEmaUpdate_cslu_nonnegFinite _ _ _ _ defaultLambdaV_nn defaultOneMinusLambdaV_nn hv

theorem clampParam32_bg_contains (w : Acorn.Wire.WireInterface) (x : Binary32) :
    csluBgRange.Contains (clampParam32 (Config.forWire w) .gateBias x) := by
  unfold clampParam32 Config.paramLo32 Config.paramHi32 Config.forWire
  dsimp only
  simpa only [Interval32.saturate, csluBgRange] using Interval32.saturate_contains csluBgRange (admit32 x)

theorem clampParam32_bv_contains (w : Acorn.Wire.WireInterface) (x : Binary32) :
    csluBvRange.Contains (clampParam32 (Config.forWire w) .valBias x) := by
  unfold clampParam32 Config.paramLo32 Config.paramHi32 Config.forWire
  dsimp only
  simpa only [Interval32.saturate, csluBvRange] using Interval32.saturate_contains csluBvRange (admit32 x)

theorem clampParam32_weight_finite (w : Acorn.Wire.WireInterface) (x : Binary32) :
    (clampParam32 (Config.forWire w) .weight x).Finite := by
  unfold clampParam32 Config.paramLo32 Config.paramHi32 Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  simpa only [Interval32.saturate] using (Interval32.saturate_contains iv (admit32 x)).1

theorem initBgForUnit_contains (u : Nat) : csluBgRange.Contains (initBgForUnit u) := by
  unfold initBgForUnit
  generalize hq : u / 2 = q
  clear hq u
  match q with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | _ + 7 => change csluBgRange.Contains ⟨3231384469⟩; decide

theorem zero_in_csluBvRange : csluBvRange.Contains Binary32.zero := by decide

theorem getB32_finite {arr : Array Binary32} (h : ArrayAll Binary32.Finite arr) (idx : Nat) :
    (getB32 arr idx).Finite := by
  unfold getB32; split
  · rename_i hLt; exact h idx hLt
  · exact zero_finite

theorem getB32_nonnegFinite {arr : Array Binary32} (h : ArrayAll NonnegFinite arr) (idx : Nat) :
    NonnegFinite (getB32 arr idx) := by
  unfold getB32; split
  · rename_i hLt; exact h idx hLt
  · exact zero_nonnegFinite

theorem getNat_lt {k : Nat} (hk : 0 < k) {arr : Array Nat} (h : ArrayAll (· < k) arr) (idx : Nat) :
    getNat arr idx < k := by
  unfold getNat; split
  · rename_i hLt; exact h idx hLt
  · exact hk

theorem foldNatRec_preserves {α : Type} (P : α → Prop) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → α),
      P acc → (∀ a k, P a → P (f a k)) → P (foldNatRec rem i acc f)
  | 0, _, _, _, h0, _ => h0
  | rem + 1, i, acc, f, h0, hS => foldNatRec_preserves P rem (i + 1) (f acc i) f (hS acc i h0) hS

theorem foldNat_preserves' {α : Type} (P : α → Prop) (n : Nat) (init : α) (f : α → Nat → α)
    (h0 : P init) (hS : ∀ a k, P a → P (f a k)) : P (foldNat n init f) :=
  foldNatRec_preserves P n 0 init f h0 hS

theorem foldNatRecCosted_preserves {α : Type} (P : α → Prop) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → CostedWith CsluSite α),
      P acc → (∀ a k, P a → P (f a k).val) → P (foldNatRecCosted rem i acc f).val
  | 0, _, acc, _, h0, _ => by unfold foldNatRecCosted; simpa only [CostedWith.op_val] using h0
  | rem + 1, i, acc, f, h0, hS => by
    unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val]
    exact foldNatRecCosted_preserves P rem (i + 1) _ f (hS acc i h0) hS

theorem foldNatCosted_preserves' {α : Type} (P : α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith CsluSite α)
    (h0 : P init) (hS : ∀ a k, P a → P (f a k).val) : P (foldNatCosted n init f).val :=
  foldNatRecCosted_preserves P n 0 init f h0 hS

theorem foldNatCosted_apply {α : Type} {P Q : α → Prop} (n : Nat) (init : α)
    (f : α → Nat → CostedWith CsluSite α)
    (h0 : P init) (hS : ∀ a k, P a → P (f a k).val) (hQ : ∀ a, P a → Q a) :
    Q (foldNatCosted n init f).val :=
  hQ _ (foldNatCosted_preserves' P n init f h0 hS)

theorem r2a2FoldNatCosted_preserves' {α : Type} (P : α → Prop) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → CostedWith R2A2CapSite α),
      P acc → (∀ a k, P a → P (f a k).val) → P (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).val
  | 0, _, acc, _, h0, _ => by unfold Acorn.R2A2Cap.foldNatRecCosted; simpa only [CostedWith.op_val] using h0
  | rem + 1, i, acc, f, h0, hS => by
    unfold Acorn.R2A2Cap.foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val]
    exact r2a2FoldNatCosted_preserves' P rem (i + 1) _ f (hS acc i h0) hS

theorem r2a2FoldNatCosted_apply {α : Type} {P Q : α → Prop} (n : Nat) (init : α)
    (f : α → Nat → CostedWith R2A2CapSite α)
    (h0 : P init) (hS : ∀ a k, P a → P (f a k).val) (hQ : ∀ a, P a → Q a) :
    Q (Acorn.R2A2Cap.foldNatCosted n init f).val :=
  hQ _ (r2a2FoldNatCosted_preserves' P n 0 init f h0 hS)

theorem foldNatRecCosted_indexed {α : Type} (P : Nat → α → Prop) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → CostedWith CsluSite α),
      P i acc → (∀ k a, P k a → P (k + 1) (f a k).val) →
      P (i + rem) (foldNatRecCosted rem i acc f).val
  | 0, i, acc, _, h0, _ => by unfold foldNatRecCosted; simpa only [CostedWith.op_val, Nat.add_zero] using h0
  | rem + 1, i, acc, f, h0, hS => by
    unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val]
    have hEq : i + 1 + rem = i + (rem + 1) := by omega
    rw [← hEq]
    exact foldNatRecCosted_indexed P rem (i + 1) _ f (hS i acc h0) hS

theorem foldNatRecCosted_bounded {α : Type} (P : Nat → α → Prop) (limit : Nat) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → CostedWith CsluSite α),
      i + rem = limit → P i acc →
      (∀ k a, k < limit → P k a → P (k + 1) (f a k).val) →
      P limit (foldNatRecCosted rem i acc f).val
  | 0, i, acc, _, hEq, h0, _ => by
    unfold foldNatRecCosted; simp only [CostedWith.op_val]
    have hi : i = limit := by omega
    rwa [← hi]
  | rem + 1, i, acc, f, hEq, h0, hS => by
    unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val]
    exact foldNatRecCosted_bounded P limit rem (i + 1) _ f (by omega) (hS i acc (by omega) h0) hS

theorem foldNatCosted_bounded_apply {α : Type} {P : Nat → α → Prop} {Q : α → Prop}
    (n : Nat) (init : α) (f : α → Nat → CostedWith CsluSite α)
    (h0 : P 0 init) (hS : ∀ k a, k < n → P k a → P (k + 1) (f a k).val)
    (hQ : ∀ a, P n a → Q a) : Q (foldNatCosted n init f).val :=
  hQ _ (foldNatRecCosted_bounded P n n 0 init f (by omega) h0 hS)

theorem foldNatRec_indexed {α : Type} (P : Nat → α → Prop) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → α),
      P i acc → (∀ k a, P k a → P (k + 1) (f a k)) →
      P (i + rem) (foldNatRec rem i acc f)
  | 0, i, acc, _, h0, _ => by unfold foldNatRec; simpa only [Nat.add_zero] using h0
  | rem + 1, i, acc, f, h0, hS => by
    unfold foldNatRec
    have hEq : i + 1 + rem = i + (rem + 1) := by omega
    rw [← hEq]
    exact foldNatRec_indexed P rem (i + 1) _ f (hS i acc h0) hS

theorem foldNatRec_bounded {α : Type} (P : Nat → α → Prop) (limit : Nat) :
    ∀ (rem i : Nat) (acc : α) (f : α → Nat → α),
      i + rem = limit → P i acc →
      (∀ k a, k < limit → P k a → P (k + 1) (f a k)) →
      P limit (foldNatRec rem i acc f)
  | 0, i, acc, _, hEq, h0, _ => by
    unfold foldNatRec
    have hi : i = limit := by omega
    rwa [← hi]
  | rem + 1, i, acc, f, hEq, h0, hS => by
    unfold foldNatRec
    exact foldNatRec_bounded P limit rem (i + 1) _ f (by omega) (hS i acc (by omega) h0) hS

structure WellFormedSparse (sp : SparseParams) : Prop where
  valWSize : sp.valW.size = r2a2CapSparseCount
  valWFinite : ArrayAll Binary32.Finite sp.valW
  valBSize : sp.valB.size = r2a2CapBankSize
  valBFinite : ArrayAll Binary32.Finite sp.valB
  gateWSize : sp.gateW.size = r2a2CapSparseCount
  gateWFinite : ArrayAll Binary32.Finite sp.gateW
  gateBSize : sp.gateB.size = r2a2CapBankSize
  gateBFinite : ArrayAll Binary32.Finite sp.gateB
  vSpSize : sp.vSp.size = r2a2CapBankSize
  vSpNonneg : ArrayAll NonnegFinite sp.vSp

structure WellFormedCross (cr : CrossExtra) : Prop where
  pool1ValIdxSize : cr.pool1ValIdx.size = csluHalfBank
  pool1ValIdxLt : ArrayAll (· < csluVarChanCap) cr.pool1ValIdx
  gateWMemSize : cr.gateWMem.size = r2a2CapSparseCount
  gateWMemFinite : ArrayAll Binary32.Finite cr.gateWMem
  crossBoundSize : cr.crossBound.size = csluHalfBank
  bankResetCntSize : cr.bankResetCnt.size = csluBankSize

structure WellFormedReadout (actCount : Nat) (hd : ReadoutParams) : Prop where
  wLinSize : hd.wLin.size = actCount * r2a2CapObsDim
  wLinFinite : ArrayAll Binary32.Finite hd.wLin
  betaLinSize : hd.betaLin.size = actCount * r2a2CapObsDim
  betaLinBounded : ArrayAll r2a2CapBetaLinRange.Contains hd.betaLin
  hLinSize : hd.hLin.size = actCount * r2a2CapObsDim
  hLinFinite : ArrayAll Binary32.Finite hd.hLin
  vLinSize : hd.vLin.size = actCount * r2a2CapObsDim
  vLinNonneg : ArrayAll NonnegFinite hd.vLin
  wNlSize : hd.wNl.size = actCount * r2a2CapBankSize
  wNlFinite : ArrayAll Binary32.Finite hd.wNl
  betaNlSize : hd.betaNl.size = actCount * r2a2CapBankSize
  betaNlBounded : ArrayAll r2a2CapBetaNlRange.Contains hd.betaNl
  hNlSize : hd.hNl.size = actCount * r2a2CapBankSize
  hNlFinite : ArrayAll Binary32.Finite hd.hNl
  vNlSize : hd.vNl.size = actCount * r2a2CapBankSize
  vNlNonneg : ArrayAll NonnegFinite hd.vNl
  wBiasSize : hd.wBias.size = actCount
  wBiasFinite : ArrayAll Binary32.Finite hd.wBias
  betaBiasSize : hd.betaBias.size = actCount
  betaBiasBounded : ArrayAll r2a2CapBetaBiasRange.Contains hd.betaBias
  hBiasSize : hd.hBias.size = actCount
  hBiasFinite : ArrayAll Binary32.Finite hd.hBias
  vBiasSize : hd.vBias.size = actCount
  vBiasNonneg : ArrayAll NonnegFinite hd.vBias

structure WellFormedMemHead (actCount : Nat) (mh : MemReadout) : Prop where
  wMemSize : mh.wMem.size = actCount * csluMemUnits
  wMemFinite : ArrayAll Binary32.Finite mh.wMem
  betaMemSize : mh.betaMem.size = actCount * csluMemUnits
  betaMemBounded : ArrayAll r2a2CapBetaLinRange.Contains mh.betaMem
  hMemSize : mh.hMem.size = actCount * csluMemUnits
  hMemFinite : ArrayAll Binary32.Finite mh.hMem
  vMemSize : mh.vMem.size = actCount * csluMemUnits
  vMemNonneg : ArrayAll NonnegFinite mh.vMem

structure WellFormedStats (st : UnitStats) : Prop where
  fMeanSize : st.fMean.size = r2a2CapBankSize
  fMeanFinite : ArrayAll Binary32.Finite st.fMean
  fVarSize : st.fVar.size = r2a2CapBankSize
  fVarFinite : ArrayAll Binary32.Finite st.fVar
  rankUtilSize : st.rankUtil.size = r2a2CapBankSize
  rankUtilFinite : ArrayAll Binary32.Finite st.rankUtil
  unitAgeSize : st.unitAge.size = r2a2CapBankSize

structure WellFormedRec (r : RecState) : Prop where
  bgSize : r.params.bg.size = csluMemUnits
  bgBounded : ArrayAll csluBgRange.Contains r.params.bg
  bvSize : r.params.bv.size = csluMemUnits
  bvBounded : ArrayAll csluBvRange.Contains r.params.bv
  wgSize : r.params.wg.size = csluMemSlots
  wgFinite : ArrayAll Binary32.Finite r.params.wg
  wvSize : r.params.wv.size = csluMemSlots
  wvFinite : ArrayAll Binary32.Finite r.params.wv
  eBgSize : r.traces.eBg.size = csluMemUnits
  eBgFinite : ArrayAll Binary32.Finite r.traces.eBg
  eBvSize : r.traces.eBv.size = csluMemUnits
  eBvFinite : ArrayAll Binary32.Finite r.traces.eBv
  eWgSize : r.traces.eWg.size = csluMemSlots
  eWgFinite : ArrayAll Binary32.Finite r.traces.eWg
  eWvSize : r.traces.eWv.size = csluMemSlots
  eWvFinite : ArrayAll Binary32.Finite r.traces.eWv
  vBgSize : r.traces.vBg.size = csluMemUnits
  vBgNonneg : ArrayAll NonnegFinite r.traces.vBg
  vBvSize : r.traces.vBv.size = csluMemUnits
  vBvNonneg : ArrayAll NonnegFinite r.traces.vBv
  vWgSize : r.traces.vWg.size = csluMemSlots
  vWgNonneg : ArrayAll NonnegFinite r.traces.vWg
  vWvSize : r.traces.vWv.size = csluMemSlots
  vWvNonneg : ArrayAll NonnegFinite r.traces.vWv
  hCurSize : r.dyn.hCur.size = csluMemUnits
  hCurFinite : ArrayAll Binary32.Finite r.dyn.hCur
  hPrevSize : r.dyn.hPrev.size = csluMemUnits
  hPrevFinite : ArrayAll Binary32.Finite r.dyn.hPrev
  hMeanSize : r.dyn.hMean.size = csluMemUnits
  hMeanFinite : ArrayAll Binary32.Finite r.dyn.hMean
  hVarSize : r.dyn.hVar.size = csluMemUnits
  hVarNonneg : ArrayAll NonnegFinite r.dyn.hVar
  recUtilSize : r.dyn.recUtil.size = csluMemUnits
  recUtilNonneg : ArrayAll NonnegFinite r.dyn.recUtil
  recAgeSize : r.dyn.recAge.size = csluMemUnits
  inIdxSize : r.wiring.inIdx.size = csluMemSlots
  inIdxLt : ArrayAll (· < csluObsIdxCap) r.wiring.inIdx
  slotUtilSize : r.wiring.slotUtil.size = csluMemSlots
  slotUtilNonneg : ArrayAll NonnegFinite r.wiring.slotUtil
  slotAgeSize : r.wiring.slotAge.size = csluMemSlots
  recResetCntSize : r.wiring.recResetCnt.size = csluMemUnits

structure WellFormedProposer (actCount : Nat) (p : ProposerState) : Prop where
  z0Size : p.traces.z0.size = csluObsDim
  z0Finite : ArrayAll Binary32.Finite p.traces.z0
  z1Size : p.traces.z1.size = csluObsDim
  z1Finite : ArrayAll Binary32.Finite p.traces.z1
  x2EmaSize : p.traces.x2Ema.size = csluObsDim
  x2EmaNonneg : ArrayAll NonnegFinite p.traces.x2Ema
  trM0Size : p.traces.trM0.size = actCount * csluObsDim
  trM0Finite : ArrayAll Binary32.Finite p.traces.trM0
  trV0Size : p.traces.trV0.size = actCount * csluObsDim
  trV0Nonneg : ArrayAll NonnegFinite p.traces.trV0
  trM1Size : p.traces.trM1.size = actCount * csluObsDim
  trM1Finite : ArrayAll Binary32.Finite p.traces.trM1
  trV1Size : p.traces.trV1.size = actCount * csluObsDim
  trV1Nonneg : ArrayAll NonnegFinite p.traces.trV1
  varMSize : p.varStats.varM.size = csluObsDim
  varMFinite : ArrayAll Binary32.Finite p.varStats.varM
  varS2Size : p.varStats.varS2.size = csluObsDim
  varS2Nonneg : ArrayAll NonnegFinite p.varStats.varS2
  varE2Size : p.varStats.varE2.size = csluObsDim
  varE2Nonneg : ArrayAll NonnegFinite p.varStats.varE2
  varS1Size : p.varStats.varS1.size = csluObsDim
  varS1Nonneg : ArrayAll NonnegFinite p.varStats.varS1
  varW2Size : p.varStats.varW2.size = csluObsDim
  varW2Nonneg : ArrayAll NonnegFinite p.varStats.varW2
  tdEmaNonneg : NonnegFinite p.tdStats.tdEma
  tdExcS2Nonneg : NonnegFinite p.tdStats.tdExcS2
  s1TdNonneg : NonnegFinite p.tdStats.s1Td
  varSeenLt : p.tdStats.varSeen < csluVarSeenCap
  tdMeanSize : p.tdStats.tdMean.size = actCount
  tdMeanFinite : ArrayAll Binary32.Finite p.tdStats.tdMean
  actDecaySize : p.tdStats.actDecay.size = actCount
  actDecayNonneg : ArrayAll NonnegFinite p.tdStats.actDecay
  actSeenSize : p.tdStats.actSeen.size = actCount
  actSeenLt : ArrayAll (· < csluActSeenCap) p.tdStats.actSeen
  chanScoreSize : p.scores.chanScore.size = csluObsDim
  chanScoreNonneg : ArrayAll NonnegFinite p.scores.chanScore
  chanPeakSize : p.scores.chanPeak.size = csluObsDim
  chanPeakNonneg : ArrayAll NonnegFinite p.scores.chanPeak
  varScoreSize : p.scores.varScore.size = csluObsDim
  varScoreNonneg : ArrayAll NonnegFinite p.scores.varScore
  topChansSize : p.scores.topChans.size = csluTopChans
  topChansLt : ArrayAll (· < csluObsIdxCap) p.scores.topChans
  topVarChansSize : p.scores.topVarChans.size = csluTopVar
  topVarChansLt : ArrayAll (· < csluVarChanCap) p.scores.topVarChans
  topVarCountLt : p.scores.topVarCount < csluTopVarCountCap

@[expose] def WellFormedPrev (actCount : Nat) (pr : Option (CsluPrevRecord actCount)) : Prop :=
  match pr with
  | none => True
  | some p =>
    p.base.obs.size = csluObsDim ∧
    ArrayAll Binary32.Finite p.base.obs ∧
    p.base.feats.size = csluBankSize ∧
    ArrayAll Binary32.Finite p.base.feats ∧
    p.base.pPre.size = csluBankSize ∧
    ArrayAll Binary32.Finite p.base.pPre ∧
    p.base.qPre.size = csluBankSize ∧
    ArrayAll Binary32.Finite p.base.qPre ∧
    p.base.qVal.Finite ∧
    p.prevH.size = csluMemUnits ∧
    ArrayAll Binary32.Finite p.prevH

structure WellFormedState (w : Acorn.Wire.WireInterface) (s : WireState w) : Prop where
  cfgEq : s.cfg = Config.forWire w
  rngNonzero : s.actRng ≠ Acorn.Rng.Xoshiro256.zero
  gtP0Finite : s.gtAccrualP0.Finite
  gtP1Finite : s.gtAccrualP1.Finite
  sigmaRNonneg : NonnegFinite s.sigmaR
  sparseWf : WellFormedSparse s.sparse
  crossWf : WellFormedCross s.cross
  headWf : WellFormedReadout w.iface.maxActions.word.toNat s.head
  memHeadWf : WellFormedMemHead w.iface.maxActions.word.toNat s.memHead
  statsWf : WellFormedStats s.stats
  recWf : WellFormedRec s.mem
  propWf : WellFormedProposer w.iface.maxActions.word.toNat s.prop
  prevWf : WellFormedPrev w.iface.maxActions.word.toNat s.prev

private theorem updateBeta32_lin_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaLinRange.Contains (updateBeta32 (Config.forWire w).baseCfg .linear b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only; rw [← r2a2CapBetaMaxLin_eq]
  have h := Interval32.saturate_contains r2a2CapBetaLinRange ((admit32 b).add (admit32 db))
  exact h

private theorem updateBeta32_nl_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaNlRange.Contains (updateBeta32 (Config.forWire w).baseCfg .nonlinear b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only
  change r2a2CapBetaLinRange.Contains
    (((admit32 b).add (admit32 db)).saturate defaultBetaMin (Portable.ln defaultEtaLin))
  rw [← r2a2CapBetaMaxLin_eq]
  exact Interval32.saturate_contains r2a2CapBetaLinRange ((admit32 b).add (admit32 db))

private theorem updateBeta32_bias_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaBiasRange.Contains (updateBeta32 (Config.forWire w).baseCfg .bias b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only; rw [← r2a2CapBetaMaxBias_eq]
  exact Interval32.saturate_contains r2a2CapBetaBiasRange ((admit32 b).add (admit32 db))

private theorem saturate_weight_finite (w : Acorn.Wire.WireInterface) (x : Binary32) :
    (x.saturate (Config.forWire w).baseCfg.weightBound.negate
      (Config.forWire w).baseCfg.weightBound).Finite := by
  unfold Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  exact (Interval32.saturate_contains iv x).1

private theorem biasTransfer32_finite (w : Acorn.Wire.WireInterface) (wb fm wu : Binary32) :
    (biasTransfer32 (Config.forWire w).baseCfg wb fm wu).Finite := by
  unfold biasTransfer32 Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  let sym : Symmetric32 := ⟨iv, rfl, by decide⟩
  exact (sym.symmetric_project_contains _).1

private theorem unifWeight_default_finite (scale : Binary32) (rng : Acorn.Rng.Xoshiro256) :
    (unifWeight defaultCsluOps scale rng).1.Finite := by
  unfold unifWeight; exact admitCsluOp_default_finite _

private theorem initBalancedCol_preserves (arr : Array Binary32) (stride col actCount : Nat)
    (scale : Binary32) (rng : Acorn.Rng.Xoshiro256) (n : Nat)
    (hSz : arr.size = n) (hFin : ArrayAll Binary32.Finite arr) :
    let res := initBalancedCol defaultCsluOps arr stride col actCount scale rng
    res.1.size = n ∧ ArrayAll Binary32.Finite res.1 := by
  unfold initBalancedCol; dsimp only
  have h1 : let t := foldNat actCount (arr, PortableTrig.zero64, rng) fun (aArr, sum64, r) a =>
      let (w, r1) := unifWeight defaultCsluOps scale r
      (setB32 aArr (a * stride + col) w, sum64.add (Conversion.widen w), r1)
      t.1.size = n ∧ ArrayAll Binary32.Finite t.1 := by
    refine foldNat_preserves'
      (fun t : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
        t.1.size = n ∧ ArrayAll Binary32.Finite t.1) actCount _ _ ⟨hSz, hFin⟩ fun t _ ⟨hs, hf⟩ => ?_
    dsimp only
    exact ⟨(setB32_size _ _ _).trans hs, arrayAll_setB32 hf _ (unifWeight_default_finite _ _)⟩
  refine foldNat_preserves' (fun a => a.size = n ∧ ArrayAll Binary32.Finite a) actCount _ _ h1
    fun a _ ⟨hs, hf⟩ =>
      ⟨(setB32_size _ _ _).trans hs, arrayAll_setB32 hf _ (admitCsluOp_default_finite _)⟩

private theorem admitOp_r2a2For_cfg (cfg : Config) (x : Binary32) :
    admitOp (r2a2OpsFor defaultCsluOps cfg) x = admitOp defaultR2A2CapOps x := rfl

private theorem admitOp_r2a2For (w : Acorn.Wire.WireInterface) (x : Binary32) :
    admitOp (r2a2OpsFor defaultCsluOps (Config.forWire w)) x = admitOp defaultR2A2CapOps x :=
  admitOp_r2a2For_cfg (Config.forWire w) x

private theorem updateBetaOp_r2a2For_cfg (cfg : Config) (bCfg : Acorn.R2A2Cap.Config)
    (b : Block) (β dβ : Binary32) :
    updateBetaOp (r2a2OpsFor defaultCsluOps cfg) bCfg b β dβ = updateBeta32 bCfg b β dβ := rfl

private theorem updateBetaOp_r2a2For (w : Acorn.Wire.WireInterface) (b : Block) (β dβ : Binary32) :
    updateBetaOp (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg b β dβ =
      updateBeta32 (Config.forWire w).baseCfg b β dβ :=
  updateBetaOp_r2a2For_cfg (Config.forWire w) (Config.forWire w).baseCfg b β dβ

private theorem computeDb_r2a2For_cfg (cfg : Config) (bCfg : Acorn.R2A2Cap.Config)
    (td xi hi vOld : Binary32) :
    computeDb (r2a2OpsFor defaultCsluOps cfg) bCfg td xi hi vOld =
      computeDb defaultR2A2CapOps bCfg td xi hi vOld := rfl

private theorem computeDb_r2a2For (w : Acorn.Wire.WireInterface) (td xi hi vOld : Binary32) :
    computeDb (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg td xi hi vOld =
      computeDb defaultR2A2CapOps (Config.forWire w).baseCfg td xi hi vOld :=
  computeDb_r2a2For_cfg (Config.forWire w) (Config.forWire w).baseCfg td xi hi vOld

private theorem applyRewNorm_r2a2For_cfg (cfg : Config) (bCfg : Acorn.R2A2Cap.Config)
    (sigmaR rew : Binary32) :
    applyRewNorm (r2a2OpsFor defaultCsluOps cfg) bCfg sigmaR rew =
      applyRewNorm defaultR2A2CapOps bCfg sigmaR rew := rfl

private theorem applyRewNorm_r2a2For (w : Acorn.Wire.WireInterface) (sigmaR rew : Binary32) :
    applyRewNorm (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg sigmaR rew =
      applyRewNorm defaultR2A2CapOps (Config.forWire w).baseCfg sigmaR rew :=
  applyRewNorm_r2a2For_cfg (Config.forWire w) (Config.forWire w).baseCfg sigmaR rew

private theorem foldNatRec_congr' {α : Type} (n i : Nat) (a1 a2 : α)
    (f1 f2 : α → Nat → α) (hA : a1 = a2) (hF : ∀ a k, f1 a k = f2 a k) :
    foldNatRec n i a1 f1 = foldNatRec n i a2 f2 := by
  induction n generalizing i a1 a2 with
  | zero => exact hA
  | succ rem ih =>
    unfold foldNatRec
    exact ih (i + 1) (f1 a1 i) (f2 a2 i) (by rw [hA, hF])

private theorem initRandomWeights_r2a2For_cfg (cfg : Config) (n : Nat)
    (rng : Acorn.Rng.Xoshiro256) :
    initRandomWeights (r2a2OpsFor defaultCsluOps cfg) n rng =
      initRandomWeights defaultR2A2CapOps n rng := by
  unfold initRandomWeights foldNat
  refine foldNatRec_congr' n 0 _ _ _ _ rfl fun a _ => ?_
  rfl

private theorem agentInit_r2a2For_cfg (cfg : Config) (w : Acorn.Wire.WireInterface)
    (bCfg : Acorn.R2A2Cap.Config) (seed : UInt64) :
    Acorn.R2A2Cap.AgentState.initialWith (r2a2OpsFor defaultCsluOps cfg) w bCfg seed =
      Acorn.R2A2Cap.AgentState.initial w bCfg seed := by
  unfold Acorn.R2A2Cap.AgentState.initial Acorn.R2A2Cap.AgentState.initialWith
  dsimp only
  rw [initRandomWeights_r2a2For_cfg, initRandomWeights_r2a2For_cfg]
  rfl

private theorem agentInit_r2a2For (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    Acorn.R2A2Cap.AgentState.initialWith (r2a2OpsFor defaultCsluOps (Config.forWire w)) w
      (Config.forWire w).baseCfg seed =
      Acorn.R2A2Cap.AgentState.initial w (Acorn.R2A2Cap.Config.forWire w) seed :=
  agentInit_r2a2For_cfg (Config.forWire w) w (Acorn.R2A2Cap.Config.forWire w) seed

private theorem initCrossExtra_wf_cfg (cfg : Config) (rng0 : Acorn.Rng.Xoshiro256)
    (hObs : cfg.baseCfg.obsDim = csluObsDim) (hBank : cfg.baseCfg.bankSize = r2a2CapBankSize)
    (hMem : cfg.memUnits = csluMemUnits) :
    WellFormedCross (initCrossExtra defaultCsluOps cfg rng0).1 := by
  unfold initCrossExtra; dsimp only
  have hHalfB : cfg.baseCfg.bankSize / 2 = csluHalfBank := by rw [hBank]; rfl
  have hHalfMem : cfg.baseCfg.bankSize / 2 * cfg.memUnits = r2a2CapSparseCount := by rw [hHalfB, hMem]; rfl
  refine ⟨?_, ?_, ?_, ?_, Array.size_replicate.trans hHalfB, Array.size_replicate.trans hBank⟩
  · unfold foldNat
    have h := foldNatRec_indexed (fun k a => a.size = k ∧ ArrayAll (· < csluVarChanCap) a)
      (cfg.baseCfg.bankSize / 2) 0 (Array.mkEmpty (cfg.baseCfg.bankSize / 2))
      (fun acc pu => acc.push ((pu * 5 + 3) % max 1 cfg.baseCfg.obsDim))
      ⟨rfl, arrayAll_empty _⟩ fun k a ⟨hs, hl⟩ =>
        ⟨by rw [Array.size_push, hs],
          arrayAll_push hl (by
            have hPos : 0 < max 1 cfg.baseCfg.obsDim := by omega
            have hMod := Nat.mod_lt (k * 5 + 3) hPos
            rw [hObs] at hMod ⊢; unfold csluObsDim csluVarChanCap at *; omega)⟩
    exact h.1.trans (by rw [Nat.zero_add, hHalfB])
  · unfold foldNat
    have h := foldNatRec_indexed (fun k a => a.size = k ∧ ArrayAll (· < csluVarChanCap) a)
      (cfg.baseCfg.bankSize / 2) 0 (Array.mkEmpty (cfg.baseCfg.bankSize / 2))
      (fun acc pu => acc.push ((pu * 5 + 3) % max 1 cfg.baseCfg.obsDim))
      ⟨rfl, arrayAll_empty _⟩ fun k a ⟨hs, hl⟩ =>
        ⟨by rw [Array.size_push, hs],
          arrayAll_push hl (by
            have hPos : 0 < max 1 cfg.baseCfg.obsDim := by omega
            have hMod := Nat.mod_lt (k * 5 + 3) hPos
            rw [hObs] at hMod ⊢; unfold csluObsDim csluVarChanCap at *; omega)⟩
    exact h.2
  · unfold foldNat
    have h := foldNatRec_indexed
      (fun k (t : Array Binary32 × Acorn.Rng.Xoshiro256) => t.1.size = k ∧ ArrayAll Binary32.Finite t.1)
      (cfg.baseCfg.bankSize / 2 * cfg.memUnits) 0
      (Array.mkEmpty (cfg.baseCfg.bankSize / 2 * cfg.memUnits), rng0)
      (fun (arr, r) idx =>
        let i := idx % cfg.memUnits
        if i % 2 == 1 then
          let (w, r1) := unifWeight defaultCsluOps defaultGwScale r
          (arr.push w, r1)
        else (arr.push .zero, r))
      ⟨rfl, arrayAll_empty (cfg.baseCfg.bankSize / 2 * cfg.memUnits)⟩ fun k t ⟨hs, hf⟩ => by
        dsimp only; split
        · exact ⟨by rw [Array.size_push, hs], arrayAll_push hf (unifWeight_default_finite _ _)⟩
        · exact ⟨by rw [Array.size_push, hs], arrayAll_push hf zero_finite⟩
    exact h.1.trans (by rw [Nat.zero_add, hHalfMem])
  · unfold foldNat
    have h := foldNatRec_indexed
      (fun k (t : Array Binary32 × Acorn.Rng.Xoshiro256) => t.1.size = k ∧ ArrayAll Binary32.Finite t.1)
      (cfg.baseCfg.bankSize / 2 * cfg.memUnits) 0
      (Array.mkEmpty (cfg.baseCfg.bankSize / 2 * cfg.memUnits), rng0)
      (fun (arr, r) idx =>
        let i := idx % cfg.memUnits
        if i % 2 == 1 then
          let (w, r1) := unifWeight defaultCsluOps defaultGwScale r
          (arr.push w, r1)
        else (arr.push .zero, r))
      ⟨rfl, arrayAll_empty (cfg.baseCfg.bankSize / 2 * cfg.memUnits)⟩ fun k t ⟨hs, hf⟩ => by
        dsimp only; split
        · exact ⟨by rw [Array.size_push, hs], arrayAll_push hf (unifWeight_default_finite _ _)⟩
        · exact ⟨by rw [Array.size_push, hs], arrayAll_push hf zero_finite⟩
    exact h.2

private theorem initCrossExtra_wf (w : Acorn.Wire.WireInterface) (rng0 : Acorn.Rng.Xoshiro256) :
    WellFormedCross (initCrossExtra defaultCsluOps (Config.forWire w) rng0).1 :=
  initCrossExtra_wf_cfg (Config.forWire w) rng0 rfl rfl rfl

private theorem initPool1WNl_wf (w : Acorn.Wire.WireInterface) (hd : ReadoutParams)
    (rng0 : Acorn.Rng.Xoshiro256)
    (hHd : WellFormedReadout w.iface.maxActions.word.toNat hd) :
    WellFormedReadout w.iface.maxActions.word.toNat
      (initPool1WNl defaultCsluOps hd (Config.forWire w) w.iface.maxActions.word.toNat rng0).1 := by
  unfold initPool1WNl; dsimp only
  have hNl := foldNat_preserves'
    (fun t : Array Binary32 × Acorn.Rng.Xoshiro256 =>
      t.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite t.1)
    ((Config.forWire w).baseCfg.bankSize / 2) (hd.wNl, rng0)
    (fun (arr, r) pu => initBalancedCol defaultCsluOps arr (Config.forWire w).baseCfg.bankSize
      ((Config.forWire w).baseCfg.bankSize / 2 + pu) w.iface.maxActions.word.toNat defaultWnlScale r)
    ⟨hHd.wNlSize, hHd.wNlFinite⟩ fun t pu ⟨hs, hf⟩ =>
      initBalancedCol_preserves t.1 _ _ _ _ t.2 _ hs hf
  exact { hHd with wNlSize := hNl.1, wNlFinite := hNl.2 }

private theorem initMemReadout_wf (w : Acorn.Wire.WireInterface) (rng0 : Acorn.Rng.Xoshiro256) :
    WellFormedMemHead w.iface.maxActions.word.toNat
      (initMemReadout defaultCsluOps (Config.forWire w) w.iface.maxActions.word.toNat rng0).1 := by
  unfold initMemReadout; dsimp only
  have hMemU : (Config.forWire w).memUnits = csluMemUnits := rfl
  have hWm := foldNat_preserves'
    (fun t : Array Binary32 × Acorn.Rng.Xoshiro256 =>
      t.1.size = w.iface.maxActions.word.toNat * csluMemUnits ∧ ArrayAll Binary32.Finite t.1)
    (Config.forWire w).memUnits
    (Array.replicate (w.iface.maxActions.word.toNat * (Config.forWire w).memUnits) Binary32.zero, rng0)
    (fun (arr, r) i =>
      if i % 2 == 0 then
        initBalancedCol defaultCsluOps arr (Config.forWire w).memUnits i
          w.iface.maxActions.word.toNat defaultWmScale r
      else (arr, r))
    ⟨Array.size_replicate.trans (by rw [hMemU]), arrayAll_replicate _ zero_finite⟩
    fun t i ⟨hs, hf⟩ => by
      dsimp only; split
      · exact initBalancedCol_preserves t.1 _ _ _ _ t.2 _ hs hf
      · exact ⟨hs, hf⟩
  exact ⟨hWm.1, hWm.2, Array.size_replicate.trans (by rw [hMemU]),
    arrayAll_replicate _ (updateBeta32_lin_contains w _ _),
    Array.size_replicate.trans (by rw [hMemU]), arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans (by rw [hMemU]), arrayAll_replicate _ zero_nonnegFinite⟩

private theorem slotIndexAt_lt (cfg : Config) (hObs : cfg.baseCfg.obsDim = csluObsDim)
    (hSlots : ∀ row ∈ cfg.slotIndices, ∀ c ∈ row, c < csluObsIdxCap) (u k : Nat) :
    slotIndexAt cfg u k < csluObsIdxCap := by
  unfold slotIndexAt
  cases hRow : cfg.slotIndices[u]? with
  | none =>
    dsimp only; unfold slotChannel csluObsIdxCap; dsimp only; rw [hObs]
    exact Nat.mod_lt _ (by decide)
  | some row =>
    dsimp only
    cases hC : row[k]? with
    | none =>
      dsimp only; unfold slotChannel csluObsIdxCap; dsimp only; rw [hObs]
      exact Nat.mod_lt _ (by decide)
    | some c =>
      dsimp only
      exact hSlots row (List.mem_of_getElem? hRow) c (List.mem_of_getElem? hC)

private theorem buildSlotIndices_lt (obsDim memUnits fanIn adaptSlots : Nat)
    (hObs : obsDim = csluObsDim) :
    ∀ row ∈ buildSlotIndices obsDim memUnits fanIn adaptSlots, ∀ c ∈ row, c < csluObsIdxCap := by
  intro row hRow c hC
  unfold buildSlotIndices at hRow
  rcases List.mem_map.mp hRow with ⟨u, _, rfl⟩
  rcases List.mem_map.mp hC with ⟨k, _, rfl⟩
  unfold slotChannel csluObsIdxCap; dsimp only; rw [hObs]
  exact Nat.mod_lt _ (by decide)

private theorem initRecState_wf_cfg (cfg : Config)
    (hObs : cfg.baseCfg.obsDim = csluObsDim) (hMemU : cfg.memUnits = csluMemUnits)
    (hFan : cfg.sparseFanIn = csluSparseFanIn)
    (hSlotsLt : ∀ row ∈ cfg.slotIndices, ∀ c ∈ row, c < csluObsIdxCap) :
    WellFormedRec (initRecState cfg) := by
  unfold initRecState; dsimp only
  have hSlots : cfg.memUnits * cfg.sparseFanIn = csluMemSlots := by rw [hMemU, hFan]; rfl
  have hBg : (foldNat cfg.memUnits (Array.mkEmpty cfg.memUnits)
      fun acc u => acc.push (initBgForUnit u)).size = csluMemUnits ∧
      ArrayAll csluBgRange.Contains
        (foldNat cfg.memUnits (Array.mkEmpty cfg.memUnits)
          fun acc u => acc.push (initBgForUnit u)) := by
    unfold foldNat
    have h := foldNatRec_indexed
      (fun k a => a.size = k ∧ ArrayAll csluBgRange.Contains a)
      cfg.memUnits 0 (Array.mkEmpty cfg.memUnits)
      (fun acc u => acc.push (initBgForUnit u))
      ⟨rfl, arrayAll_empty _⟩ fun k a ⟨hs, hb⟩ =>
        ⟨by rw [Array.size_push, hs], arrayAll_push hb (initBgForUnit_contains k)⟩
    exact ⟨h.1.trans (by rw [Nat.zero_add, hMemU]), h.2⟩
  have hIn : (foldNat (cfg.memUnits * cfg.sparseFanIn)
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn))
      fun acc idx => acc.push (slotIndexAt cfg (idx / cfg.sparseFanIn) (idx % cfg.sparseFanIn))).size =
      csluMemSlots ∧
      ArrayAll (· < csluObsIdxCap)
        (foldNat (cfg.memUnits * cfg.sparseFanIn)
          (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn))
          fun acc idx => acc.push (slotIndexAt cfg (idx / cfg.sparseFanIn) (idx % cfg.sparseFanIn))) := by
    unfold foldNat
    have h := foldNatRec_indexed
      (fun k a => a.size = k ∧ ArrayAll (· < csluObsIdxCap) a)
      (cfg.memUnits * cfg.sparseFanIn) 0
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn))
      (fun acc idx => acc.push (slotIndexAt cfg (idx / cfg.sparseFanIn) (idx % cfg.sparseFanIn)))
      ⟨rfl, arrayAll_empty _⟩ fun k a ⟨hs, hl⟩ =>
        ⟨by rw [Array.size_push, hs], arrayAll_push hl (slotIndexAt_lt cfg hObs hSlotsLt _ _)⟩
    exact ⟨h.1.trans (by rw [Nat.zero_add, hSlots]), h.2⟩
  exact ⟨hBg.1, hBg.2,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_in_csluBvRange,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_finite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hMemU, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hMemU,
    hIn.1, hIn.2,
    Array.size_replicate.trans hSlots, arrayAll_replicate _ zero_nonnegFinite,
    Array.size_replicate.trans hSlots, Array.size_replicate.trans hMemU⟩

private theorem initRecState_wf (w : Acorn.Wire.WireInterface) :
    WellFormedRec (initRecState (Config.forWire w)) :=
  initRecState_wf_cfg (Config.forWire w) rfl rfl rfl (buildSlotIndices_lt _ _ _ _ rfl)

theorem csluWireInit_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    WellFormedState w (csluWireFactory.init w seed) := by
  rw [csluWireFactory_init_eq]
  unfold CsluState.initial CsluState.initialWith
  dsimp only
  have hBase := r2a2CapWireInit_wellFormed w (seed ^^^ 0xbf58476d1ce4e5b9)
  rw [r2a2CapWireFactory_init_eq] at hBase
  rw [agentInit_r2a2For]
  have hObs : (Config.forWire w).baseCfg.obsDim = csluObsDim := rfl
  have hFanIn : (R2A2Cap.Config.forWire w).fanIn = 16 := rfl
  have hSpCnt : (R2A2Cap.Config.forWire w).bankSize * ((R2A2Cap.Config.forWire w).fanIn / 2) =
      r2a2CapSparseCount := by rw [hFanIn]; change r2a2CapBankSize * (16 / 2) = r2a2CapSparseCount; rfl
  have hValWSz : (AgentState.initial w (R2A2Cap.Config.forWire w) (seed ^^^ 0xbf58476d1ce4e5b9)).sparse.valW.size =
      r2a2CapSparseCount := hBase.valWSize.trans hSpCnt
  have hGateWSz : (AgentState.initial w (R2A2Cap.Config.forWire w) (seed ^^^ 0xbf58476d1ce4e5b9)).sparse.gateW.size =
      r2a2CapSparseCount := hBase.gateWSize.trans hSpCnt
  have hHdBase : WellFormedReadout w.iface.maxActions.word.toNat
      (AgentState.initial w (R2A2Cap.Config.forWire w) (seed ^^^ 0xbf58476d1ce4e5b9)).head :=
    ⟨hBase.wLinSize, hBase.wLinFinite, hBase.betaLinSize, hBase.betaLinBounded,
      hBase.hLinSize, hBase.hLinFinite, hBase.vLinSize, hBase.vLinNonneg,
      hBase.wNlSize, hBase.wNlFinite, hBase.betaNlSize, hBase.betaNlBounded,
      hBase.hNlSize, hBase.hNlFinite, hBase.vNlSize, hBase.vNlNonneg,
      hBase.wBiasSize, hBase.wBiasFinite, hBase.betaBiasSize, hBase.betaBiasBounded,
      hBase.hBiasSize, hBase.hBiasFinite, hBase.vBiasSize, hBase.vBiasNonneg⟩
  refine ⟨rfl, Acorn.Rng.seed_nonzero _, zero_finite, zero_finite, zero_nonnegFinite,
    ?_, initCrossExtra_wf w _, initPool1WNl_wf w _ _ hHdBase, initMemReadout_wf w _,
    ⟨hBase.fMeanSize, hBase.fMeanFinite, hBase.fVarSize, hBase.fVarFinite,
      hBase.rankUtilSize, hBase.rankUtilFinite, hBase.unitAgeSize⟩,
    initRecState_wf w, ?_, trivial⟩
  · unfold initPool1ValW; dsimp only
    have hVw := foldNat_preserves'
      (fun a => a.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite a)
      ((Config.forWire w).baseCfg.bankSize / 2)
      (AgentState.initial w (R2A2Cap.Config.forWire w) (seed ^^^ 0xbf58476d1ce4e5b9)).sparse.valW
      (fun arr pu => setB32 arr (((Config.forWire w).baseCfg.bankSize / 2 + pu) * ((Config.forWire w).baseCfg.fanIn / 2)) Binary32.one)
      ⟨hValWSz, hBase.valWFinite⟩ fun a _ ⟨hs, hf⟩ =>
        ⟨(setB32_size _ _ _).trans hs, arrayAll_setB32 hf _ one_finite⟩
    exact ⟨hVw.1, hVw.2, hBase.valBSize, hBase.valBFinite, hGateWSz, hBase.gateWFinite,
      hBase.gateBSize, hBase.gateBFinite, hBase.vSpSize, hBase.vSpNonneg⟩
  · unfold initProposerState; dsimp only
    have hTopC : min (Config.forWire w).baseCfg.obsDim csluTopChansK = csluTopChans := rfl
    have hTopV : min (Config.forWire w).baseCfg.obsDim csluTopVarK = csluTopVar := rfl
    have hTc : (foldNat (min (Config.forWire w).baseCfg.obsDim csluTopChansK)
        (Array.mkEmpty (min (Config.forWire w).baseCfg.obsDim csluTopChansK)) fun acc k => acc.push k).size = csluTopChans ∧
        ArrayAll (· < csluObsIdxCap)
          (foldNat (min (Config.forWire w).baseCfg.obsDim csluTopChansK)
            (Array.mkEmpty (min (Config.forWire w).baseCfg.obsDim csluTopChansK)) fun acc k => acc.push k) := by
      unfold foldNat
      rw [hTopC]
      exact foldNatRec_bounded
        (fun k a => a.size = k ∧ ArrayAll (· < csluObsIdxCap) a) csluTopChans csluTopChans 0
        (Array.mkEmpty csluTopChans) (fun acc k => acc.push k) (by omega)
        ⟨rfl, arrayAll_empty _⟩ fun k a hk ⟨hs, hl⟩ =>
          ⟨by rw [Array.size_push, hs], arrayAll_push hl (by unfold csluTopChans at hk; unfold csluObsIdxCap; omega)⟩
    exact ⟨Array.size_replicate.trans hObs, arrayAll_replicate _ zero_finite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_finite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans (by rw [hObs]), arrayAll_replicate _ zero_finite,
      Array.size_replicate.trans (by rw [hObs]), arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans (by rw [hObs]), arrayAll_replicate _ zero_finite,
      Array.size_replicate.trans (by rw [hObs]), arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_finite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      zero_nonnegFinite, zero_nonnegFinite, zero_nonnegFinite, by change 0 < 65; omega,
      Array.size_replicate, arrayAll_replicate _ zero_finite,
      Array.size_replicate, arrayAll_replicate _ one_nonnegFinite,
      Array.size_replicate, arrayAll_replicate _ (by change 0 < 17; omega),
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      Array.size_replicate.trans hObs, arrayAll_replicate _ zero_nonnegFinite,
      hTc.1, hTc.2,
      Array.size_replicate.trans hTopV, arrayAll_replicate _ (by change 64 < 65; omega),
      by change 0 < 17; omega⟩

private theorem recForward_wf (cfg : Config) (rec : RecState) (obs : Array Binary32)
    (hMem : cfg.memUnits = csluMemUnits) :
    let r := (recForwardCosted defaultCsluOps cfg rec obs).val
    r.1.size = csluMemUnits ∧ ArrayAll Binary32.Finite r.1 ∧
    r.2.1.size = csluMemUnits ∧ ArrayAll Binary32.Finite r.2.1 ∧
    r.2.2.size = csluMemUnits ∧ ArrayAll Binary32.Finite r.2.2 := by
  unfold recForwardCosted; dsimp only
  have hUnit : ∀ i,
      let u := (recForwardUnitCosted defaultCsluOps cfg rec obs i).val
      u.1.Finite ∧ u.2.1.Finite ∧ u.2.2.Finite := by
    intro i; unfold recForwardUnitCosted; simp only [costedBind_val, CostedWith.op_val]
    have hAct : ∀ k x, (defaultCsluOps.unitAct k x).Finite := fun k x => by
      change (unitAct32 k x).Finite
      unfold unitAct32; cases k <;> exact admit32_finite _
    have hStep : ∀ h g v, (defaultCsluOps.csluStep h g v).Finite := fun h g v => by
      change (csluStep32 h g v).Finite
      unfold csluStep32; exact admit32_finite _
    exact ⟨hAct _ _, hAct _ _, hStep _ _ _⟩
  rw [← hMem]
  unfold foldNatCosted
  have h := foldNatRecCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
      t.1.size = k ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = k ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = k ∧ ArrayAll Binary32.Finite t.2.2)
    cfg.memUnits 0 (Array.mkEmpty cfg.memUnits, Array.mkEmpty cfg.memUnits, Array.mkEmpty cfg.memUnits)
    (fun (gs, vs, hs) i =>
      CostedWith.bind (recForwardUnitCosted defaultCsluOps cfg rec obs i) fun (g, v, hNew) =>
        CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNew))
    ⟨rfl, arrayAll_empty cfg.memUnits, rfl, arrayAll_empty cfg.memUnits, rfl, arrayAll_empty cfg.memUnits⟩
    fun k t ⟨s1, f1, s2, f2, s3, f3⟩ => by
      dsimp only; simp only [costedBind_val, CostedWith.op_val]
      obtain ⟨u1, u2, u3⟩ := hUnit k
      exact ⟨by rw [Array.size_push, s1], arrayAll_push f1 u1,
        by rw [Array.size_push, s2], arrayAll_push f2 u2,
        by rw [Array.size_push, s3], arrayAll_push f3 u3⟩
  simpa only [Nat.zero_add] using h

private theorem sparseUnit32_finite (k : UnitKind) (p q : Binary32) :
    (sparseUnit32 k p q).Finite := by
  unfold sparseUnit32; cases k <;> exact admit32_finite _

private theorem forwardBankCslu_wf {w : Acorn.Wire.WireInterface} (state : CsluState w)
    (obs hNext : Array Binary32) (hBank : state.cfg.baseCfg.bankSize = csluBankSize) :
    let r := (forwardBankCsluCosted defaultCsluOps state obs hNext).val
    r.1.size = csluBankSize ∧ ArrayAll Binary32.Finite r.1 ∧
    r.2.1.size = csluBankSize ∧ ArrayAll Binary32.Finite r.2.1 ∧
    r.2.2.size = csluBankSize ∧ ArrayAll Binary32.Finite r.2.2 := by
  unfold forwardBankCsluCosted; dsimp only
  have hP0 : ∀ u,
      let r := (forwardPool0UnitCosted defaultCsluOps state.cfg state.sparse obs u).val
      r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite := by
    intro u; unfold forwardPool0UnitCosted; simp only [costedBind_val, CostedWith.op_val]
    exact ⟨sparseUnit32_finite _ _ _, admitCsluOp_default_finite _, admitCsluOp_default_finite _⟩
  have hP1 : ∀ u,
      let r := (forwardPool1UnitCosted defaultCsluOps state.cfg state.sparse state.cross obs hNext u).val
      r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite := by
    intro u; unfold forwardPool1UnitCosted; simp only [costedBind_val, CostedWith.op_val]
    exact ⟨sparseUnit32_finite _ _ _, admitCsluOp_default_finite _, admitCsluOp_default_finite _⟩
  rw [← hBank]
  unfold foldNatCosted
  have h := foldNatRecCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
      t.1.size = k ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = k ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = k ∧ ArrayAll Binary32.Finite t.2.2)
    state.cfg.baseCfg.bankSize 0
    (Array.mkEmpty state.cfg.baseCfg.bankSize, Array.mkEmpty state.cfg.baseCfg.bankSize,
      Array.mkEmpty state.cfg.baseCfg.bankSize)
    (fun (fs, ps, qs) u =>
      CostedWith.bind
        (CostedWith.ite (decide (u < state.cfg.baseCfg.bankSize / 2))
          (fun _ => forwardPool0UnitCosted defaultCsluOps state.cfg state.sparse obs u)
          (fun _ => forwardPool1UnitCosted defaultCsluOps state.cfg state.sparse state.cross obs hNext u))
        fun (f, p, q) =>
          CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q))
    ⟨rfl, arrayAll_empty state.cfg.baseCfg.bankSize, rfl, arrayAll_empty state.cfg.baseCfg.bankSize,
      rfl, arrayAll_empty state.cfg.baseCfg.bankSize⟩
    fun k t ⟨s1, f1, s2, f2, s3, f3⟩ => by
      dsimp only; simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val]
      split
      · obtain ⟨u1, u2, u3⟩ := hP0 k
        exact ⟨by rw [Array.size_push, s1], arrayAll_push f1 u1,
          by rw [Array.size_push, s2], arrayAll_push f2 u2,
          by rw [Array.size_push, s3], arrayAll_push f3 u3⟩
      · obtain ⟨u1, u2, u3⟩ := hP1 k
        exact ⟨by rw [Array.size_push, s1], arrayAll_push f1 u1,
          by rw [Array.size_push, s2], arrayAll_push f2 u2,
          by rw [Array.size_push, s3], arrayAll_push f3 u3⟩
  simpa only [Nat.zero_add] using h

private theorem evalQValuesCslu_finite {w : Acorn.Wire.WireInterface} (state : CsluState w)
    (obs feats hNext : Array Binary32) :
    ArrayAll Binary32.Finite (evalQValuesCsluCosted defaultCsluOps state obs feats hNext).val := by
  unfold evalQValuesCsluCosted; dsimp only
  exact foldNatCosted_preserves' (ArrayAll Binary32.Finite) w.iface.maxActions.word.toNat _ _
    (arrayAll_empty _) fun a _ hf => by
      simp only [costedBind_val, CostedWith.op_val]
      exact arrayAll_push hf (admitCsluOp_default_finite _)

private theorem encodeObs_cslu_wf (w : Acorn.Wire.WireInterface)
    (obs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    let r := (encodeObsCosted (r2a2OpsFor defaultCsluOps (Config.forWire w))
      (Config.forWire w).baseCfg obs).val
    r.size = csluObsDim ∧ ArrayAll Binary32.Finite r := by
  have hSz := encodeObs_size (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg obs
  have hFin : ArrayAll Binary32.Finite
      (encodeObsCosted (r2a2OpsFor defaultCsluOps (Config.forWire w))
        (Config.forWire w).baseCfg obs).val := by
    unfold encodeObsCosted; simp only [costedBind_val]
    exact foldNatCosted_preserves' (ArrayAll Binary32.Finite) (Config.forWire w).baseCfg.obsDim _ _
      (arrayAll_empty _) fun a _ hf => by
        simp only [CostedWith.op_val]
        exact arrayAll_push hf (admit32_finite _)
  exact ⟨hSz, hFin⟩

private theorem selectActionRaw_rng_nonzero {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (rng : Acorn.Rng.Xoshiro256)
    (hr : rng ≠ .zero) : (selectActionRawCosted ops cfg qVals mask rng).val.2 ≠ .zero := by
  unfold selectActionRawCosted; simp only [costedBind_val, CostedWith.op_val]
  have h1 : rng.nextF64.2 ≠ .zero := Acorn.Rng.advance_nonzero 1 rng hr
  have hPick : ∀ (items : Array (Fin w.iface.maxActions.word.toNat))
      (fb : Fin w.iface.maxActions.word.toNat),
      (pickFromArray items fb rng.nextF64.2).2 ≠ .zero := fun _ _ => by
    unfold pickFromArray; dsimp only; split <;> exact Acorn.Rng.advance_nonzero 1 _ h1
  split
  · exact hPick _ _
  · exact hPick _ _

private theorem updateBlockBetas_cslu_wf (w : Acorn.Wire.WireInterface)
    (block : Block) (range : Interval32)
    (hRange : ∀ b db, range.Contains (updateBeta32 (Config.forWire w).baseCfg block b db))
    (count base n : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBSz : betas.size = n) (hBBd : ArrayAll range.Contains betas)
    (hVSz : vs.size = n) (hVNn : ArrayAll NonnegFinite vs) :
    let u := (updateBlockBetasCosted (r2a2OpsFor defaultCsluOps (Config.forWire w))
      (Config.forWire w).baseCfg block count base td xs betas hs vs).val
    u.2.1.size = n ∧ ArrayAll range.Contains u.2.1 ∧
    u.2.2.2.size = n ∧ ArrayAll NonnegFinite u.2.2.2 := by
  unfold updateBlockBetasCosted; simp only [costedBind_val, CostedWith.ite_val]
  have hP1 : let t := (Acorn.R2A2Cap.foldNatCosted count (betas, Binary32.zero, vs) fun (bArr, acc, vArr) i =>
      let idx := base + i
      let xi := getB32 xs i
      let (vNew, dB) := computeDb (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg td xi (getB32 hs idx) (getB32 vArr idx)
      let bNew := updateBetaOp (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg block (getB32 bArr idx) dB
      let term := admitOp (r2a2OpsFor defaultCsluOps (Config.forWire w)) ((stepSizeOp (r2a2OpsFor defaultCsluOps (Config.forWire w)) bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta (setB32 bArr idx bNew, admitOp (r2a2OpsFor defaultCsluOps (Config.forWire w)) (acc.add term), setB32 vArr idx vNew)).val
      t.1.size = n ∧ ArrayAll range.Contains t.1 ∧ t.2.2.size = n ∧ ArrayAll NonnegFinite t.2.2 := by
    have hRec : ∀ (rem i : Nat) (acc : Array Binary32 × Binary32 × Array Binary32)
        (f : Array Binary32 × Binary32 × Array Binary32 → Nat → CostedWith R2A2CapSite (Array Binary32 × Binary32 × Array Binary32)),
        (acc.1.size = n ∧ ArrayAll range.Contains acc.1 ∧ acc.2.2.size = n ∧ ArrayAll NonnegFinite acc.2.2) →
        (∀ a k, (a.1.size = n ∧ ArrayAll range.Contains a.1 ∧ a.2.2.size = n ∧ ArrayAll NonnegFinite a.2.2) →
          let r := (f a k).val; r.1.size = n ∧ ArrayAll range.Contains r.1 ∧ r.2.2.size = n ∧ ArrayAll NonnegFinite r.2.2) →
        let r := (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).val
        r.1.size = n ∧ ArrayAll range.Contains r.1 ∧ r.2.2.size = n ∧ ArrayAll NonnegFinite r.2.2 := by
      intro rem
      induction rem with
      | zero => intro i acc f h0 _; unfold Acorn.R2A2Cap.foldNatRecCosted; simpa only [CostedWith.op_val] using h0
      | succ r ih =>
        intro i acc f h0 hS; unfold Acorn.R2A2Cap.foldNatRecCosted
        rw [CostedWith.charge_val, costedBind_val]; exact ih (i + 1) _ f (hS acc i h0) hS
    refine hRec count 0 _ _ ⟨hBSz, hBBd, hVSz, hVNn⟩ fun a k ⟨bs, bb, vsz, vnn⟩ => by
      dsimp only; simp only [CostedWith.op_val]
      rw [computeDb_r2a2For, updateBetaOp_r2a2For]
      exact ⟨(setB32_size _ _ _).trans bs, arrayAll_setB32 bb _ (hRange _ _),
        (setB32_size _ _ _).trans vsz,
        arrayAll_setB32 vnn _ (computeDb_cslu_nonnegFinite w _ _ _ _ (getB32_nonnegFinite vnn _))⟩
  split
  · simp only [CostedWith.op_val]
    have hRec2 : ∀ (rem i : Nat) (acc : Array Binary32)
        (f : Array Binary32 → Nat → CostedWith R2A2CapSite (Array Binary32)),
        (acc.size = n ∧ ArrayAll range.Contains acc) →
        (∀ a k, (a.size = n ∧ ArrayAll range.Contains a) → (f a k).val.size = n ∧ ArrayAll range.Contains (f a k).val) →
        (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).val.size = n ∧
          ArrayAll range.Contains (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).val := by
      intro rem
      induction rem with
      | zero => intro i acc f h0 _; unfold Acorn.R2A2Cap.foldNatRecCosted; simpa only [CostedWith.op_val] using h0
      | succ r ih =>
        intro i acc f h0 hS; unfold Acorn.R2A2Cap.foldNatRecCosted
        rw [CostedWith.charge_val, costedBind_val]; exact ih (i + 1) _ f (hS acc i h0) hS
    refine (fun (hP2 : _ ∧ _) => ⟨hP2.1, hP2.2, hP1.2.2.1, hP1.2.2.2⟩)
      (hRec2 count 0 _ _ ⟨hP1.1, hP1.2.1⟩ fun a k ⟨bs, bb⟩ => by
        simp only [CostedWith.op_val]; split
        · rw [updateBetaOp_r2a2For]
          exact ⟨(setB32_size _ _ _).trans bs, arrayAll_setB32 bb _ (hRange _ _)⟩
        · exact ⟨bs, bb⟩)
  · simp only [CostedWith.op_val]; exact hP1

private theorem updateWeightSlice_cslu_wf (w : Acorn.Wire.WireInterface)
    (td effA : Binary32) (count base n : Nat) (xs ws alphas hs : Array Binary32)
    (hWSz : ws.size = n) (hWFin : ArrayAll Binary32.Finite ws)
    (hHSz : hs.size = n) (hHFin : ArrayAll Binary32.Finite hs) :
    let r := (updateWeightSliceCosted (r2a2OpsFor defaultCsluOps (Config.forWire w))
      (Config.forWire w).baseCfg.weightBound.negate (Config.forWire w).baseCfg.weightBound
      td effA count base xs ws alphas hs).val
    r.1.size = n ∧ ArrayAll Binary32.Finite r.1 ∧ r.2.size = n ∧ ArrayAll Binary32.Finite r.2 := by
  unfold updateWeightSliceCosted
  have hRec : ∀ (rem i : Nat) (acc : Array Binary32 × Array Binary32)
      (f : Array Binary32 × Array Binary32 → Nat → CostedWith R2A2CapSite (Array Binary32 × Array Binary32)),
      (acc.1.size = n ∧ ArrayAll Binary32.Finite acc.1 ∧ acc.2.size = n ∧ ArrayAll Binary32.Finite acc.2) →
      (∀ a k, (a.1.size = n ∧ ArrayAll Binary32.Finite a.1 ∧ a.2.size = n ∧ ArrayAll Binary32.Finite a.2) →
        let r := (f a k).val; r.1.size = n ∧ ArrayAll Binary32.Finite r.1 ∧ r.2.size = n ∧ ArrayAll Binary32.Finite r.2) →
      let r := (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).val
      r.1.size = n ∧ ArrayAll Binary32.Finite r.1 ∧ r.2.size = n ∧ ArrayAll Binary32.Finite r.2 := by
    intro rem
    induction rem with
    | zero => intro i acc f h0 _; unfold Acorn.R2A2Cap.foldNatRecCosted; simpa only [CostedWith.op_val] using h0
    | succ r ih =>
      intro i acc f h0 hS; unfold Acorn.R2A2Cap.foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val]; exact ih (i + 1) _ f (hS acc i h0) hS
  exact hRec count 0 (ws, hs) _ ⟨hWSz, hWFin, hHSz, hHFin⟩ fun p k ⟨wsz, wf, hsz, hf⟩ => by
    dsimp only; simp only [CostedWith.op_val]
    exact ⟨(setB32_size _ _ _).trans wsz, arrayAll_setB32 wf _ (saturate_weight_finite w _),
      (setB32_size _ _ _).trans hsz, arrayAll_setB32 hf _ (saturate_weight_finite w _)⟩

private theorem updateReadoutCslu_wf (w : Acorn.Wire.WireInterface)
    (hd : ReadoutParams) (mh : MemReadout) (pr : CsluPrevRecord w.iface.maxActions.word.toNat)
    (td : Binary32)
    (hHd : WellFormedReadout w.iface.maxActions.word.toNat hd)
    (hMh : WellFormedMemHead w.iface.maxActions.word.toNat mh) :
    let res := (updateReadoutCsluCosted defaultCsluOps (Config.forWire w) hd mh pr td).val
    WellFormedReadout w.iface.maxActions.word.toNat res.1 ∧
      WellFormedMemHead w.iface.maxActions.word.toNat res.2 := by
  unfold updateReadoutCsluCosted; simp only [costedBind_val, CostedWith.op_val]
  have hLinB := updateBlockBetas_cslu_wf w .linear r2a2CapBetaLinRange
    (updateBeta32_lin_contains w) (Config.forWire w).baseCfg.obsDim
    (pr.base.action.val * (Config.forWire w).baseCfg.obsDim)
    (w.iface.maxActions.word.toNat * r2a2CapObsDim) td pr.base.obs hd.betaLin hd.hLin hd.vLin
    hHd.betaLinSize hHd.betaLinBounded hHd.vLinSize hHd.vLinNonneg
  have hNlB := updateBlockBetas_cslu_wf w .nonlinear r2a2CapBetaNlRange
    (updateBeta32_nl_contains w) (Config.forWire w).baseCfg.bankSize
    (pr.base.action.val * (Config.forWire w).baseCfg.bankSize)
    (w.iface.maxActions.word.toNat * r2a2CapBankSize) td pr.base.feats hd.betaNl hd.hNl hd.vNl
    hHd.betaNlSize hHd.betaNlBounded hHd.vNlSize hHd.vNlNonneg
  have hMemB := updateBlockBetas_cslu_wf w .linear r2a2CapBetaLinRange
    (updateBeta32_lin_contains w) (Config.forWire w).memUnits
    (pr.base.action.val * (Config.forWire w).memUnits)
    (w.iface.maxActions.word.toNat * csluMemUnits) td pr.prevH mh.betaMem mh.hMem mh.vMem
    hMh.betaMemSize hMh.betaMemBounded hMh.vMemSize hMh.vMemNonneg
  have hLinW := fun effA alphas => updateWeightSlice_cslu_wf w td effA
    (Config.forWire w).baseCfg.obsDim (pr.base.action.val * (Config.forWire w).baseCfg.obsDim)
    (w.iface.maxActions.word.toNat * r2a2CapObsDim) pr.base.obs hd.wLin alphas hd.hLin
    hHd.wLinSize hHd.wLinFinite hHd.hLinSize hHd.hLinFinite
  have hNlW := fun effA alphas => updateWeightSlice_cslu_wf w td effA
    (Config.forWire w).baseCfg.bankSize (pr.base.action.val * (Config.forWire w).baseCfg.bankSize)
    (w.iface.maxActions.word.toNat * r2a2CapBankSize) pr.base.feats hd.wNl alphas hd.hNl
    hHd.wNlSize hHd.wNlFinite hHd.hNlSize hHd.hNlFinite
  have hMemW := fun effA alphas => updateWeightSlice_cslu_wf w td effA
    (Config.forWire w).memUnits (pr.base.action.val * (Config.forWire w).memUnits)
    (w.iface.maxActions.word.toNat * csluMemUnits) pr.prevH mh.wMem alphas mh.hMem
    hMh.wMemSize hMh.wMemFinite hMh.hMemSize hMh.hMemFinite
  have hVB : NonnegFinite
      (computeDb (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg td
        Binary32.one (getB32 hd.hBias pr.base.action.val) (getB32 hd.vBias pr.base.action.val)).1 := by
    rw [computeDb_r2a2For]
    exact computeDb_cslu_nonnegFinite w _ _ _ _ (getB32_nonnegFinite hHd.vBiasNonneg _)
  exact ⟨⟨(hLinW _ _).1, (hLinW _ _).2.1, hLinB.1, hLinB.2.1, (hLinW _ _).2.2.1, (hLinW _ _).2.2.2, hLinB.2.2.1, hLinB.2.2.2,
      (hNlW _ _).1, (hNlW _ _).2.1, hNlB.1, hNlB.2.1, (hNlW _ _).2.2.1, (hNlW _ _).2.2.2, hNlB.2.2.1, hNlB.2.2.2,
      (setB32_size _ _ _).trans hHd.wBiasSize, arrayAll_setB32 hHd.wBiasFinite _ (saturate_weight_finite w _),
      (setB32_size _ _ _).trans hHd.betaBiasSize,
      arrayAll_setB32 hHd.betaBiasBounded _ (by split <;> exact updateBeta32_bias_contains w _ _),
      (setB32_size _ _ _).trans hHd.hBiasSize, arrayAll_setB32 hHd.hBiasFinite _ (saturate_weight_finite w _),
      (setB32_size _ _ _).trans hHd.vBiasSize, arrayAll_setB32 hHd.vBiasNonneg _ hVB⟩,
    ⟨(hMemW _ _).1, (hMemW _ _).2.1, hMemB.1, hMemB.2.1, (hMemW _ _).2.2.1, (hMemW _ _).2.2.2, hMemB.2.2.1, hMemB.2.2.2⟩⟩

private theorem updateBankBackprop_wf (w : Acorn.Wire.WireInterface)
    (sp : SparseParams) (cr : CrossExtra) (oldWNl : Array Binary32)
    (pr : CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hSp : WellFormedSparse sp) (hCr : WellFormedCross cr) :
    let res := (updateBankBackpropCosted defaultCsluOps (Config.forWire w) sp cr oldWNl pr td).val
    WellFormedSparse res.1 ∧ WellFormedCross res.2 := by
  unfold updateBankBackpropCosted; dsimp only
  refine foldNatCosted_preserves'
    (fun p : SparseParams × CrossExtra => WellFormedSparse p.1 ∧ WellFormedCross p.2)
    (Config.forWire w).baseCfg.bankSize (sp, cr) _ ⟨hSp, hCr⟩ fun (curSp, curCr) u ⟨hS, hC⟩ => by
      simp only [CostedWith.ite_val]
      split
      · simp only [CostedWith.op_val]; exact ⟨hS, hC⟩
      · have hVSp : ∀ wOut pPre qPre spLr vSpOld isBilinear,
            NonnegFinite (bankUnitSteps defaultCsluOps (Config.forWire w) td wOut pPre qPre spLr vSpOld isBilinear).2.2 := by
          intro _ _ _ _ _ _; unfold bankUnitSteps; exact admitNonneg32_nonnegFinite _
        split
        · unfold updatePool1BackpropCosted; simp only [costedBind_val, CostedWith.op_val]
          refine foldNatCosted_apply
            (P := fun a => a.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite a)
            (Q := fun gw =>
              WellFormedSparse
                { curSp with
                  valW := setB32 curSp.valW _ (clampParam32 (Config.forWire w) .weight _)
                  gateB := setB32 curSp.gateB u (clampParam32 (Config.forWire w) .weight _)
                  vSp := setB32 curSp.vSp u _ } ∧
              WellFormedCross { curCr with gateWMem := gw }) _ _ _
            ⟨hC.gateWMemSize, hC.gateWMemFinite⟩
            (fun a _ ⟨sz, fn⟩ => by
              simp only [CostedWith.op_val]
              exact ⟨(setB32_size _ _ _).trans sz, arrayAll_setB32 fn _ (clampParam32_weight_finite w _)⟩)
            fun _ hGw =>
              ⟨⟨(setB32_size _ _ _).trans hS.valWSize,
                  arrayAll_setB32 hS.valWFinite _ (clampParam32_weight_finite w _),
                  hS.valBSize, hS.valBFinite, hS.gateWSize, hS.gateWFinite,
                  (setB32_size _ _ _).trans hS.gateBSize,
                  arrayAll_setB32 hS.gateBFinite _ (clampParam32_weight_finite w _),
                  (setB32_size _ _ _).trans hS.vSpSize, arrayAll_setB32 hS.vSpNonneg _ (hVSp _ _ _ _ _ _)⟩,
                ⟨hC.pool1ValIdxSize, hC.pool1ValIdxLt, hGw.1, hGw.2, hC.crossBoundSize, hC.bankResetCntSize⟩⟩
        · simp only [costedBind_val, CostedWith.op_val]
          unfold updatePool0BackpropCosted; simp only [costedBind_val, CostedWith.op_val]
          refine foldNatCosted_apply
            (P := fun p : Array Binary32 × Array Binary32 =>
              p.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.1 ∧
              p.2.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.2)
            (Q := fun p =>
              WellFormedSparse
                { curSp with
                  valW := p.1
                  valB := setB32 curSp.valB u (clampParam32 (Config.forWire w) .weight _)
                  gateW := p.2
                  gateB := setB32 curSp.gateB u (clampParam32 (Config.forWire w) .weight _)
                  vSp := setB32 curSp.vSp u _ } ∧
              WellFormedCross curCr) _ _ _
            ⟨hS.valWSize, hS.valWFinite, hS.gateWSize, hS.gateWFinite⟩
            (fun p _ ⟨s1, f1, s2, f2⟩ => by
              simp only [CostedWith.op_val]
              exact ⟨(setB32_size _ _ _).trans s1, arrayAll_setB32 f1 _ (clampParam32_weight_finite w _),
                (setB32_size _ _ _).trans s2, arrayAll_setB32 f2 _ (clampParam32_weight_finite w _)⟩)
            fun _ hW =>
              ⟨⟨hW.1, hW.2.1,
                  (setB32_size _ _ _).trans hS.valBSize, arrayAll_setB32 hS.valBFinite _ (clampParam32_weight_finite w _),
                  hW.2.2.1, hW.2.2.2,
                  (setB32_size _ _ _).trans hS.gateBSize, arrayAll_setB32 hS.gateBFinite _ (clampParam32_weight_finite w _),
                  (setB32_size _ _ _).trans hS.vSpSize, arrayAll_setB32 hS.vSpNonneg _ (hVSp _ _ _ _ _ _)⟩, hC⟩

private theorem l2ProjectMatrix_wf (rows cols n : Nat) (maxNorm : Binary32) (ws : Array Binary32)
    (hSz : ws.size = n) (hFin : ArrayAll Binary32.Finite ws) :
    let res := (l2ProjectMatrixCosted defaultCsluOps rows cols maxNorm ws).val
    res.size = n ∧ ArrayAll Binary32.Finite res := by
  unfold l2ProjectMatrixCosted l2ProjectRowCosted
  refine foldNatCosted_preserves' (fun a => a.size = n ∧ ArrayAll Binary32.Finite a) rows ws _
    ⟨hSz, hFin⟩ fun a _ ⟨sz, fn⟩ => by
      simp only [costedBind_val, CostedWith.ite_val]
      split
      · exact foldNatCosted_preserves' (fun x => x.size = n ∧ ArrayAll Binary32.Finite x) cols a _
          ⟨sz, fn⟩ fun x _ ⟨xs, xf⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans xs, arrayAll_setB32 xf _ (admitCsluOp_default_finite _)⟩
      · simp only [CostedWith.op_val]; exact ⟨sz, fn⟩

private theorem applyParamSlice_wf_cfg (cfg : Config) (k : ParamKind)
    (P : Binary32 → Prop) (hClamp : ∀ x, P (clampParam32 cfg k x))
    (sc : Binary32) (count n : Nat) (th rs : Array Binary32)
    (hSz : th.size = n) (hP : ArrayAll P th) :
    let res := (applyParamSliceCosted defaultCsluOps cfg k sc count th rs).val
    res.size = n ∧ ArrayAll P res := by
  unfold applyParamSliceCosted; dsimp only
  refine foldNatCosted_preserves' (fun a => a.size = n ∧ ArrayAll P a) count th _ ⟨hSz, hP⟩
    fun a _ ⟨sz, hp⟩ => by
      simp only [CostedWith.op_val]; split
      · exact ⟨sz, hp⟩
      · exact ⟨(setB32_size _ _ _).trans sz, arrayAll_setB32 hp _ (hClamp _)⟩

private theorem recLearnBiasVec_wf_cfg (cfg : Config) (td : Binary32)
    (jPrev es vs : Array Binary32) (dq0 : Binary64)
    (hSz : vs.size = csluMemUnits) (hNn : ArrayAll NonnegFinite vs) :
    let r := (recLearnBiasVecCosted defaultCsluOps cfg td jPrev es vs dq0).val
    r.1.size = csluMemUnits ∧ ArrayAll NonnegFinite r.1 := by
  unfold recLearnBiasVecCosted; dsimp only
  refine foldNatCosted_preserves'
    (fun t : Array Binary32 × Array Binary32 × Binary64 =>
      t.1.size = csluMemUnits ∧ ArrayAll NonnegFinite t.1) _ _ _ ⟨hSz, hNn⟩
    fun t _ ⟨s, n⟩ => by
      simp only [CostedWith.op_val]
      refine ⟨(setB32_size _ _ _).trans s, arrayAll_setB32 n _ ?_⟩
      unfold slotStepUpdate; dsimp only; split
      · exact getB32_nonnegFinite n _
      · exact admitNonneg32_nonnegFinite _

private theorem recLearnMat_wf_cfg (cfg : Config) (td : Binary32)
    (jPrev es vs : Array Binary32) (dq0 : Binary64)
    (hSz : vs.size = csluMemSlots) (hNn : ArrayAll NonnegFinite vs) :
    let r := (recLearnMatCosted defaultCsluOps cfg td jPrev es vs dq0).val
    r.1.size = csluMemSlots ∧ ArrayAll NonnegFinite r.1 := by
  unfold recLearnMatCosted; dsimp only
  refine foldNatCosted_preserves'
    (fun t : Array Binary32 × Array Binary32 × Binary64 =>
      t.1.size = csluMemSlots ∧ ArrayAll NonnegFinite t.1) _ _ _ ⟨hSz, hNn⟩
    fun t _ ⟨s, n⟩ => by
      simp only [CostedWith.op_val]
      refine ⟨(setB32_size _ _ _).trans s, arrayAll_setB32 n _ ?_⟩
      unfold slotStepUpdate; dsimp only; split
      · exact getB32_nonnegFinite n _
      · exact admitNonneg32_nonnegFinite _

private theorem recLearnCore_wf_cfg (cfg : Config) (rec : RecState)
    (jPrev : Array Binary32) (td : Binary32) (hR : WellFormedRec rec)
    (hClampBg : ∀ x, csluBgRange.Contains (clampParam32 cfg .gateBias x))
    (hClampBv : ∀ x, csluBvRange.Contains (clampParam32 cfg .valBias x))
    (hClampW : ∀ x, (clampParam32 cfg .weight x).Finite) :
    WellFormedRec (recLearnCoreCosted defaultCsluOps cfg rec jPrev td).val := by
  unfold recLearnCoreCosted
  dsimp only
  rw [costedBind_val]
  have hvBg := recLearnBiasVec_wf_cfg cfg td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64 hR.vBgSize hR.vBgNonneg
  generalize (recLearnBiasVecCosted defaultCsluOps cfg td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = rBg at hvBg ⊢
  rw [costedBind_val]
  have hvBv := recLearnBiasVec_wf_cfg cfg td jPrev rec.traces.eBv rec.traces.vBv rBg.2.2 hR.vBvSize hR.vBvNonneg
  generalize (recLearnBiasVecCosted defaultCsluOps cfg td jPrev rec.traces.eBv rec.traces.vBv rBg.2.2).val = rBv at hvBv ⊢
  rw [costedBind_val]
  have hvWg := recLearnMat_wf_cfg cfg td jPrev rec.traces.eWg rec.traces.vWg rBv.2.2 hR.vWgSize hR.vWgNonneg
  generalize (recLearnMatCosted defaultCsluOps cfg td jPrev rec.traces.eWg rec.traces.vWg rBv.2.2).val = rWg at hvWg ⊢
  rw [costedBind_val]
  have hvWv := recLearnMat_wf_cfg cfg td jPrev rec.traces.eWv rec.traces.vWv rWg.2.2 hR.vWvSize hR.vWvNonneg
  generalize (recLearnMatCosted defaultCsluOps cfg td jPrev rec.traces.eWv rec.traces.vWv rWg.2.2).val = rWv at hvWv ⊢
  generalize defaultCsluOps.capScale (admitCsluOp defaultCsluOps
    (Conversion.narrow (rWv.2.2.div (Conversion.widen (admitCsluOp defaultCsluOps td))))) cfg.etaRec = sc
  rw [costedBind_val]
  have hBg := applyParamSlice_wf_cfg cfg .gateBias csluBgRange.Contains hClampBg sc cfg.memUnits csluMemUnits rec.params.bg rBg.2.1 hR.bgSize hR.bgBounded
  generalize (applyParamSliceCosted defaultCsluOps cfg .gateBias sc cfg.memUnits rec.params.bg rBg.2.1).val = bg' at hBg ⊢
  rw [costedBind_val]
  have hBv := applyParamSlice_wf_cfg cfg .valBias csluBvRange.Contains hClampBv sc cfg.memUnits csluMemUnits rec.params.bv rBv.2.1 hR.bvSize hR.bvBounded
  generalize (applyParamSliceCosted defaultCsluOps cfg .valBias sc cfg.memUnits rec.params.bv rBv.2.1).val = bv' at hBv ⊢
  rw [costedBind_val]
  have hWg1 := applyParamSlice_wf_cfg cfg .weight Binary32.Finite hClampW sc (cfg.memUnits * cfg.sparseFanIn) csluMemSlots rec.params.wg rWg.2.1 hR.wgSize hR.wgFinite
  generalize (applyParamSliceCosted defaultCsluOps cfg .weight sc (cfg.memUnits * cfg.sparseFanIn) rec.params.wg rWg.2.1).val = wg1 at hWg1 ⊢
  rw [costedBind_val]
  have hWv1 := applyParamSlice_wf_cfg cfg .weight Binary32.Finite hClampW sc (cfg.memUnits * cfg.sparseFanIn) csluMemSlots rec.params.wv rWv.2.1 hR.wvSize hR.wvFinite
  generalize (applyParamSliceCosted defaultCsluOps cfg .weight sc (cfg.memUnits * cfg.sparseFanIn) rec.params.wv rWv.2.1).val = wv1 at hWv1 ⊢
  rw [costedBind_val]
  have hWg2 := l2ProjectMatrix_wf cfg.memUnits cfg.sparseFanIn csluMemSlots cfg.gateL2Max wg1 hWg1.1 hWg1.2
  generalize (l2ProjectMatrixCosted defaultCsluOps cfg.memUnits cfg.sparseFanIn cfg.gateL2Max wg1).val = wg2 at hWg2 ⊢
  rw [costedBind_val, CostedWith.op_val]
  have hWv2 := l2ProjectMatrix_wf cfg.memUnits cfg.sparseFanIn csluMemSlots cfg.valL2Max wv1 hWv1.1 hWv1.2
  generalize (l2ProjectMatrixCosted defaultCsluOps cfg.memUnits cfg.sparseFanIn cfg.valL2Max wv1).val = wv2 at hWv2 ⊢
  exact { hR with
    bgSize := hBg.1, bgBounded := hBg.2, bvSize := hBv.1, bvBounded := hBv.2,
    wgSize := hWg2.1, wgFinite := hWg2.2, wvSize := hWv2.1, wvFinite := hWv2.2,
    vBgSize := hvBg.1, vBgNonneg := hvBg.2, vBvSize := hvBv.1, vBvNonneg := hvBv.2,
    vWgSize := hvWg.1, vWgNonneg := hvWg.2, vWvSize := hvWv.1, vWvNonneg := hvWv.2 }

private theorem recLearn_wf (w : Acorn.Wire.WireInterface) (rec : RecState)
    (jPrev : Array Binary32) (td : Binary32) (hR : WellFormedRec rec) :
    WellFormedRec (recLearnCosted defaultCsluOps (Config.forWire w) rec jPrev td).val := by
  unfold recLearnCosted; simp only [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact hR
  · simp only [costedBind_val, CostedWith.ite_val]
    split
    · exact recLearnCore_wf_cfg (Config.forWire w) rec jPrev td hR
        (clampParam32_bg_contains w) (clampParam32_bv_contains w) (clampParam32_weight_finite w)
    · simp only [CostedWith.op_val]; exact hR

private theorem proposerUpdateLearn_wf (w : Acorn.Wire.WireInterface)
    (prop : ProposerState) (pa : Nat) (td : Binary32) (prevObs : Array Binary32)
    (hP : WellFormedProposer w.iface.maxActions.word.toNat prop) :
    WellFormedProposer w.iface.maxActions.word.toNat
      (proposerUpdateLearnCosted defaultCsluOps defaultProposerOps (Config.forWire w) prop pa td prevObs).val := by
  unfold proposerUpdateLearnCosted; simp only [costedBind_val, CostedWith.op_val]
  have hTd :
      let t := (proposerUpdateTdStats defaultCsluOps defaultProposerOps (Config.forWire w).proposer prop.tdStats pa td).2.2
      NonnegFinite t.tdEma ∧ NonnegFinite t.tdExcS2 ∧ NonnegFinite t.s1Td ∧
      t.varSeen < csluVarSeenCap ∧
      t.tdMean.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite t.tdMean ∧
      t.actDecay.size = w.iface.maxActions.word.toNat ∧ ArrayAll NonnegFinite t.actDecay ∧
      t.actSeen.size = w.iface.maxActions.word.toNat ∧ ArrayAll (· < csluActSeenCap) t.actSeen := by
    unfold proposerUpdateTdStats; dsimp only
    exact ⟨emaNonneg32Wide_nonnegFinite _ _ _ _, emaNonneg32Wide_nonnegFinite _ _ _ _,
      emaNonneg32Wide_nonnegFinite _ _ _ _, by unfold csluVarSeenCap; omega,
      (setB32_size _ _ _).trans hP.tdMeanSize, arrayAll_setB32 hP.tdMeanFinite _ (ema32Wide_default_finite _ _ _ _),
      (setB32_size _ _ _).trans hP.actDecaySize, arrayAll_setB32 hP.actDecayNonneg _ (admitNonneg32_nonnegFinite _),
      (setNat_size _ _ _).trans hP.actSeenSize,
      arrayAll_setNat hP.actSeenLt _ (by unfold csluActSeenCap; omega)⟩
  refine foldNatCosted_apply
    (P := fun q : ProposerTraces × ProposerVar =>
      q.1.z0.size = csluObsDim ∧ ArrayAll Binary32.Finite q.1.z0 ∧
      q.1.z1.size = csluObsDim ∧ ArrayAll Binary32.Finite q.1.z1 ∧
      q.1.x2Ema.size = csluObsDim ∧ ArrayAll NonnegFinite q.1.x2Ema ∧
      q.1.trM0.size = w.iface.maxActions.word.toNat * csluObsDim ∧ ArrayAll Binary32.Finite q.1.trM0 ∧
      q.1.trV0.size = w.iface.maxActions.word.toNat * csluObsDim ∧ ArrayAll NonnegFinite q.1.trV0 ∧
      q.1.trM1.size = w.iface.maxActions.word.toNat * csluObsDim ∧ ArrayAll Binary32.Finite q.1.trM1 ∧
      q.1.trV1.size = w.iface.maxActions.word.toNat * csluObsDim ∧ ArrayAll NonnegFinite q.1.trV1 ∧
      q.2.varM.size = csluObsDim ∧ ArrayAll Binary32.Finite q.2.varM ∧
      q.2.varS2.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.varS2 ∧
      q.2.varE2.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.varE2 ∧
      q.2.varS1.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.varS1 ∧
      q.2.varW2.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.varW2)
    (Q := fun q : ProposerTraces × ProposerVar =>
      WellFormedProposer w.iface.maxActions.word.toNat
        { prop with
          traces := q.1
          varStats := q.2
          tdStats := (proposerUpdateTdStats defaultCsluOps defaultProposerOps (Config.forWire w).proposer prop.tdStats pa td).2.2 })
    (Config.forWire w).baseCfg.obsDim (prop.traces, prop.varStats) _
    ⟨hP.z0Size, hP.z0Finite, hP.z1Size, hP.z1Finite, hP.x2EmaSize, hP.x2EmaNonneg,
      hP.trM0Size, hP.trM0Finite, hP.trV0Size, hP.trV0Nonneg,
      hP.trM1Size, hP.trM1Finite, hP.trV1Size, hP.trV1Nonneg,
      hP.varMSize, hP.varMFinite, hP.varS2Size, hP.varS2Nonneg,
      hP.varE2Size, hP.varE2Nonneg, hP.varS1Size, hP.varS1Nonneg, hP.varW2Size, hP.varW2Nonneg⟩
    (fun q j h => by
      simp only [CostedWith.op_val]
      unfold proposerUpdateTraceCell proposerUpdateVarCell; dsimp only
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.1 _ (ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.1 _ (emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.1 _ (ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (admitNonneg32_nonnegFinite _)⟩)
    fun _ hTV => { hP with
      z0Size := hTV.1, z0Finite := hTV.2.1, z1Size := hTV.2.2.1, z1Finite := hTV.2.2.2.1,
      x2EmaSize := hTV.2.2.2.2.1, x2EmaNonneg := hTV.2.2.2.2.2.1,
      trM0Size := hTV.2.2.2.2.2.2.1, trM0Finite := hTV.2.2.2.2.2.2.2.1,
      trV0Size := hTV.2.2.2.2.2.2.2.2.1, trV0Nonneg := hTV.2.2.2.2.2.2.2.2.2.1,
      trM1Size := hTV.2.2.2.2.2.2.2.2.2.2.1, trM1Finite := hTV.2.2.2.2.2.2.2.2.2.2.2.1,
      trV1Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.1, trV1Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varMSize := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varMFinite := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varS2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varS2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varE2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varE2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varS1Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varS1Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varW2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varW2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      tdEmaNonneg := hTd.1, tdExcS2Nonneg := hTd.2.1, s1TdNonneg := hTd.2.2.1,
      varSeenLt := hTd.2.2.2.1,
      tdMeanSize := hTd.2.2.2.2.1, tdMeanFinite := hTd.2.2.2.2.2.1,
      actDecaySize := hTd.2.2.2.2.2.2.1, actDecayNonneg := hTd.2.2.2.2.2.2.2.1,
      actSeenSize := hTd.2.2.2.2.2.2.2.2.1, actSeenLt := hTd.2.2.2.2.2.2.2.2.2 }

private theorem recAdvanceTraces_wf (w : Acorn.Wire.WireInterface) (rec : RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (hR : WellFormedRec rec)
    (hHSz : fwdHNext.size = csluMemUnits) (hHFin : ArrayAll Binary32.Finite fwdHNext) :
    WellFormedRec (recAdvanceTracesCosted defaultCsluOps (Config.forWire w) rec obs fwdG fwdV fwdHNext).val := by
  unfold recAdvanceTracesCosted; simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 =>
      q.1.size = csluMemUnits ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = csluMemUnits ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite q.2.2.1 ∧
      q.2.2.2.size = csluMemSlots ∧ ArrayAll Binary32.Finite q.2.2.2)
    (Q := fun q =>
      WellFormedRec
        { rec with
          traces := { rec.traces with eBg := q.1, eBv := q.2.1, eWg := q.2.2.1, eWv := q.2.2.2 }
          dyn := { rec.dyn with hCur := fwdHNext, hPrev := rec.dyn.hCur } })
    (Config.forWire w).memUnits (rec.traces.eBg, rec.traces.eBv, rec.traces.eWg, rec.traces.eWv) _
    ⟨hR.eBgSize, hR.eBgFinite, hR.eBvSize, hR.eBvFinite, hR.eWgSize, hR.eWgFinite, hR.eWvSize, hR.eWvFinite⟩
    (fun q i h => by
      simp only [costedBind_val, CostedWith.op_val]
      refine foldNatCosted_apply
        (P := fun p : Array Binary32 × Array Binary32 =>
          p.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite p.1 ∧
          p.2.size = csluMemSlots ∧ ArrayAll Binary32.Finite p.2)
        (Q := fun p =>
          (setB32 q.1 i _).size = csluMemUnits ∧ ArrayAll Binary32.Finite (setB32 q.1 i _) ∧
          (setB32 q.2.1 i _).size = csluMemUnits ∧ ArrayAll Binary32.Finite (setB32 q.2.1 i _) ∧
          p.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite p.1 ∧
          p.2.size = csluMemSlots ∧ ArrayAll Binary32.Finite p.2)
        (Config.forWire w).sparseFanIn (q.2.2.1, q.2.2.2) _
        ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        (fun p _ ⟨s1, f1, s2, f2⟩ => by
          simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans s1, arrayAll_setB32 f1 _ (admitCsluOp_default_finite _),
            (setB32_size _ _ _).trans s2, arrayAll_setB32 f2 _ (admitCsluOp_default_finite _)⟩)
        fun _ hU =>
          ⟨(setB32_size _ _ _).trans h.1, arrayAll_setB32 h.2.1 _ (admitCsluOp_default_finite _),
            (setB32_size _ _ _).trans h.2.2.1, arrayAll_setB32 h.2.2.2.1 _ (admitCsluOp_default_finite _),
            hU.1, hU.2.1, hU.2.2.1, hU.2.2.2⟩)
    fun _ hTr => { hR with
      eBgSize := hTr.1, eBgFinite := hTr.2.1, eBvSize := hTr.2.2.1, eBvFinite := hTr.2.2.2.1,
      eWgSize := hTr.2.2.2.2.1, eWgFinite := hTr.2.2.2.2.2.1,
      eWvSize := hTr.2.2.2.2.2.2.1, eWvFinite := hTr.2.2.2.2.2.2.2,
      hCurSize := hHSz, hCurFinite := hHFin,
      hPrevSize := hR.hCurSize, hPrevFinite := hR.hCurFinite }

private theorem proposerAdvanceTraces_wf (w : Acorn.Wire.WireInterface)
    (prop : ProposerState) (obs : Array Binary32) (gBcast : Binary32)
    (hP : WellFormedProposer w.iface.maxActions.word.toNat prop) :
    WellFormedProposer w.iface.maxActions.word.toNat
      (proposerAdvanceTracesCosted defaultCsluOps (Config.forWire w) prop obs gBcast).val := by
  unfold proposerAdvanceTracesCosted; simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 =>
      q.1.size = csluObsDim ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = csluObsDim ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.2)
    (Q := fun q =>
      WellFormedProposer w.iface.maxActions.word.toNat
        { prop with traces := { prop.traces with z0 := q.1, z1 := q.2.1, x2Ema := q.2.2 } })
    (Config.forWire w).baseCfg.obsDim (prop.traces.z0, prop.traces.z1, prop.traces.x2Ema) _
    ⟨hP.z0Size, hP.z0Finite, hP.z1Size, hP.z1Finite, hP.x2EmaSize, hP.x2EmaNonneg⟩
    (fun q _ h => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, arrayAll_setB32 h.2.1 _ (ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.1, arrayAll_setB32 h.2.2.2.1 _ (ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2 _ (emaNonneg32Wide_nonnegFinite _ _ _ _)⟩)
    fun _ hT => { hP with
      z0Size := hT.1, z0Finite := hT.2.1, z1Size := hT.2.2.1, z1Finite := hT.2.2.2.1,
      x2EmaSize := hT.2.2.2.2.1, x2EmaNonneg := hT.2.2.2.2.2 }

private theorem updateBankUtilitiesCslu_wf (w : Acorn.Wire.WireInterface)
    (wNl feats hCur : Array Binary32) (st : UnitStats) (hSt : WellFormedStats st) :
    WellFormedStats
      (updateBankUtilitiesCsluCosted (Config.forWire w) w.iface.maxActions.word.toNat
        wNl feats hCur st).val := by
  unfold updateBankUtilitiesCsluCosted; simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      q.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.2.2.1 ∧
      q.2.2.2.size = r2a2CapBankSize)
    (Q := fun q => WellFormedStats { fMean := q.1, fVar := q.2.1, rankUtil := q.2.2.1, unitAge := q.2.2.2 })
    (Config.forWire w).baseCfg.bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge) _
    ⟨hSt.fMeanSize, hSt.fMeanFinite, hSt.fVarSize, hSt.fVarFinite,
      hSt.rankUtilSize, hSt.rankUtilFinite, hSt.unitAgeSize⟩
    (fun q _ h => by
      simp only [costedBind_val, CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, arrayAll_setB32 h.2.1 _ (admit32_finite _),
        (setB32_size _ _ _).trans h.2.2.1, arrayAll_setB32 h.2.2.2.1 _ (admitNonneg32_finite _),
        (setB32_size _ _ _).trans h.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2.1 _ (admitNonneg32_finite _),
        (setNat_size _ _ _).trans h.2.2.2.2.2.2⟩)
    fun _ hU => ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩

private theorem resetPool1Unit_wf (w : Acorn.Wire.WireInterface) (u : Nat)
    (urRng : Acorn.Rng.Xoshiro256) (hd : ReadoutParams) (sp : SparseParams)
    (cr : CrossExtra) (prop : ProposerState)
    (hHd : WellFormedReadout w.iface.maxActions.word.toNat hd)
    (hSp : WellFormedSparse sp) (hCr : WellFormedCross cr)
    (hPr : WellFormedProposer w.iface.maxActions.word.toNat prop) :
    let t := (resetPool1UnitCosted defaultCsluOps (Config.forWire w)
      w.iface.maxActions.word.toNat u urRng hd sp cr prop).val
    WellFormedReadout w.iface.maxActions.word.toNat t.1 ∧
    WellFormedSparse t.2.1 ∧ WellFormedCross t.2.2 := by
  unfold resetPool1UnitCosted; simp only [costedBind_val, CostedWith.op_val]
  have hW1 : let p := (foldNatCosted w.iface.maxActions.word.toNat (hd.wNl, PortableTrig.zero64, urRng)
      fun (arr, s, r) a =>
        let (v, r1) := unifWeight defaultCsluOps defaultWnlScale r
        CostedWith.op .gtReplace
          (setB32 arr (a * (Config.forWire w).baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1)).val
      p.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite p.1 :=
    foldNatCosted_preserves'
      (fun p : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
        p.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite p.1)
      _ _ _ ⟨hHd.wNlSize, hHd.wNlFinite⟩ fun p _ ⟨sz, fn⟩ => by
        dsimp only; simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans sz, arrayAll_setB32 fn _ (unifWeight_default_finite _ _)⟩
  have hW2 : ∀ (wArr : Array Binary32) (m64 : Binary64),
      wArr.size = w.iface.maxActions.word.toNat * r2a2CapBankSize → ArrayAll Binary32.Finite wArr →
      let r := (foldNatCosted w.iface.maxActions.word.toNat wArr fun arr a =>
        let idx := a * (Config.forWire w).baseCfg.bankSize + u
        let v := admitCsluOp defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub m64))
        CostedWith.op .gtReplace (setB32 arr idx v)).val
      r.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite r := by
    intro wArr m64 sz fn
    refine foldNatCosted_preserves'
      (fun a => a.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite a)
      _ _ _ ⟨sz, fn⟩ fun a _ ⟨s, f⟩ => by
        dsimp only; simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s, arrayAll_setB32 f _ (admitCsluOp_default_finite _)⟩
  have hW := hW2 _
    ((foldNatCosted w.iface.maxActions.word.toNat (hd.wNl, PortableTrig.zero64, urRng)
      fun (arr, s, r) a =>
        let (v, r1) := unifWeight defaultCsluOps defaultWnlScale r
        CostedWith.op .gtReplace
          (setB32 arr (a * (Config.forWire w).baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1)).val.2.1.div
      (Binary64.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64)) hW1.1 hW1.2
  have hGw : ∀ rng1,
      let t := (foldNatCosted (Config.forWire w).memUnits (cr.gateWMem, rng1) fun (gw, r) i =>
        let idx := (u - (Config.forWire w).baseCfg.bankSize / 2) * (Config.forWire w).memUnits + i
        if i % 2 == 1 then
          let (v, r1) := unifWeight defaultCsluOps defaultGwScale r
          CostedWith.op .gtReplace (setB32 gw idx v, r1)
        else CostedWith.op .gtReplace (setB32 gw idx .zero, r)).val
      t.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite t.1 := by
    intro rng1
    refine foldNatCosted_preserves'
      (fun p : Array Binary32 × Acorn.Rng.Xoshiro256 =>
        p.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.1)
      _ _ _ ⟨hCr.gateWMemSize, hCr.gateWMemFinite⟩ fun p _ ⟨sz, fn⟩ => by
        dsimp only; split
        · simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans sz, arrayAll_setB32 fn _ (unifWeight_default_finite _ _)⟩
        · simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans sz, arrayAll_setB32 fn _ zero_finite⟩
  have hP1 : (if 0 < prop.scores.topVarCount then
      setNat cr.pool1ValIdx (u - (Config.forWire w).baseCfg.bankSize / 2)
        (getNat prop.scores.topVarChans ((u - (Config.forWire w).baseCfg.bankSize / 2) % min 8 prop.scores.topVarCount))
    else cr.pool1ValIdx).size = csluHalfBank ∧
    ArrayAll (· < csluVarChanCap) (if 0 < prop.scores.topVarCount then
      setNat cr.pool1ValIdx (u - (Config.forWire w).baseCfg.bankSize / 2)
        (getNat prop.scores.topVarChans ((u - (Config.forWire w).baseCfg.bankSize / 2) % min 8 prop.scores.topVarCount))
    else cr.pool1ValIdx) := by
    split
    · exact ⟨(setNat_size _ _ _).trans hCr.pool1ValIdxSize,
        arrayAll_setNat hCr.pool1ValIdxLt _ (getNat_lt (by decide) hPr.topVarChansLt _)⟩
    · exact ⟨hCr.pool1ValIdxSize, hCr.pool1ValIdxLt⟩
  exact ⟨{ hHd with wNlSize := hW.1, wNlFinite := hW.2 },
    { hSp with
      valWSize := (setB32_size _ _ _).trans hSp.valWSize,
      valWFinite := arrayAll_setB32 hSp.valWFinite _ one_finite },
    ⟨hP1.1, hP1.2, (hGw _).1, (hGw _).2, (setBool_size _ _ _).trans hCr.crossBoundSize, hCr.bankResetCntSize⟩⟩

private theorem runBankGtPool_wf (w : Acorn.Wire.WireInterface) (state : CsluState w)
    (uStart count : Nat) (accrual : Binary32) (isCross : Bool) (hWf : WellFormedState w state) :
    let r := (runBankGtPoolCosted defaultCsluOps state uStart count accrual isCross).val
    WellFormedState w r.1 ∧ r.2.1.Finite := by
  unfold runBankGtPoolCosted; dsimp only
  have hAccFin : (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((admitNonneg32 accrual).add
        (admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
      else admitNonneg32 accrual).Finite := by
    split
    · let iv : Interval32 := ⟨.zero, Binary32.one, by decide, by decide, by decide⟩
      exact (Interval32.saturate_contains iv _).1
    · exact admitNonneg32_finite _
  generalize (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((admitNonneg32 accrual).add
        (admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
      else admitNonneg32 accrual) = acc1 at hAccFin ⊢
  rw [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact ⟨hWf, hAccFin⟩
  · simp only [costedBind_val]
    cases (findBankPoolVictimCosted defaultCsluOps state.cfg w.iface.maxActions.word.toNat uStart count
      state.head.betaNl state.stats).val with
    | none => simp only [CostedWith.op_val]; exact ⟨hWf, hAccFin⟩
    | some u =>
      simp only [costedBind_val, CostedWith.ite_val, CostedWith.op_val]
      have hCfg := hWf.cfgEq
      have hHead1 : WellFormedReadout w.iface.maxActions.word.toNat
          (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg
            w.iface.maxActions.word.toNat u (getB32 state.stats.fMean u) state.head).val := by
        rw [hCfg]
        unfold replaceGtHeadCosted; simp only [costedBind_val, CostedWith.op_val]
        refine r2a2FoldNatCosted_preserves' (WellFormedReadout w.iface.maxActions.word.toNat)
          w.iface.maxActions.word.toNat 0 state.head _ hWf.headWf fun cur a hCur => by
            simp only [CostedWith.op_val]
            exact { hCur with
              wBiasSize := (setB32_size _ _ _).trans hCur.wBiasSize,
              wBiasFinite := arrayAll_setB32 hCur.wBiasFinite _ (biasTransfer32_finite w _ _ _),
              wNlSize := (setB32_size _ _ _).trans hCur.wNlSize,
              wNlFinite := arrayAll_setB32 hCur.wNlFinite _ zero_finite,
              betaNlSize := (setB32_size _ _ _).trans hCur.betaNlSize,
              betaNlBounded := arrayAll_setB32 hCur.betaNlBounded _ (updateBeta32_nl_contains w _ _),
              hNlSize := (setB32_size _ _ _).trans hCur.hNlSize,
              hNlFinite := arrayAll_setB32 hCur.hNlFinite _ zero_finite,
              vNlSize := (setB32_size _ _ _).trans hCur.vNlSize,
              vNlNonneg := arrayAll_setB32 hCur.vNlNonneg _ zero_nonnegFinite }
      have hSt' : WellFormedStats (resetGtStats u state.stats) := by
        unfold resetGtStats
        exact ⟨(setB32_size _ _ _).trans hWf.statsWf.fMeanSize, arrayAll_setB32 hWf.statsWf.fMeanFinite _ zero_finite,
          (setB32_size _ _ _).trans hWf.statsWf.fVarSize, arrayAll_setB32 hWf.statsWf.fVarFinite _ zero_finite,
          (setB32_size _ _ _).trans hWf.statsWf.rankUtilSize, arrayAll_setB32 hWf.statsWf.rankUtilFinite _ zero_finite,
          (setNat_size _ _ _).trans hWf.statsWf.unitAgeSize⟩
      have hReplaceSp : ∀ (rng0 : Acorn.Rng.Xoshiro256),
          WellFormedSparse (replaceGtSparseCosted (r2a2OpsFor defaultCsluOps state.cfg)
            state.cfg.baseCfg u state.sparse rng0).val.1 := by
        intro rng0
        unfold replaceGtSparseCosted; simp only [costedBind_val, CostedWith.op_val]
        refine r2a2FoldNatCosted_apply
          (P := fun q : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256 =>
            q.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite q.1 ∧
            q.2.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite q.2.1)
          (Q := fun q =>
            WellFormedSparse
              { state.sparse with
                valW := q.1
                valB := setB32 state.sparse.valB u .zero
                gateW := q.2.1
                gateB := setB32 state.sparse.gateB u .zero
                vSp := setB32 state.sparse.vSp u .zero })
          (state.cfg.baseCfg.fanIn / 2) _ _
          ⟨hWf.sparseWf.valWSize, hWf.sparseWf.valWFinite, hWf.sparseWf.gateWSize, hWf.sparseWf.gateWFinite⟩
          (fun q _ ⟨s1, f1, s2, f2⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans s1, arrayAll_setB32 f1 _ (admit32_finite _),
              (setB32_size _ _ _).trans s2, arrayAll_setB32 f2 _ (admit32_finite _)⟩)
          fun _ hSp =>
            ⟨hSp.1, hSp.2.1, (setB32_size _ _ _).trans hWf.sparseWf.valBSize,
              arrayAll_setB32 hWf.sparseWf.valBFinite _ zero_finite,
              hSp.2.2.1, hSp.2.2.2, (setB32_size _ _ _).trans hWf.sparseWf.gateBSize,
              arrayAll_setB32 hWf.sparseWf.gateBFinite _ zero_finite,
              (setB32_size _ _ _).trans hWf.sparseWf.vSpSize,
              arrayAll_setB32 hWf.sparseWf.vSpNonneg _ zero_nonnegFinite⟩
      cases isCross with
      | true =>
        simp only [↓reduceIte]
        have hP1 := resetPool1Unit_wf w u
          (Acorn.Rng.Xoshiro256.seed
            (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
              (getU32 state.cross.bankResetCnt u + 1).toUInt64))
          (replaceGtHeadCosted (r2a2OpsFor defaultCsluOps (Config.forWire w)) (Config.forWire w).baseCfg
            w.iface.maxActions.word.toNat u (getB32 state.stats.fMean u) state.head).val
          state.sparse state.cross state.prop (hCfg ▸ hHead1) hWf.sparseWf hWf.crossWf hWf.propWf
        rw [hCfg]
        exact ⟨{ hWf with
          cfgEq := rfl
          sparseWf := { hP1.2.1 with
            valBSize := (setB32_size _ _ _).trans hP1.2.1.valBSize,
            valBFinite := arrayAll_setB32 hP1.2.1.valBFinite _ zero_finite,
            gateBSize := (setB32_size _ _ _).trans hP1.2.1.gateBSize,
            gateBFinite := arrayAll_setB32 hP1.2.1.gateBFinite _ zero_finite,
            vSpSize := (setB32_size _ _ _).trans hP1.2.1.vSpSize,
            vSpNonneg := arrayAll_setB32 hP1.2.1.vSpNonneg _ zero_nonnegFinite }
          crossWf := { hP1.2.2 with bankResetCntSize := (setU32_size _ _ _).trans hP1.2.2.bankResetCntSize }
          headWf := hP1.1
          statsWf := hSt' }, admitNonneg32_finite _⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ hWf with
          sparseWf := { hReplaceSp _ with
            valBSize := (setB32_size _ _ _).trans (hReplaceSp _).valBSize,
            valBFinite := arrayAll_setB32 (hReplaceSp _).valBFinite _ zero_finite,
            gateBSize := (setB32_size _ _ _).trans (hReplaceSp _).gateBSize,
            gateBFinite := arrayAll_setB32 (hReplaceSp _).gateBFinite _ zero_finite,
            vSpSize := (setB32_size _ _ _).trans (hReplaceSp _).vSpSize,
            vSpNonneg := arrayAll_setB32 (hReplaceSp _).vSpNonneg _ zero_nonnegFinite }
          crossWf := { hWf.crossWf with bankResetCntSize := (setU32_size _ _ _).trans hWf.crossWf.bankResetCntSize }
          headWf := hHead1
          statsWf := hSt' }, admitNonneg32_finite _⟩

private theorem insertTopK_preserves {k : Nat} (hk : 0 < k) (topN obsDim : Nat) (isVar : Bool)
    (sz : Nat) (idxs : Array Nat) (vals : Array Binary32) (ch : Nat) (sc : Binary32)
    (hSz : idxs.size = sz) (hLt : ArrayAll (· < k) idxs) (hCh : ch < k) :
    let r := (insertTopKCosted topN obsDim isVar idxs vals ch sc).val
    r.1.size = sz ∧ ArrayAll (· < k) r.1 := by
  unfold insertTopKCosted; simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_apply
    (P := fun t : Array Nat × Array Binary32 × Nat × Binary32 =>
      t.1.size = sz ∧ ArrayAll (· < k) t.1 ∧ t.2.2.1 < k)
    (Q := fun t => t.1.size = sz ∧ ArrayAll (· < k) t.1)
    topN (idxs, vals, ch, sc) _ ⟨hSz, hLt, hCh⟩
    (fun t _ ⟨s, al, cl⟩ => by
      simp only [CostedWith.op_val]; split
      · exact ⟨(setNat_size _ _ _).trans s, arrayAll_setNat al _ cl, getNat_lt hk al _⟩
      · exact ⟨s, al, cl⟩)
    fun _ h => ⟨h.1, h.2.1⟩

private theorem computeChanVarScores_nonneg (pOps : ProposerOps) (cfg : Config)
    (td : ProposerTd) (vs : ProposerVar) (j : Nat) :
    NonnegFinite (computeChanVarScores pOps cfg td vs j).2 := by
  unfold computeChanVarScores
  by_cases h1 : td.varSeen < 64
  · rw [ite_eq_left h1]; exact zero_nonnegFinite
  · rw [ite_eq_right h1]; dsimp only
    split
    · exact admitNonneg32_nonnegFinite _
    · exact zero_nonnegFinite

private theorem proposerRefreshScores_wf_cfg (cfg : Config) (actCount : Nat)
    (wLin : Array Binary32) (prop : ProposerState)
    (hObsEq : cfg.baseCfg.obsDim = csluObsDim)
    (hP : WellFormedProposer actCount prop) :
    WellFormedProposer actCount
      (proposerRefreshScoresCosted defaultProposerOps cfg actCount wLin prop).val := by
  unfold proposerRefreshScoresCosted; dsimp only
  simp only [costedBind_val, CostedWith.op_val]
  have hRep : ∀ {α : Type} (n : Nat) (v : α), (replicateArrayCosted n v).val = Array.replicate n v := by
    intro α n v; unfold replicateArrayCosted
    simp only [costedBind_val, CostedWith.pure_val, CostedWith.replicate_val]
    rfl
  have hTopEq : min cfg.baseCfg.obsDim csluTopChansK = csluTopChans := by rw [hObsEq]; rfl
  have hVarEq : min cfg.baseCfg.obsDim csluTopVarK = csluTopVar := by rw [hObsEq]; rfl
  have hCnt : ∀ (vc : Array Nat),
      (foldNatCosted (min cfg.baseCfg.obsDim csluTopVarK) 0 fun cnt k =>
        CostedWith.op .read (if getNat vc k < cfg.baseCfg.obsDim then cnt + 1 else cnt)).val ≤ csluTopVar := by
    intro vc; rw [hVarEq]; unfold foldNatCosted
    refine foldNatRecCosted_bounded (fun k cnt => cnt ≤ k) csluTopVar csluTopVar 0 0 _
      (by omega) (by omega) fun k cnt _ hc => by
        simp only [CostedWith.op_val]; split <;> omega
  refine foldNatCosted_bounded_apply
    (P := fun _ (q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat × Array Binary32 × Array Nat × Array Binary32) =>
      q.1.size = csluObsDim ∧ ArrayAll NonnegFinite q.1 ∧
      q.2.1.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.1 ∧
      q.2.2.1.size = csluObsDim ∧ ArrayAll NonnegFinite q.2.2.1 ∧
      q.2.2.2.1.size = csluTopChans ∧ ArrayAll (· < csluObsIdxCap) q.2.2.2.1 ∧
      q.2.2.2.2.2.1.size = csluTopVar ∧ ArrayAll (· < csluVarChanCap) q.2.2.2.2.2.1)
    (Q := fun q =>
      WellFormedProposer actCount
        { prop with
          scores :=
            { chanScore := q.1, chanPeak := q.2.1, varScore := q.2.2.1,
              topChans := q.2.2.2.1, topVarChans := q.2.2.2.2.2.1,
              topVarCount := (foldNatCosted (min cfg.baseCfg.obsDim csluTopVarK) 0 fun cnt k =>
                CostedWith.op .read (if getNat q.2.2.2.2.2.1 k < cfg.baseCfg.obsDim then cnt + 1 else cnt)).val } })
    cfg.baseCfg.obsDim _ _
    ⟨hP.chanScoreSize, hP.chanScoreNonneg, hP.chanPeakSize, hP.chanPeakNonneg,
      hP.varScoreSize, hP.varScoreNonneg,
      by dsimp only; rw [hRep, hTopEq]; exact Array.size_replicate,
      by dsimp only; rw [hRep]; exact arrayAll_replicate _ (by change 0 < 64; omega),
      by dsimp only; rw [hRep, hVarEq]; exact Array.size_replicate,
      by dsimp only; rw [hRep]; exact arrayAll_replicate _ (by rw [hObsEq]; change 64 < 65; omega)⟩
    (fun j q hj h => by
      simp only [costedBind_val, CostedWith.op_val]
      have hJ64 : j < csluObsIdxCap := by rw [hObsEq] at hj; exact hj
      have hJ65 : j < csluVarChanCap := by rw [hObsEq] at hj; unfold csluObsDim csluVarChanCap at *; omega
      have hIns1 := fun sc => insertTopK_preserves (k := csluObsIdxCap) (by decide)
        (min cfg.baseCfg.obsDim csluTopChansK) cfg.baseCfg.obsDim false csluTopChans
        q.2.2.2.1 q.2.2.2.2.1 j sc h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hJ64
      have hIns2 := fun sc => insertTopK_preserves (k := csluVarChanCap) (by decide)
        (min cfg.baseCfg.obsDim csluTopVarK) cfg.baseCfg.obsDim true csluTopVar
        q.2.2.2.2.2.1 q.2.2.2.2.2.2 j sc h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 hJ65
      exact ⟨(setB32_size _ _ _).trans h.1, arrayAll_setB32 h.2.1 _ (admitNonneg32_nonnegFinite _),
        (setB32_size _ _ _).trans h.2.2.1, arrayAll_setB32 h.2.2.2.1 _ (admitNonneg32_nonnegFinite _),
        (setB32_size _ _ _).trans h.2.2.2.2.1,
        arrayAll_setB32 h.2.2.2.2.2.1 _ (computeChanVarScores_nonneg _ _ _ _ j),
        (hIns1 _).1, (hIns1 _).2, (hIns2 _).1, (hIns2 _).2⟩)
    fun q hM => { hP with
      chanScoreSize := hM.1, chanScoreNonneg := hM.2.1,
      chanPeakSize := hM.2.2.1, chanPeakNonneg := hM.2.2.2.1,
      varScoreSize := hM.2.2.2.2.1, varScoreNonneg := hM.2.2.2.2.2.1,
      topChansSize := hM.2.2.2.2.2.2.1, topChansLt := hM.2.2.2.2.2.2.2.1,
      topVarChansSize := hM.2.2.2.2.2.2.2.2.1, topVarChansLt := hM.2.2.2.2.2.2.2.2.2,
      topVarCountLt := by
        have hc := hCnt q.2.2.2.2.2.1
        dsimp only; unfold csluTopVar at hc; unfold csluTopVarCountCap; omega }

private theorem proposerRefreshScores_wf (w : Acorn.Wire.WireInterface)
    (wLin : Array Binary32) (prop : ProposerState)
    (hP : WellFormedProposer w.iface.maxActions.word.toNat prop) :
    WellFormedProposer w.iface.maxActions.word.toNat
      (proposerRefreshScoresCosted defaultProposerOps (Config.forWire w)
        w.iface.maxActions.word.toNat wLin prop).val :=
  proposerRefreshScores_wf_cfg (Config.forWire w) w.iface.maxActions.word.toNat wLin prop rfl hP

private theorem proposerTopMissing_lt (prop : ProposerState) (existing : Array Nat)
    (base count : Nat) (minScore : Binary32)
    (hTc : ArrayAll (· < csluObsIdxCap) prop.scores.topChans) :
    match (proposerTopMissingCosted prop existing base count minScore).val with
    | none => True
    | some c => c < csluObsIdxCap := by
  unfold proposerTopMissingCosted; dsimp only
  refine foldNatCosted_preserves'
    (fun o : Option Nat => match o with | none => True | some c => c < csluObsIdxCap)
    (min 16 prop.scores.topChans.size) none _ trivial fun picked? k h => by
      cases picked? with
      | some c => simp only [CostedWith.op_val]; exact h
      | none =>
        simp only [CostedWith.ite_val]
        by_cases hLt : (getB32 prop.scores.chanScore (getNat prop.scores.topChans k)).less minScore = true
        · rw [ite_eq_left hLt]; simp only [CostedWith.op_val]
        · rw [ite_eq_right hLt]; simp only [costedBind_val, CostedWith.op_val]
          by_cases hDup : (containsInSliceCosted existing base count (getNat prop.scores.topChans k)).val = true
          · rw [ite_eq_left hDup]; trivial
          · rw [ite_eq_right hDup]; exact getNat_lt (by decide) hTc k

private theorem recSlotRewireBatch_wf (cfg : Config) (stepCount : Nat)
    (rec : RecState) (prop : ProposerState)
    (hR : WellFormedRec rec) (hTc : ArrayAll (· < csluObsIdxCap) prop.scores.topChans) :
    WellFormedRec (recSlotRewireBatchCosted defaultProposerOps cfg stepCount rec prop).val := by
  unfold recSlotRewireBatchCosted; dsimp only
  refine foldNatCosted_preserves' WellFormedRec (min 4 cfg.memUnits) rec _ hR fun cur bi hC => by
    simp only [costedBind_val]
    let h := max 1 cfg.memUnits
    let u := (((stepCount / 128) * 4) % h + bi) % h
    have hCand := proposerTopMissing_lt prop cur.wiring.inIdx (u * cfg.sparseFanIn)
      cfg.sparseFanIn cfg.proposer.minProposalScore hTc
    cases hM : (proposerTopMissingCosted prop cur.wiring.inIdx (u * cfg.sparseFanIn)
        cfg.sparseFanIn cfg.proposer.minProposalScore).val with
    | none => simp only [CostedWith.op_val]; exact hC
    | some newCh =>
      rw [hM] at hCand; simp only [costedBind_val]
      cases (findRewireSlotCosted _ _ _ _ _ _).val with
      | none => simp only [CostedWith.op_val]; exact hC
      | some k =>
        simp only [CostedWith.op_val]; unfold rewireOneSlot
        exact { hC with
          wgSize := (setB32_size _ _ _).trans hC.wgSize,
          wgFinite := arrayAll_setB32 hC.wgFinite _ zero_finite,
          wvSize := (setB32_size _ _ _).trans hC.wvSize,
          wvFinite := arrayAll_setB32 hC.wvFinite _ zero_finite,
          eWgSize := (setB32_size _ _ _).trans hC.eWgSize,
          eWgFinite := arrayAll_setB32 hC.eWgFinite _ zero_finite,
          eWvSize := (setB32_size _ _ _).trans hC.eWvSize,
          eWvFinite := arrayAll_setB32 hC.eWvFinite _ zero_finite,
          vWgSize := (setB32_size _ _ _).trans hC.vWgSize,
          vWgNonneg := arrayAll_setB32 hC.vWgNonneg _ zero_nonnegFinite,
          vWvSize := (setB32_size _ _ _).trans hC.vWvSize,
          vWvNonneg := arrayAll_setB32 hC.vWvNonneg _ zero_nonnegFinite,
          inIdxSize := (setNat_size _ _ _).trans hC.inIdxSize,
          inIdxLt := arrayAll_setNat hC.inIdxLt _ hCand,
          slotUtilSize := (setB32_size _ _ _).trans hC.slotUtilSize,
          slotUtilNonneg := arrayAll_setB32 hC.slotUtilNonneg _ zero_nonnegFinite,
          slotAgeSize := (setNat_size _ _ _).trans hC.slotAgeSize }

private theorem crossBindPool1_wf (cfg : Config) (sp : SparseParams) (cr : CrossExtra)
    (rankUtil : Array Binary32) (prop : ProposerState)
    (hSp : WellFormedSparse sp) (hCr : WellFormedCross cr)
    (hTv : ArrayAll (· < csluVarChanCap) prop.scores.topVarChans) :
    let t := (crossBindPool1Costed cfg sp cr rankUtil prop).val
    WellFormedSparse t.1 ∧ WellFormedCross t.2 := by
  unfold crossBindPool1Costed; simp only [CostedWith.ite_val]
  split
  · refine foldNatCosted_preserves' (fun p => WellFormedSparse p.1 ∧ WellFormedCross p.2)
      (cfg.baseCfg.bankSize / 2) (sp, cr) _ ⟨hSp, hCr⟩ fun (cSp, cCr) pu ⟨hS, hC⟩ => by
        simp only [CostedWith.op_val]; split
        · split
          · have hC' : WellFormedCross
                { cCr with
                  pool1ValIdx := setNat cCr.pool1ValIdx pu
                    (getNat prop.scores.topVarChans (pu % min 8 prop.scores.topVarCount))
                  crossBound := setBool cCr.crossBound pu true } :=
              { hC with
                pool1ValIdxSize := (setNat_size _ _ _).trans hC.pool1ValIdxSize,
                pool1ValIdxLt := arrayAll_setNat hC.pool1ValIdxLt _ (getNat_lt (by decide) hTv _),
                crossBoundSize := (setBool_size _ _ _).trans hC.crossBoundSize }
            split
            · exact ⟨{ hS with
                valWSize := (setB32_size _ _ _).trans hS.valWSize,
                valWFinite := arrayAll_setB32 hS.valWFinite _ one_finite,
                valBSize := (setB32_size _ _ _).trans hS.valBSize,
                valBFinite := arrayAll_setB32 hS.valBFinite _ zero_finite,
                vSpSize := (setB32_size _ _ _).trans hS.vSpSize,
                vSpNonneg := arrayAll_setB32 hS.vSpNonneg _ zero_nonnegFinite }, hC'⟩
            · exact ⟨hS, hC'⟩
          · exact ⟨hS, hC⟩
        · exact ⟨hS, hC⟩
  · simp only [CostedWith.op_val]; exact ⟨hSp, hCr⟩

private theorem recSlotAndCrossGt_wf (w : Acorn.Wire.WireInterface) (state : CsluState w)
    (hWf : WellFormedState w state) :
    WellFormedState w (recSlotAndCrossGtStepCosted defaultProposerOps state).val := by
  have hCfg := hWf.cfgEq
  unfold recSlotAndCrossGtStepCosted; simp only [costedBind_val, CostedWith.ite_val]
  have hWr1 : WellFormedRec { state.mem with
      wiring := (updateSlotUtilitiesCosted state.cfg state.mem state.prop.traces.x2Ema).val } := by
    unfold updateSlotUtilitiesCosted; simp only [costedBind_val, CostedWith.op_val]
    refine foldNatCosted_apply
      (P := fun p : Array Binary32 × Array Nat =>
        p.1.size = csluMemSlots ∧ ArrayAll NonnegFinite p.1 ∧ p.2.size = csluMemSlots)
      (Q := fun p =>
        WellFormedRec
          { state.mem with wiring := { state.mem.wiring with slotUtil := p.1, slotAge := p.2 } })
      (state.cfg.memUnits * state.cfg.sparseFanIn)
      (state.mem.wiring.slotUtil, state.mem.wiring.slotAge) _
      ⟨hWf.recWf.slotUtilSize, hWf.recWf.slotUtilNonneg, hWf.recWf.slotAgeSize⟩
      (fun p _ ⟨s1, n1, s2⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s1, arrayAll_setB32 n1 _ (admitNonneg32_nonnegFinite _),
          (setNat_size _ _ _).trans s2⟩)
      fun _ hU => { hWf.recWf with slotUtilSize := hU.1, slotUtilNonneg := hU.2.1, slotAgeSize := hU.2.2 }
  split
  · simp only [CostedWith.op_val]
    have hProp1 : WellFormedProposer w.iface.maxActions.word.toNat
        (proposerRefreshScoresCosted defaultProposerOps state.cfg w.iface.maxActions.word.toNat
          state.head.wLin state.prop).val := by
      rw [hCfg]; exact proposerRefreshScores_wf w state.head.wLin state.prop hWf.propWf
    exact { hWf with
      sparseWf := by
        dsimp only; split
        · exact (crossBindPool1_wf state.cfg state.sparse state.cross state.stats.rankUtil _
            hWf.sparseWf hWf.crossWf hProp1.topVarChansLt).1
        · exact hWf.sparseWf
      crossWf := by
        dsimp only; split
        · exact (crossBindPool1_wf state.cfg state.sparse state.cross state.stats.rankUtil _
            hWf.sparseWf hWf.crossWf hProp1.topVarChansLt).2
        · exact hWf.crossWf
      recWf := by
        dsimp only; split
        · exact recSlotRewireBatch_wf state.cfg state.stepCount _ _ hWr1 hProp1.topChansLt
        · exact hWr1
      propWf := hProp1 }
  · simp only [CostedWith.op_val]; exact { hWf with recWf := hWr1 }

private theorem resetRecUnitReadout_wf (w : Acorn.Wire.WireInterface) (v : Nat)
    (hMeanV : Binary32) (urRng : Acorn.Rng.Xoshiro256)
    (wb : Array Binary32) (mh : MemReadout)
    (hWbSz : wb.size = w.iface.maxActions.word.toNat) (hWbFin : ArrayAll Binary32.Finite wb)
    (hMh : WellFormedMemHead w.iface.maxActions.word.toNat mh) :
    let t := (resetRecUnitReadoutCosted defaultCsluOps (Config.forWire w)
      w.iface.maxActions.word.toNat v hMeanV urRng wb mh).val
    t.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite t.1 ∧
    WellFormedMemHead w.iface.maxActions.word.toNat t.2 := by
  unfold resetRecUnitReadoutCosted; simp only [costedBind_val, CostedWith.ite_val]
  let p1 := (foldNatCosted w.iface.maxActions.word.toNat (wb, mh) fun (wb0, mh0) a =>
      let idx := a * (Config.forWire w).memUnits + v
      let wbNew := biasTransfer32 (Config.forWire w).baseCfg (getB32 wb0 a) hMeanV (getB32 mh0.wMem idx)
      CostedWith.op .gtReplace
        (setB32 wb0 a wbNew,
          { wMem := setB32 mh0.wMem idx .zero
            betaMem := setB32 mh0.betaMem idx (updateBeta32 (Config.forWire w).baseCfg .linear (Portable.ln (Config.forWire w).alphaInitMem) .zero)
            hMem := setB32 mh0.hMem idx .zero
            vMem := setB32 mh0.vMem idx .zero })).val
  have h1 : p1.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p1.1 ∧
      WellFormedMemHead w.iface.maxActions.word.toNat p1.2 :=
    foldNatCosted_preserves'
      (fun p : Array Binary32 × MemReadout =>
        p.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p.1 ∧
        WellFormedMemHead w.iface.maxActions.word.toNat p.2)
      w.iface.maxActions.word.toNat (wb, mh) _ ⟨hWbSz, hWbFin, hMh⟩ fun p _ ⟨ws, wf, hm⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans ws, arrayAll_setB32 wf _ (biasTransfer32_finite w _ _ _),
          ⟨(setB32_size _ _ _).trans hm.wMemSize, arrayAll_setB32 hm.wMemFinite _ zero_finite,
            (setB32_size _ _ _).trans hm.betaMemSize,
            arrayAll_setB32 hm.betaMemBounded _ (updateBeta32_lin_contains w _ _),
            (setB32_size _ _ _).trans hm.hMemSize, arrayAll_setB32 hm.hMemFinite _ zero_finite,
            (setB32_size _ _ _).trans hm.vMemSize, arrayAll_setB32 hm.vMemNonneg _ zero_nonnegFinite⟩⟩
  split
  · simp only [CostedWith.op_val]
    have h2 : let q := (foldNatCosted w.iface.maxActions.word.toNat (p1.2.wMem, PortableTrig.zero64, urRng)
        fun (arr, s, r) a =>
          let (val, r1) := unifWeight defaultCsluOps defaultWmScale r
          CostedWith.op .gtReplace (setB32 arr (a * (Config.forWire w).memUnits + v) val, s.add (Conversion.widen val), r1)).val
        q.1.size = w.iface.maxActions.word.toNat * csluMemUnits ∧ ArrayAll Binary32.Finite q.1 :=
      foldNatCosted_preserves'
        (fun q : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
          q.1.size = w.iface.maxActions.word.toNat * csluMemUnits ∧ ArrayAll Binary32.Finite q.1)
        _ _ _ ⟨h1.2.2.wMemSize, h1.2.2.wMemFinite⟩ fun q _ ⟨s, f⟩ => by
          simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans s, arrayAll_setB32 f _ (unifWeight_default_finite _ _)⟩
    refine foldNatCosted_apply
      (P := fun a => a.size = w.iface.maxActions.word.toNat * csluMemUnits ∧ ArrayAll Binary32.Finite a)
      (Q := fun a =>
        p1.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p1.1 ∧
        WellFormedMemHead w.iface.maxActions.word.toNat { p1.2 with wMem := a })
      w.iface.maxActions.word.toNat _ _ h2
      (fun a _ ⟨s, f⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s, arrayAll_setB32 f _ (admitCsluOp_default_finite _)⟩)
      fun _ h3 => ⟨h1.1, h1.2.1, { h1.2.2 with wMemSize := h3.1, wMemFinite := h3.2 }⟩
  · simp only [CostedWith.op_val]; exact h1

private theorem resetRecUnitWeights_wf (cfg : Config) (v : Nat) (rec : RecState) (rcnt : UInt32)
    (hR : WellFormedRec rec) :
    WellFormedRec (resetRecUnitWeightsCosted cfg v rec rcnt).val := by
  unfold resetRecUnitWeightsCosted; simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_apply
    (P := fun t : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 ×
        Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      t.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite t.2.2.1 ∧
      t.2.2.2.1.size = csluMemSlots ∧ ArrayAll Binary32.Finite t.2.2.2.1 ∧
      t.2.2.2.2.1.size = csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.1 ∧
      t.2.2.2.2.2.1.size = csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.2.1 ∧
      t.2.2.2.2.2.2.1.size = csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.2.2.1 ∧
      t.2.2.2.2.2.2.2.size = csluMemSlots)
    (Q := fun t =>
      WellFormedRec
        { params :=
            { bg := setB32 rec.params.bg v (initBgForUnit v)
              bv := setB32 rec.params.bv v .zero
              wg := t.1, wv := t.2.1 }
          traces :=
            { eBg := setB32 rec.traces.eBg v .zero
              eBv := setB32 rec.traces.eBv v .zero
              eWg := t.2.2.1, eWv := t.2.2.2.1
              vBg := setB32 rec.traces.vBg v .zero
              vBv := setB32 rec.traces.vBv v .zero
              vWg := t.2.2.2.2.1, vWv := t.2.2.2.2.2.1 }
          dyn :=
            { hCur := setB32 rec.dyn.hCur v .zero
              hPrev := setB32 rec.dyn.hPrev v .zero
              hMean := setB32 rec.dyn.hMean v .zero
              hVar := setB32 rec.dyn.hVar v .zero
              recUtil := setB32 rec.dyn.recUtil v .zero
              recAge := setNat rec.dyn.recAge v 0 }
          wiring :=
            { rec.wiring with
              slotUtil := t.2.2.2.2.2.2.1
              slotAge := t.2.2.2.2.2.2.2
              recResetCnt := setU32 rec.wiring.recResetCnt v rcnt } })
    cfg.sparseFanIn _ _
    ⟨hR.wgSize, hR.wgFinite, hR.wvSize, hR.wvFinite,
      hR.eWgSize, hR.eWgFinite, hR.eWvSize, hR.eWvFinite,
      hR.vWgSize, hR.vWgNonneg, hR.vWvSize, hR.vWvNonneg,
      hR.slotUtilSize, hR.slotUtilNonneg, hR.slotAgeSize⟩
    (fun t _ h => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, arrayAll_setB32 h.2.1 _ zero_finite,
        (setB32_size _ _ _).trans h.2.2.1, arrayAll_setB32 h.2.2.2.1 _ zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2.1 _ zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2.2.2.1 _ zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.1 _ zero_nonnegFinite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.1 _ zero_nonnegFinite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1, arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ zero_nonnegFinite,
        (setNat_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    fun _ hK => ⟨(setB32_size _ _ _).trans hR.bgSize, arrayAll_setB32 hR.bgBounded _ (initBgForUnit_contains v),
      (setB32_size _ _ _).trans hR.bvSize, arrayAll_setB32 hR.bvBounded _ zero_in_csluBvRange,
      hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1,
      (setB32_size _ _ _).trans hR.eBgSize, arrayAll_setB32 hR.eBgFinite _ zero_finite,
      (setB32_size _ _ _).trans hR.eBvSize, arrayAll_setB32 hR.eBvFinite _ zero_finite,
      hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.1,
      (setB32_size _ _ _).trans hR.vBgSize, arrayAll_setB32 hR.vBgNonneg _ zero_nonnegFinite,
      (setB32_size _ _ _).trans hR.vBvSize, arrayAll_setB32 hR.vBvNonneg _ zero_nonnegFinite,
      hK.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
      (setB32_size _ _ _).trans hR.hCurSize, arrayAll_setB32 hR.hCurFinite _ zero_finite,
      (setB32_size _ _ _).trans hR.hPrevSize, arrayAll_setB32 hR.hPrevFinite _ zero_finite,
      (setB32_size _ _ _).trans hR.hMeanSize, arrayAll_setB32 hR.hMeanFinite _ zero_finite,
      (setB32_size _ _ _).trans hR.hVarSize, arrayAll_setB32 hR.hVarNonneg _ zero_nonnegFinite,
      (setB32_size _ _ _).trans hR.recUtilSize, arrayAll_setB32 hR.recUtilNonneg _ zero_nonnegFinite,
      (setNat_size _ _ _).trans hR.recAgeSize,
      hR.inIdxSize, hR.inIdxLt,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (setU32_size _ _ _).trans hR.recResetCntSize⟩

private theorem reloadRecAdaptSlots_wf (cfg : Config) (v : Nat) (rec : RecState) (prop : ProposerState)
    (hR : WellFormedRec rec) (hTc : ArrayAll (· < csluObsIdxCap) prop.scores.topChans) :
    WellFormedRec (reloadRecAdaptSlotsCosted cfg v rec prop).val := by
  unfold reloadRecAdaptSlotsCosted; simp only [costedBind_val, CostedWith.op_val]
  refine foldNatCosted_apply
    (P := fun a => a.size = csluMemSlots ∧ ArrayAll (· < csluObsIdxCap) a)
    (Q := fun a => WellFormedRec { rec with wiring := { rec.wiring with inIdx := a } })
    (min cfg.sparseFanIn cfg.adaptSlots) rec.wiring.inIdx _ ⟨hR.inIdxSize, hR.inIdxLt⟩
    (fun a _ ⟨sz, lt⟩ => by
      simp only [costedBind_val]
      have hCand := proposerTopMissing_lt prop a (v * cfg.sparseFanIn)
        cfg.sparseFanIn cfg.proposer.resetMinProposalScore hTc
      cases hM : (proposerTopMissingCosted prop a (v * cfg.sparseFanIn)
          cfg.sparseFanIn cfg.proposer.resetMinProposalScore).val with
      | none => simp only [CostedWith.op_val]; exact ⟨sz, lt⟩
      | some ch =>
        rw [hM] at hCand; simp only [CostedWith.op_val]
        exact ⟨(setNat_size _ _ _).trans sz, arrayAll_setNat lt _ hCand⟩)
    fun _ hIn => { hR with inIdxSize := hIn.1, inIdxLt := hIn.2 }

private theorem recUnitGt_wf (w : Acorn.Wire.WireInterface) (state : CsluState w)
    (hWf : WellFormedState w state) :
    WellFormedState w (recUnitGtStepCosted defaultCsluOps state).val := by
  have hCfg := hWf.cfgEq
  unfold recUnitGtStepCosted; simp only [costedBind_val, CostedWith.ite_val]
  have hRec1 : WellFormedRec { state.mem with
      dyn := (updateRecUnitStatsCosted state.cfg w.iface.maxActions.word.toNat
        state.mem state.memHead.wMem state.head.wNl state.cross.gateWMem).val } := by
    unfold updateRecUnitStatsCosted; simp only [costedBind_val, CostedWith.op_val]
    refine foldNatCosted_apply
      (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
        q.1.size = csluMemUnits ∧ ArrayAll Binary32.Finite q.1 ∧
        q.2.1.size = csluMemUnits ∧ ArrayAll NonnegFinite q.2.1 ∧
        q.2.2.1.size = csluMemUnits ∧ ArrayAll NonnegFinite q.2.2.1 ∧
        q.2.2.2.size = csluMemUnits)
      (Q := fun q =>
        WellFormedRec
          { state.mem with dyn := { state.mem.dyn with hMean := q.1, hVar := q.2.1, recUtil := q.2.2.1, recAge := q.2.2.2 } })
      state.cfg.memUnits
      (state.mem.dyn.hMean, state.mem.dyn.hVar, state.mem.dyn.recUtil, state.mem.dyn.recAge) _
      ⟨hWf.recWf.hMeanSize, hWf.recWf.hMeanFinite, hWf.recWf.hVarSize, hWf.recWf.hVarNonneg,
        hWf.recWf.recUtilSize, hWf.recWf.recUtilNonneg, hWf.recWf.recAgeSize⟩
      (fun q _ h => by
        simp only [costedBind_val, CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans h.1, arrayAll_setB32 h.2.1 _ (admit32_finite _),
          (setB32_size _ _ _).trans h.2.2.1, arrayAll_setB32 h.2.2.2.1 _ (admitNonneg32_nonnegFinite _),
          (setB32_size _ _ _).trans h.2.2.2.2.1,
          arrayAll_setB32 h.2.2.2.2.2.1 _ (admitNonneg32_nonnegFinite _),
          (setNat_size _ _ _).trans h.2.2.2.2.2.2⟩)
      fun _ hD => { hWf.recWf with
        hMeanSize := hD.1, hMeanFinite := hD.2.1, hVarSize := hD.2.2.1, hVarNonneg := hD.2.2.2.1,
        recUtilSize := hD.2.2.2.2.1, recUtilNonneg := hD.2.2.2.2.2.1, recAgeSize := hD.2.2.2.2.2.2 }
  split
  · simp only [CostedWith.op_val]
    refine foldNatCosted_apply
      (P := fun q : Array Binary32 × MemReadout × RecState =>
        q.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite q.1 ∧
        WellFormedMemHead w.iface.maxActions.word.toNat q.2.1 ∧ WellFormedRec q.2.2)
      (Q := fun q =>
        WellFormedState w
          { state with head := { state.head with wBias := q.1 }, memHead := q.2.1, mem := q.2.2 })
      2 (state.head.wBias, state.memHead, { state.mem with dyn := _ }) _
      ⟨hWf.headWf.wBiasSize, hWf.headWf.wBiasFinite, hWf.memHeadWf, hRec1⟩
      (fun (wb, mh, rCur) _ ⟨hWbSz, hWbFin, hMh, hR⟩ => by
        simp only [costedBind_val]
        cases (findDeadRecVictimCosted defaultCsluOps state.cfg rCur.dyn _).val with
        | none => simp only [CostedWith.op_val]; exact ⟨hWbSz, hWbFin, hMh, hR⟩
        | some v =>
          unfold recResetUnitCosted; simp only [costedBind_val, CostedWith.op_val]
          have hRo := fun hm rng => resetRecUnitReadout_wf w v hm rng wb mh hWbSz hWbFin hMh
          have hWts := fun rc => resetRecUnitWeights_wf state.cfg v rCur rc hR
          have hRel := fun rc => reloadRecAdaptSlots_wf state.cfg v _ state.prop (hWts rc) hWf.propWf.topChansLt
          rw [hCfg]
          exact ⟨(hRo _ _).1, (hRo _ _).2.1, (hRo _ _).2.2, hCfg ▸ hRel _⟩)
      fun _ hLoop => { hWf with
        headWf := { hWf.headWf with wBiasSize := hLoop.1, wBiasFinite := hLoop.2.1 }
        memHeadWf := hLoop.2.2.1
        recWf := hLoop.2.2.2 }
  · simp only [CostedWith.op_val]; exact { hWf with recWf := hRec1 }

theorem csluStep_preserves_wellFormed (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hWf : WellFormedState w state) :
    WellFormedState w (csluStep w state percept).2 := by
  have hCfg := hWf.cfgEq
  rw [← csluStepCosted_val, csluStepCosted_eq, csluStepCostedWith_eq]
  unfold stepCoreCsluCosted stepCoreUpdateCsluCosted stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  let obs := (encodeObsCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg percept.obs).val
  let fwdRec := (recForwardCosted defaultCsluOps state.cfg state.mem obs).val
  let fwdB := (forwardBankCsluCosted defaultCsluOps state obs fwdRec.2.2).val
  let qVals := (evalQValuesCsluCosted defaultCsluOps state obs fwdB.1 fwdRec.2.2).val
  let sel := (selectActionRawCosted (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg
    qVals percept.available state.actRng).val
  let act := if percept.available.allowed[sel.1] = true then sel.1 else percept.available.firstLegal
  let qAct := getB32 qVals act.val
  have hObsWf : obs.size = csluObsDim ∧ ArrayAll Binary32.Finite obs := by
    dsimp only [obs]; rw [hCfg]; exact encodeObs_cslu_wf w percept.obs
  have hRecFwd := recForward_wf state.cfg state.mem obs (by rw [hCfg]; rfl)
  have hBankFwd := forwardBankCslu_wf state obs fwdRec.2.2 (by rw [hCfg]; rfl)
  have hQActFin : qAct.Finite := getB32_finite (evalQValuesCslu_finite state obs fwdB.1 fwdRec.2.2) act.val
  have hWf1 : WellFormedState w { state with actRng := sel.2 } :=
    { hWf with rngNonzero := selectActionRaw_rng_nonzero _ _ _ _ state.actRng hWf.rngNonzero }
  let st2 := (match state.prev with
    | none => CostedWith.pure (σ := CsluSite) { state with actRng := sel.2 }
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp
          (applyRewNorm (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg state.sigmaR
            (admitCsluOp defaultCsluOps percept.reward)))
        fun rn =>
          learnFromPrevCsluCosted defaultCsluOps defaultProposerOps
            { state with actRng := sel.2, sigmaR := rn.1 } pr rn.2 qAct).val
  have hWf2 : WellFormedState w st2 := by
    dsimp only [st2]
    cases hP : state.prev with
    | none => simp only [CostedWith.pure_val]; exact { hWf1 with prevWf := trivial }
    | some pr =>
      simp only [costedBind_val, CostedWith.op_val]
      unfold learnFromPrevCsluCosted; simp only [costedBind_val, CostedWith.op_val]
      have hSig : NonnegFinite
          (applyRewNorm (r2a2OpsFor defaultCsluOps state.cfg) state.cfg.baseCfg state.sigmaR
            (admitCsluOp defaultCsluOps percept.reward)).1 := by
        rw [hCfg, applyRewNorm_r2a2For]
        exact applyRewNorm_cslu_nonnegFinite w state.sigmaR _ hWf.sigmaRNonneg
      have hRo := fun td => updateReadoutCslu_wf w state.head state.memHead pr td hWf.headWf hWf.memHeadWf
      have hBk := fun td => updateBankBackprop_wf w state.sparse state.cross state.head.wNl pr td
        hWf.sparseWf hWf.crossWf
      have hRc := fun jPrev td => recLearn_wf w state.mem jPrev td hWf.recWf
      have hPr := fun td => proposerUpdateLearn_wf w state.prop pr.base.action.val td pr.base.obs hWf.propWf
      rw [hCfg] at hSig ⊢
      exact { hWf1 with
        cfgEq := rfl
        sigmaRNonneg := hSig
        sparseWf := (hBk _).1
        crossWf := (hBk _).2
        headWf := (hRo _).1
        memHeadWf := (hRo _).2
        recWf := hRc _ _
        propWf := hPr _
        prevWf := hP ▸ hWf.prevWf }
  let rec3 := (recAdvanceTracesCosted defaultCsluOps st2.cfg st2.mem obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
  let gBcast := (pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdRec.1).val
  have hRec3 : WellFormedRec rec3 := by
    dsimp only [rec3]; rw [hWf2.cfgEq]
    exact recAdvanceTraces_wf w st2.mem obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 hWf2.recWf
      hRecFwd.2.2.2.2.1 hRecFwd.2.2.2.2.2
  have hProp3 : WellFormedProposer w.iface.maxActions.word.toNat
      (proposerAdvanceTracesCosted defaultCsluOps st2.cfg st2.prop obs gBcast).val := by
    rw [hWf2.cfgEq]
    exact proposerAdvanceTraces_wf w st2.prop obs gBcast hWf2.propWf
  have hStats3 : WellFormedStats
      (updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl fwdB.1 rec3.dyn.hCur st2.stats).val := by
    rw [hWf2.cfgEq]
    exact updateBankUtilitiesCslu_wf w st2.head.wNl fwdB.1 rec3.dyn.hCur st2.stats hWf2.statsWf
  let st3 : CsluState w :=
    { st2 with
      mem := rec3
      prop := (proposerAdvanceTracesCosted defaultCsluOps st2.cfg st2.prop obs gBcast).val
      stats := (updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl fwdB.1 rec3.dyn.hCur st2.stats).val
      stepCount := st2.stepCount + 1 }
  have hWf3 : WellFormedState w st3 :=
    { hWf2 with recWf := hRec3, propWf := hProp3, statsWf := hStats3 }
  have hP0 := runBankGtPool_wf w st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false hWf3
  let st4 : CsluState w := { (runBankGtPoolCosted defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2)
    st3.gtAccrualP0 false).val.1 with
    gtAccrualP0 := (runBankGtPoolCosted defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2)
      st3.gtAccrualP0 false).val.2.1 }
  have hWf4 : WellFormedState w st4 := { hP0.1 with gtP0Finite := hP0.2 }
  have hP1 := runBankGtPool_wf w st4 (st3.cfg.baseCfg.bankSize / 2)
    (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true hWf4
  let st5 : CsluState w := { (runBankGtPoolCosted defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
    (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.1 with
    gtAccrualP1 := (runBankGtPoolCosted defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.2.1 }
  have hWf5 : WellFormedState w st5 := { hP1.1 with gtP1Finite := hP1.2 }
  have hWf6 := recSlotAndCrossGt_wf w st5 hWf5
  have hWf7 := recUnitGt_wf w (recSlotAndCrossGtStepCosted defaultProposerOps st5).val hWf6
  have hZeroMask : ∀ (rep? : Option Nat) (a b c : Array Binary32),
      a.size = csluBankSize ∧ ArrayAll Binary32.Finite a ∧
      b.size = csluBankSize ∧ ArrayAll Binary32.Finite b ∧
      c.size = csluBankSize ∧ ArrayAll Binary32.Finite c →
      let t := match rep? with
        | none => (a, b, c)
        | some u => (setB32 a u .zero, setB32 b u .zero, setB32 c u .zero)
      t.1.size = csluBankSize ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = csluBankSize ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = csluBankSize ∧ ArrayAll Binary32.Finite t.2.2 := by
    intro rep? a b c ⟨s1, f1, s2, f2, s3, f3⟩
    cases rep? with
    | none => exact ⟨s1, f1, s2, f2, s3, f3⟩
    | some u =>
      exact ⟨(setB32_size _ _ _).trans s1, arrayAll_setB32 f1 _ zero_finite,
        (setB32_size _ _ _).trans s2, arrayAll_setB32 f2 _ zero_finite,
        (setB32_size _ _ _).trans s3, arrayAll_setB32 f3 _ zero_finite⟩
  have hM1 := hZeroMask
    (runBankGtPoolCosted defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val.2.2
    fwdB.1 fwdB.2.1 fwdB.2.2 hBankFwd
  have hM2 := hZeroMask
    (runBankGtPoolCosted defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.2.2
    _ _ _ hM1
  exact { hWf7 with
    cfgEq := hCfg
    prevWf := ⟨hObsWf.1, hObsWf.2, hM2.1, hM2.2.1, hM2.2.2.1, hM2.2.2.2.1,
      hM2.2.2.2.2.1, hM2.2.2.2.2.2, hQActFin, hWf7.recWf.hCurSize, hWf7.recWf.hCurFinite⟩ }

end Acorn.Cslu
