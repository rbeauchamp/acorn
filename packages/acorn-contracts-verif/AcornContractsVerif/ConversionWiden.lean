module

public import AcornContracts.Conversion
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2

public section

namespace Acorn.Conversion

theorem wordLog2_exact (word : UInt64) : word.log2.toNat = word.toNat.log2 := by rfl

theorem widenSubnormalFraction_def (fraction : UInt64) :
    widenSubnormalFraction fraction =
      (fraction - ((1 : UInt64) <<< fraction.toNat.log2.toUInt64)) <<<
        (52 - fraction.toNat.log2).toUInt64 := by
  have leading : fraction.log2 = fraction.toNat.log2.toUInt64 := by
    apply UInt64.toNat.inj
    rw [wordLog2_exact]
    symm
    exact UInt64.toNat_ofNat_of_lt' (by rw [← wordLog2_exact]; exact UInt64.toNat_lt _)
  have shift : (if fraction.log2 ≤ 52 then 52 - fraction.log2 else 0) =
      (52 - fraction.toNat.log2).toUInt64 := by
    apply UInt64.toNat.inj
    have fit : 52 - fraction.toNat.log2 < 2^64 := by omega
    rw [show (52 - fraction.toNat.log2).toUInt64.toNat = 52 - fraction.toNat.log2 from
      UInt64.toNat_ofNat_of_lt' fit]
    split
    · rename_i small
      rw [UInt64.toNat_sub_of_le _ _ small, wordLog2_exact]
      rfl
    · rename_i large
      have h : ¬ fraction.log2.toNat ≤ 52 := large
      rw [wordLog2_exact] at h
      change 0 = 52 - fraction.toNat.log2
      omega
  dsimp only [widenSubnormalFraction]
  rw [shift, leading]

theorem widenSubnormalExponent_eq (fraction : UInt64) :
    widenSubnormalExponent fraction = (fraction.toNat.log2 + 874).toUInt64 := by
  apply UInt64.toNat.inj
  simp only [widenSubnormalExponent, UInt64.toNat_add, wordLog2_exact]
  rfl

theorem widenSubnormalFraction_exact (fraction : UInt64) (positive : 0 < fraction.toNat) (width : fraction.toNat < 2 ^ 23) :
    (widenSubnormalFraction fraction).toNat =
      (fraction.toNat - 2 ^ fraction.toNat.log2) * 2 ^ (52 - fraction.toNat.log2) := by
  have hn : fraction.toNat ≠ 0 := by omega
  have hl : fraction.toNat.log2 < 23 := (Nat.log2_lt hn).mpr width
  have hlead : 2 ^ fraction.toNat.log2 ≤ fraction.toNat := (Nat.log2_eq_iff hn).mp rfl |>.1
  have hpow : 2 ^ fraction.toNat.log2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hone : (((1 : UInt64) <<< fraction.toNat.log2.toUInt64)).toNat = 2 ^ fraction.toNat.log2 := by
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    have hfit : fraction.toNat.log2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (show fraction.toNat.log2 < 64 by omega)]
    simpa using Nat.mod_eq_of_lt hpow
  have hs : fraction.toNat.log2 ≤ 52 := by omega
  have hproduct : 2 ^ fraction.toNat.log2 * 2 ^ (52 - fraction.toNat.log2) = 2 ^ 52 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hs]
  have hsmall : fraction.toNat - 2 ^ fraction.toNat.log2 < 2 ^ fraction.toNat.log2 := by
    have hnupper := (Nat.log2_eq_iff hn).mp rfl |>.2
    rw [Nat.pow_succ] at hnupper
    omega
  have hshift : (fraction.toNat - 2 ^ fraction.toNat.log2) * 2 ^ (52 - fraction.toNat.log2) < 2 ^ 52 := by
    have hm := Nat.mul_lt_mul_of_pos_right hsmall (Nat.two_pow_pos (52 - fraction.toNat.log2))
    rwa [hproduct] at hm
  have hle : ((1 : UInt64) <<< fraction.toNat.log2.toUInt64) ≤ fraction := by
    change (((1 : UInt64) <<< fraction.toNat.log2.toUInt64)).toNat ≤ fraction.toNat
    rwa [hone]
  simp only [widenSubnormalFraction_def, UInt64.toNat_shiftLeft, UInt64.toNat_sub_of_le _ _ hle,
    hone, Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show 52 - fraction.toNat.log2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 52 - fraction.toNat.log2 < 64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem widenSubnormalFraction_value (fraction : UInt64)
    (positive : 0 < fraction.toNat) (width : fraction.toNat < 2 ^ 23) :
    2 ^ 52 + (widenSubnormalFraction fraction).toNat =
      fraction.toNat * 2 ^ (52 - fraction.toNat.log2) := by
  have hn : fraction.toNat ≠ 0 := by omega
  have hl : fraction.toNat.log2 < 23 := (Nat.log2_lt hn).mpr width
  have hlead : 2 ^ fraction.toNat.log2 ≤ fraction.toNat := (Nat.log2_eq_iff hn).mp rfl |>.1
  have hproduct : 2 ^ fraction.toNat.log2 * 2 ^ (52 - fraction.toNat.log2) = 2 ^ 52 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (show fraction.toNat.log2 ≤ 52 by omega)]
  have hscaled := Nat.mul_le_mul_right (2 ^ (52 - fraction.toNat.log2)) hlead
  rw [hproduct] at hscaled
  rw [widenSubnormalFraction_exact fraction positive width, Nat.sub_mul, hproduct]
  omega

theorem widenSubnormalFraction_bound (fraction : UInt64)
    (positive : 0 < fraction.toNat) (width : fraction.toNat < 2 ^ 23) :
    (widenSubnormalFraction fraction).toNat < 2 ^ 52 := by
  have hn : fraction.toNat ≠ 0 := by omega
  have hl : fraction.toNat.log2 < 23 := (Nat.log2_lt hn).mpr width
  have hsmall : fraction.toNat - 2 ^ fraction.toNat.log2 < 2 ^ fraction.toNat.log2 := by
    have hupper := (Nat.log2_eq_iff hn).mp rfl |>.2
    rw [Nat.pow_succ] at hupper
    omega
  have hproduct : 2 ^ fraction.toNat.log2 * 2 ^ (52 - fraction.toNat.log2) = 2 ^ 52 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (show fraction.toNat.log2 ≤ 52 by omega)]
  rw [widenSubnormalFraction_exact fraction positive width]
  have hm := Nat.mul_lt_mul_of_pos_right hsmall (Nat.two_pow_pos (52 - fraction.toNat.log2))
  rwa [hproduct] at hm

theorem widen_def (x : Binary32) : widen x =
  let b := x.bits
  let sign := widenSign b
  let e : UInt32 := (b >>> 23) &&& 0xFF
  let f : UInt64 := (b &&& 0x7FFFFF).toUInt64
  if e == 0xFF then
    if f == 0 then Binary64.mk (sign ||| ((0x7FF : UInt64) <<< 52))
    else widenNaN x
  else if e == 0 then
    if f == 0 then Binary64.mk sign
    else
      let L := f.toNat.log2
      let e64 : UInt64 := (L + 874).toUInt64
      let frac64 := widenSubnormalFraction f
      Binary64.mk (sign ||| ((e64 <<< 52) ||| frac64))
  else
    Binary64.mk (sign ||| (((e.toUInt64 + 896) <<< 52) ||| widenFraction f)) := by
  unfold widen
  simp only [widenSubnormalExponent_eq]

theorem widen_magnitude_exact (value : Binary32) (finite : value.Finite) :
    magnitudeUnits64 (widen value) = magnitudeUnits32 value := by
  let e : UInt32 := (value.bits >>> 23) &&& 0xff
  let f : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hfields : value.magnitude = e.toNat * 2 ^ 23 + f.toNat := fields32_decomposition value
  have hwidth : f.toNat < 2 ^ 23 := (fields32_bounds value).2
  have hewidth : e.toNat < 255 := by
    change value.magnitude < 0x7f800000 at finite
    omega
  have hsource : magnitudeUnits32 value =
      if e.toNat = 0 then f.toNat * 2 ^ 925
      else (2 ^ 23 + f.toNat) * 2 ^ (e.toNat + 924) := fields32_units value
  have hexcept : (e == 0xff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  rw [hsource]
  simp only [widen_def]
  change magnitudeUnits64 (if e == 0xff then _ else if e == 0 then _ else _) = _
  rw [hexcept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change magnitudeUnits64 (if e == 0 then
    if f == 0 then ⟨widenSign value.bits⟩ else
      ⟨widenSign value.bits ||| (((f.toNat.log2 + 874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64 + 896) <<< 52) ||| widenFraction f)⟩) = _
  by_cases ezero : e = 0
  · simp only [ezero, BEq.rfl, ↓reduceIte, UInt32.toNat_zero]
    by_cases fzero : f = 0
    · simp only [fzero, BEq.rfl, ↓reduceIte, UInt64.toNat_zero, Nat.zero_mul]
      have hm := widenSign_magnitude value.bits 0 (by decide)
      simp only [UInt64.or_zero, UInt64.toNat_zero] at hm
      simp only [magnitudeUnits64, hm, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
    · have hfpositive : 0 < f.toNat := by
        have : f.toNat ≠ 0 := by intro h; exact fzero (UInt64.toNat.inj h)
        omega
      have hfb : (f == 0) = false := by simpa using fzero
      simp only [hfb, Bool.false_eq_true, ↓reduceIte]
      have hl : f.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr hwidth
      have hecast : (f.toNat.log2 + 874).toUInt64.toNat = f.toNat.log2 + 874 := by
        change (f.toNat.log2 + 874) % (2 ^ 64) = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [wideFields_units value.bits _ _ (by rw [hecast]; omega)
        (by rw [hecast]; omega) (widenSubnormalFraction_bound f hfpositive hwidth), hecast,
        widenSubnormalFraction_value f hfpositive hwidth, Nat.mul_assoc, ← Nat.pow_add]
      rw [show 52 - f.toNat.log2 + (f.toNat.log2 + 874 - 1) = 925 by omega]
  · have heb : (e == 0) = false := by simpa using ezero
    have henat : e.toNat ≠ 0 := by intro h; exact ezero (UInt32.toNat.inj h)
    simp only [heb, Bool.false_eq_true, ↓reduceIte, henat]
    have hecast : (e.toUInt64 + 896).toNat = e.toNat + 896 := by
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      change (e.toNat + 896) % (2 ^ 64) = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [wideFields_units value.bits _ _ (by rw [hecast]; omega)
      (by rw [hecast]; omega) (widenFraction_exact f hwidth).2, hecast,
      (widenFraction_exact f hwidth).1]
    have hfactor : 2 ^ 52 + f.toNat * 2 ^ 29 = (2 ^ 23 + f.toNat) * 2 ^ 29 := by
      rw [Nat.add_mul]
    rw [hfactor, Nat.mul_assoc, ← Nat.pow_add]
    rw [show 29 + (e.toNat + 896 - 1) = e.toNat + 924 by omega]

theorem widen_finite (value : Binary32) (finite : value.Finite) : (widen value).Finite := by
  let e : UInt32 := (value.bits >>> 23) &&& 0xff
  let f : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hfields : value.magnitude = e.toNat * 2 ^ 23 + f.toNat := fields32_decomposition value
  have hwidth : f.toNat < 2 ^ 23 := (fields32_bounds value).2
  have hewidth : e.toNat < 255 := by
    change value.magnitude < 0x7f800000 at finite
    omega
  have hexcept : (e == 0xff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  simp only [widen_def]
  change Binary64.Finite (if e == 0xff then _ else if e == 0 then _ else _)
  rw [hexcept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (if e == 0 then
    if f == 0 then Binary64.mk (widenSign value.bits) else
      ⟨widenSign value.bits ||| (((f.toNat.log2 + 874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64 + 896) <<< 52) ||| widenFraction f)⟩).Finite
  split
  · split
    · have hm := widenSign_magnitude value.bits 0 (by decide)
      simp only [UInt64.or_zero, UInt64.toNat_zero] at hm
      change (Binary64.mk (widenSign value.bits)).magnitude < _
      rw [hm]
      decide
    · rename_i hfzero
      have hfpositive : 0 < f.toNat := by
        have hfneq : f ≠ 0 := by simpa using hfzero
        have : f.toNat ≠ 0 := by intro h; exact hfneq (UInt64.toNat.inj h)
        omega
      have hl : f.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr hwidth
      have hecast : (f.toNat.log2 + 874).toUInt64.toNat = f.toNat.log2 + 874 := by
        change (f.toNat.log2 + 874) % (2 ^ 64) = _
        exact Nat.mod_eq_of_lt (by omega)
      exact wideFields_finite value.bits _ _ (by rw [hecast]; omega)
        (widenSubnormalFraction_bound f hfpositive hwidth)
  · have hecast : (e.toUInt64 + 896).toNat = e.toNat + 896 := by
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      change (e.toNat + 896) % (2 ^ 64) = _
      exact Nat.mod_eq_of_lt (by omega)
    exact wideFields_finite value.bits _ _ (by rw [hecast]; omega) (widenFraction_exact f hwidth).2

theorem widen_sign (value : Binary32) (finite : value.Finite) : (widen value).bits.toNat / 2 ^ 63 = value.bits.toNat / 2 ^ 31 := by
  let e : UInt32 := (value.bits >>> 23) &&& 0xff
  let f : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hfields : value.magnitude = e.toNat * 2 ^ 23 + f.toNat := fields32_decomposition value
  have hwidth : f.toNat < 2 ^ 23 := (fields32_bounds value).2
  have hewidth : e.toNat < 255 := by
    change value.magnitude < 0x7f800000 at finite
    omega
  have hexcept : (e == 0xff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  simp only [widen_def]
  change (if e == 0xff then _ else if e == 0 then _ else _ : Binary64).bits.toNat / 2 ^ 63 = _
  rw [hexcept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (if e == 0 then
    if f == 0 then Binary64.mk (widenSign value.bits) else
      ⟨widenSign value.bits ||| (((f.toNat.log2 + 874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64 + 896) <<< 52) ||| widenFraction f)⟩).bits.toNat / 2 ^ 63 = _
  split
  · split
    · change (widenSign value.bits).toNat / 2 ^ 63 = _
      rw [widenSign_exact, Nat.mul_div_cancel _ (Nat.two_pow_pos 63)]
    · rename_i hfzero
      have hfpositive : 0 < f.toNat := by
        have hfneq : f ≠ 0 := by simpa using hfzero
        have : f.toNat ≠ 0 := by intro h; exact hfneq (UInt64.toNat.inj h)
        omega
      have hl : f.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr hwidth
      have hecast : (f.toNat.log2 + 874).toUInt64.toNat = f.toNat.log2 + 874 := by
        change (f.toNat.log2 + 874) % (2 ^ 64) = _
        exact Nat.mod_eq_of_lt (by omega)
      exact wideFields_sign value.bits _ _ (by rw [hecast]; omega)
        (widenSubnormalFraction_bound f hfpositive hwidth)
  · have hecast : (e.toUInt64 + 896).toNat = e.toNat + 896 := by
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      change (e.toNat + 896) % (2 ^ 64) = _
      exact Nat.mod_eq_of_lt (by omega)
    exact wideFields_sign value.bits _ _ (by rw [hecast]; omega) (widenFraction_exact f hwidth).2

theorem widen_magnitude_unit (value : Binary32) (bound : value.magnitude ≤ 0x3f800000) :
    (widen value).magnitude ≤ 0x3ff0000000000000 := by
  let e : UInt32 := (value.bits >>> 23) &&& 0xff
  let f : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hfields : value.magnitude = e.toNat * 2 ^ 23 + f.toNat := fields32_decomposition value
  have hwidth : f.toNat < 2 ^ 23 := (fields32_bounds value).2
  have hewidth : e.toNat ≤ 127 := by omega
  have hexcept : (e == 0xff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  simp only [widen_def]
  change Binary64.magnitude (if e == 0xff then _ else if e == 0 then _ else _) ≤ _
  rw [hexcept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (if e == 0 then
    if f == 0 then Binary64.mk (widenSign value.bits) else
      ⟨widenSign value.bits ||| (((f.toNat.log2 + 874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64 + 896) <<< 52) ||| widenFraction f)⟩).magnitude ≤ _
  split
  · split
    · have hm := widenSign_magnitude value.bits 0 (by decide)
      simp only [UInt64.or_zero, UInt64.toNat_zero] at hm
      rw [hm]
      omega
    · rename_i hfzero
      have hfpositive : 0 < f.toNat := by
        have hfneq : f ≠ 0 := by simpa using hfzero
        have : f.toNat ≠ 0 := by intro h; exact hfneq (UInt64.toNat.inj h)
        omega
      have hl : f.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr hwidth
      have hecast : (f.toNat.log2 + 874).toUInt64.toNat = f.toNat.log2 + 874 := by
        change (f.toNat.log2 + 874) % (2 ^ 64) = _
        exact Nat.mod_eq_of_lt (by omega)
      have hf := widenSubnormalFraction_bound f hfpositive hwidth
      have hw := wideFields_exact (f.toNat.log2 + 874).toUInt64
        (widenSubnormalFraction f) (by rw [hecast]; omega) hf
      rw [hecast] at hw
      rw [widenSign_magnitude _ _ (by rw [hw]; omega), hw]
      omega
  · have hecast : (e.toUInt64 + 896).toNat = e.toNat + 896 := by
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      change (e.toNat + 896) % (2 ^ 64) = _
      exact Nat.mod_eq_of_lt (by omega)
    have hf := widenFraction_exact f hwidth
    have hw := wideFields_exact (e.toUInt64 + 896) (widenFraction f) (by rw [hecast]; omega) hf.2
    rw [hecast, hf.1] at hw
    rw [widenSign_magnitude _ _ (by rw [hw]; omega), hw]
    omega

theorem widen_word_unit (value : Binary32) (bound : value.bits.toNat ≤ 0x3f800000) :
    (widen value).bits.toNat ≤ 0x3ff0000000000000 := by
  have hm : value.magnitude = value.bits.toNat := by
    change value.bits.toNat &&& (2^31-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hb := widen_magnitude_unit value (by omega)
  have hs := widen_sign value (by change value.magnitude < 0x7f800000; omega)
  change (widen value).bits.toNat &&& (2^63-1) ≤ _ at hb
  rw [Nat.and_two_pow_sub_one_eq_mod] at hb
  omega

theorem narrow_widen_magnitude (value : Binary32) (finite : value.Finite) :
    (narrow (widen value)).magnitude = value.magnitude := by
  let e : UInt32 := (value.bits >>> 23) &&& 0xff
  let f : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hfields : value.magnitude = e.toNat * 2^23+f.toNat := fields32_decomposition value
  have hwidth : f.toNat < 2^23 := (fields32_bounds value).2
  have hewidth : e.toNat < 255 := by change value.magnitude < 0x7f800000 at finite; omega
  have hexcept : (e == 0xff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  simp only [widen_def]
  change (narrow (if e == 0xff then _ else if e == 0 then _ else _)).magnitude = _
  rw [hexcept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (narrow (if e == 0 then
    if f == 0 then Binary64.mk (widenSign value.bits) else
      ⟨widenSign value.bits ||| (((f.toNat.log2+874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64+896) <<< 52) ||| widenFraction f)⟩)).magnitude = _
  by_cases ez : e = 0
  · rw [ez]
    simp only [BEq.rfl, ↓reduceIte]
    have hm : value.magnitude = f.toNat := by rw [ez] at hfields; simpa using hfields
    rw [hm]
    by_cases fz : f = 0
    · rw [fz]
      simp only [BEq.rfl, ↓reduceIte, UInt64.toNat_zero]
      have fields := wideFields_extract value.bits 0 0 (by decide) (by decide)
      simp only [UInt64.zero_shiftLeft, UInt64.or_zero] at fields
      rw [narrow_magnitude_cases _ (by rw [fields.1]; decide), fields.1]
      change (subnormalFraction (widenSign value.bits) 0).toNat = 0
      rw [(subnormalFraction_exact _ 0 (by decide)).1]
      have hs : subnormalSignificand (widenSign value.bits) = 0 := by
        rw [subnormalSignificand, fields.1]
        simp only [BEq.rfl, ↓reduceIte]
        exact fields.2
      rw [hs]
      have hx := Rounding.nearestEven_le_input 0 (2^subnormalShift 0) (Nat.two_pow_pos _)
      change Rounding.nearestEven 0 _ = 0
      omega
    · have hfpos : 0 < f.toNat := by
        have : f.toNat ≠ 0 := by intro h; exact fz (UInt64.toNat.inj h)
        omega
      have ffalse : (f == 0) = false := by simpa using fz
      rw [ffalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hl : f.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr hwidth
      have hecast : (f.toNat.log2+874).toUInt64.toNat = f.toNat.log2+874 := by
        change (f.toNat.log2+874) % (2^64) = _
        exact Nat.mod_eq_of_lt (by omega)
      have hf := widenSubnormalFraction_bound f hfpos hwidth
      have fields := wideFields_extract value.bits (f.toNat.log2+874).toUInt64 (widenSubnormalFraction f)
        (by rw [hecast]; omega) hf
      have sigs := wideFields_significand value.bits (f.toNat.log2+874).toUInt64 (widenSubnormalFraction f)
        (by rw [hecast]; omega) (by rw [hecast]; omega) hf
      rw [narrow_magnitude_cases _ (by rw [fields.1, hecast]; omega), fields.1, hecast,
        ite_eq_right (show ¬897 ≤ f.toNat.log2+874 by omega)]
      apply subnormalFraction_aligned _ _ _ (by omega)
      rw [sigs.2, widenSubnormalFraction_value f hfpos hwidth]
      have hs : subnormalShift (f.toNat.log2+874) = 52-f.toNat.log2 := by
        unfold subnormalShift
        rw [ite_eq_right (by omega)]
        omega
      rw [hs]
  · have efalse : (e == 0) = false := by simpa using ez
    rw [efalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hepos : 0 < e.toNat := by
      have : e.toNat ≠ 0 := by intro h; exact ez (UInt32.toNat.inj h)
      omega
    have hecast : (e.toUInt64+896).toNat = e.toNat+896 := by
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      change (e.toNat+896) % (2^64) = _
      exact Nat.mod_eq_of_lt (by omega)
    have hf := widenFraction_exact f hwidth
    have fields := wideFields_extract value.bits (e.toUInt64+896) (widenFraction f) (by rw [hecast]; omega) hf.2
    have sigs := wideFields_significand value.bits (e.toUInt64+896) (widenFraction f)
      (by rw [hecast]; omega) (by rw [hecast]; omega) hf.2
    rw [narrow_magnitude_cases _ (by rw [fields.1, hecast]; omega), fields.1,
      ite_eq_left (show 897 ≤ (e.toUInt64+896).toNat by rw [hecast]; omega)]
    rw [normalMagnitude_aligned _ _ f.toNat (by rw [hecast]; omega) (by rw [hecast]; omega) hwidth
      (by rw [sigs.1, hf.1]; rw [Nat.add_mul])]
    rw [hecast]
    omega

theorem narrow_widen_finite (value : Binary32) (finite : value.Finite) : narrow (widen value) = value := by
  have hm := narrow_widen_magnitude value finite
  have hs := narrow_sign (widen value) (widen_finite value finite)
  rw [widen_sign value finite] at hs
  change (narrow (widen value)).bits.toNat &&& (2^31-1) = value.bits.toNat &&& (2^31-1) at hm
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at hm
  have hw : (narrow (widen value)).bits.toNat = value.bits.toNat := by omega
  have heq := UInt32.toNat.inj hw
  exact congrArg Binary32.mk heq

theorem narrow_widen_nonNaN (value : Binary32) (notNan : value.isNaN = false) :
    narrow (widen value) = value := by
  by_cases finite : value.Finite
  · exact narrow_widen_finite value finite
  · have hm : value.magnitude = 0x7f800000 := by
      simp only [Binary32.isNaN_eq_magnitude, decide_eq_false_iff_not] at notNan
      unfold Binary32.Finite at finite
      omega
    have hw := value.bits.toNat_lt
    change value.bits.toNat &&& (2^31-1) = 0x7f800000 at hm
    rw [Nat.and_two_pow_sub_one_eq_mod] at hm
    have hc : value.bits.toNat = 0x7f800000 ∨ value.bits.toNat = 0xff800000 := by omega
    rcases hc with h | h
    · have he : value = ⟨0x7f800000⟩ := congrArg Binary32.mk (UInt32.toNat.inj h)
      rw [he]
      rfl
    · have he : value = ⟨0xff800000⟩ := congrArg Binary32.mk (UInt32.toNat.inj h)
      rw [he]
      rfl

theorem widen_normal_or_zero (value : Binary32) (finite : value.Finite) :
    (widen value).magnitude = 0 ∨ 2^52 ≤ (widen value).magnitude := by
  let e : UInt32 := (value.bits >>> 23) &&& 0xff
  let f : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hfields : value.magnitude = e.toNat * 2^23+f.toNat := fields32_decomposition value
  have hwidth : f.toNat < 2^23 := (fields32_bounds value).2
  have hewidth : e.toNat < 255 := by change value.magnitude < 0x7f800000 at finite; omega
  have hexcept : (e == 0xff) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    rw [heq] at hewidth
    contradiction
  simp only [widen_def]
  change Binary64.magnitude (if e == 0xff then _ else if e == 0 then _ else _) = 0 ∨ _
  change Binary64.magnitude (if e == 0xff then _ else if e == 0 then _ else _) = 0 ∨
    2^52 ≤ Binary64.magnitude (if e == 0xff then _ else if e == 0 then _ else _)
  rw [hexcept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (if e == 0 then
    if f == 0 then Binary64.mk (widenSign value.bits) else
      ⟨widenSign value.bits ||| (((f.toNat.log2+874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64+896) <<< 52) ||| widenFraction f)⟩).magnitude = 0 ∨ 2^52 ≤ (if e == 0 then
    if f == 0 then Binary64.mk (widenSign value.bits) else
      ⟨widenSign value.bits ||| (((f.toNat.log2+874).toUInt64 <<< 52) ||| widenSubnormalFraction f)⟩
    else ⟨widenSign value.bits ||| (((e.toUInt64+896) <<< 52) ||| widenFraction f)⟩).magnitude
  by_cases ez : e = 0
  · rw [ez]
    simp only [BEq.rfl, ↓reduceIte]
    by_cases fz : f = 0
    · rw [fz]
      simp only [BEq.rfl, ↓reduceIte]
      left
      have hm := widenSign_magnitude value.bits 0 (by decide)
      simpa only [UInt64.or_zero, UInt64.toNat_zero] using hm
    · have hfpos : 0 < f.toNat := by
        have : f.toNat ≠ 0 := by intro h; exact fz (UInt64.toNat.inj h)
        omega
      have ffalse : (f == 0) = false := by simpa using fz
      rw [ffalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      right
      have hl : f.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr hwidth
      have hecast : (f.toNat.log2+874).toUInt64.toNat = f.toNat.log2+874 := by
        change (f.toNat.log2+874) % (2^64) = _
        exact Nat.mod_eq_of_lt (by omega)
      have hf := widenSubnormalFraction_bound f hfpos hwidth
      have hw := wideFields_exact (f.toNat.log2+874).toUInt64 (widenSubnormalFraction f) (by rw [hecast]; omega) hf
      rw [hecast] at hw
      rw [widenSign_magnitude _ _ (by rw [hw]; omega), hw]
      omega
  · have efalse : (e == 0) = false := by simpa using ez
    rw [efalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    right
    have hecast : (e.toUInt64+896).toNat = e.toNat+896 := by
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt64.toNat_ofNat]
      change (e.toNat+896) % (2^64) = _
      exact Nat.mod_eq_of_lt (by omega)
    have hf := widenFraction_exact f hwidth
    have hw := wideFields_exact (e.toUInt64+896) (widenFraction f) (by rw [hecast]; omega) hf.2
    rw [hecast] at hw
    rw [widenSign_magnitude _ _ (by rw [hw]; omega), hw]
    omega

end Acorn.Conversion
