module

public import AcornContracts.Portable

@[expose] public section

namespace Acorn.PortableTrig

def qNaN64 : Binary64 := ⟨0x7ff8000000000000⟩

def posInf64 : Binary64 := ⟨0x7ff0000000000000⟩

def zero64 : Binary64 := ⟨0⟩

def half64 : Binary64 := ⟨0x3fe0000000000000⟩

def negHalf64 : Binary64 := ⟨0xbfe0000000000000⟩

def one64 : Binary64 := ⟨0x3ff0000000000000⟩

def two64 : Binary64 := ⟨0x4000000000000000⟩

def quarter64 : Binary64 := ⟨0x3fd0000000000000⟩

def twenty64 : Binary64 := ⟨0x4034000000000000⟩

def forty64 : Binary64 := ⟨0x4044000000000000⟩

def expWideMin64 : Binary64 := ⟨0xc085e00000000000⟩

def expWideMax64 : Binary64 := ⟨0x4085e00000000000⟩

def trigDomainBound64 : Binary64 := ⟨0x40e0000000000000⟩

def twoOverPi : Binary64 := ⟨0x3fe45f306dc9c883⟩

def piHalfHi : Binary64 := ⟨0x3ff921fb54400000⟩

def piHalfLo : Binary64 := ⟨0x3dd0b4611a626331⟩

def sqrtSubnormalScale : Binary64 := ⟨0x4350000000000000⟩

def sqrtSubnormalUnscale : Binary64 := ⟨0x3e40000000000000⟩

def qNaN32 : Binary32 := ⟨0x7fc00000⟩

def abs64 (value : Binary64) : Binary64 := ⟨value.bits &&& 0x7fffffffffffffff⟩

def isZero64 (value : Binary64) : Bool := (value.bits &&& 0x7fffffffffffffff) == 0

def expWide64 (wide : Binary64) : Binary64 :=
  if wide.isNaN then qNaN64
  else if !wide.less expWideMax64 then posInf64
  else if !expWideMin64.less wide then zero64
  else
    let exponent := Portable.expExponent wide
    (Portable.expSeries (Portable.expRemainder wide exponent)).mul
      (Portable.powerOfTwoWord exponent)

theorem expWide64_in_range (wide : Binary64) (hNotNaN : wide.isNaN = false)
    (hHi : wide.less expWideMax64 = true) (hLo : expWideMin64.less wide = true) :
    expWide64 wide =
      let reduced := Portable.expReduce wide
      (Portable.expSeries reduced.2).mul (Portable.powerOfTwo reduced.1) := by
  unfold expWide64
  simp only [hNotNaN, hHi, hLo, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
    Portable.expReduce, Portable.expReduceWord, Portable.powerOfTwoWord_eq]

def expm1NegWide (value : Binary64) : Binary64 :=
  if value.isNaN || value.less zero64 then qNaN64
  else if isZero64 value then zero64
  else if value.less quarter64 then value.mul (Portable.expm1Series value.negate)
  else if value.less forty64 then one64.sub (expWide64 value.negate)
  else one64

def sqrtWideNormal (bits : UInt64) : Binary64 :=
  let expBiased := (bits >>> 52) &&& 0x7ff
  let mantissaExp : UInt64 := if (expBiased &&& 1) == 0 then 1024 else 1023
  let mantissa : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
  let scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
  let y0 : Binary64 := ⟨0x3ff8000000000000⟩
  let y1 := Portable.sqrtStep mantissa y0
  let y2 := Portable.sqrtStep mantissa y1
  let y3 := Portable.sqrtStep mantissa y2
  let y4 := Portable.sqrtStep mantissa y3
  let y5 := Portable.sqrtStep mantissa y4
  let y6 := Portable.sqrtStep mantissa y5
  y6.mul scale

def sqrtWide (value : Binary64) : Binary64 :=
  if value.isNaN || value.less zero64 then qNaN64
  else if isZero64 value then zero64
  else if (value.bits &&& 0x7fffffffffffffff) == 0x7ff0000000000000 then posInf64
  else if ((value.bits >>> 52) &&& 0x7ff) == 0 then
    let scaled := value.mul sqrtSubnormalScale
    (sqrtWideNormal scaled.bits).mul sqrtSubnormalUnscale
  else
    sqrtWideNormal value.bits

def lnWide64Shifted (bits : UInt64) (expShift : UInt32) : Binary64 :=
  let exponent₀ := Conversion.ofI32Word (Portable.logarithmExponent bits - expShift.toInt32)
  let mantissa₀ : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
  let centered := Portable.sqrt2.less mantissa₀
  let mantissa := if centered then mantissa₀.mul half64 else mantissa₀
  let exponent := if centered then exponent₀.add one64 else exponent₀
  let ratio := (mantissa.sub one64).div (mantissa.add one64)
  let ratioSq := ratio.mul ratio
  let polynomial := Portable.lnSeries ratioSq
  let lnMantissa := (two64.mul ratio).mul polynomial
  (exponent.mul Portable.ln2Hi).add ((exponent.mul Portable.ln2Lo).add lnMantissa)

def lnWide64Normal (bits : UInt64) : Binary64 :=
  lnWide64Shifted bits 0

def lnWide64 (value : Binary64) : Binary64 :=
  if value.isNaN || !zero64.less value then qNaN64
  else if (value.bits &&& 0x7fffffffffffffff) == 0x7ff0000000000000 then posInf64
  else if ((value.bits >>> 52) &&& 0x7ff) == 0 then
    let scaled := value.mul sqrtSubnormalScale
    lnWide64Shifted scaled.bits 54
  else
    lnWide64Normal value.bits

theorem lnWide64_normal_eq (value : Binary64)
    (hNotNaN : value.isNaN = false)
    (hPos : zero64.less value = true)
    (hNotInf : ((value.bits &&& 0x7fffffffffffffff) == 0x7ff0000000000000) = false)
    (hNormal : (((value.bits >>> 52) &&& 0x7ff) == 0) = false) :
    lnWide64 value = lnWide64Normal value.bits := by
  unfold lnWide64
  simp only [hNotNaN, hPos, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hNotInf, hNormal]

theorem ln_eq_narrow_lnWide64 (value : Binary32) (hFin : value.Finite)
    (hPos : Binary32.zero.less value = true)
    (hWNotNaN : (Conversion.widen value).isNaN = false)
    (hWPos : zero64.less (Conversion.widen value) = true)
    (hWNotInf : (((Conversion.widen value).bits &&& 0x7fffffffffffffff) == 0x7ff0000000000000) = false)
    (hWNormal : ((((Conversion.widen value).bits >>> 52) &&& 0x7ff) == 0) = false)
    (hOne : Binary64.ofUInt64 1 = one64)
    (hTwo : Binary64.ofUInt64 2 = two64) :
    Portable.ln value = Conversion.narrow (lnWide64 (Conversion.widen value)) := by
  have hNotNaN : value.isNaN = false := Binary32.finite_not_nan value hFin
  have hKeyPos : 0 < value.key := by
    rw [Binary32.less_finite .zero value (by decide) hFin] at hPos
    exact of_decide_eq_true hPos
  have hNotNeg : value.less .zero = false := by
    rw [Binary32.less_finite value .zero hFin (by decide), decide_eq_false_iff_not]
    change ¬ (value.key < 0)
    omega
  have hMagPos : 0 < value.magnitude := by
    unfold Binary32.key at hKeyPos
    split at hKeyPos <;> omega
  have hNonZero : value.magnitudeEq 0 = false := by
    rw [Binary32.magnitudeEq_exact]
    exact beq_false_of_ne (Nat.ne_of_gt hMagPos)
  have hNotInf : value.magnitudeEq 0x7f800000 = false := by
    rw [Binary32.magnitudeEq_exact]
    exact beq_false_of_ne (Nat.ne_of_lt hFin)
  rw [lnWide64_normal_eq (Conversion.widen value) hWNotNaN hWPos hWNotInf hWNormal]
  unfold Portable.ln lnWide64Normal lnWide64Shifted half64
  rw [show (0 : UInt32).toInt32 = (0 : Int32) from rfl]
  simp only [hNotNaN, hNotNeg, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNonZero, hNotInf,
    Int32.sub_zero, hOne, hTwo]

def tanhMagnitudeWide64 (absValue : Binary64) : Binary64 :=
  if !absValue.less twenty64 then one64
  else
    let e := expm1NegWide (two64.mul absValue)
    e.div (two64.sub e)

def tanhWide64 (value : Binary64) : Binary64 :=
  if value.isNaN then qNaN64
  else if isZero64 value then zero64
  else
    let mag := tanhMagnitudeWide64 (abs64 value)
    if value.less zero64 then mag.negate else mag

def sigmoidWide64 (value : Binary64) : Binary64 :=
  if value.isNaN then qNaN64
  else if !value.less forty64 then one64
  else if !forty64.negate.less value then zero64
  else if value.less zero64 then
    let e := expWide64 value
    e.div (one64.add e)
  else
    let e := expWide64 value.negate
    one64.div (one64.add e)

def trigQuadrant (wide : Binary64) : Int32 :=
  let half : Binary64 := if wide.less zero64 then negHalf64 else half64
  Conversion.toI32Word ((wide.mul twoOverPi).add half)

def trigRemainder (wide : Binary64) (quadrant : Int32) : Binary64 :=
  let scaled := Conversion.ofI32Word quadrant
  (wide.sub (scaled.mul piHalfHi)).sub (scaled.mul piHalfLo)

def cosPolyCoeffs : List Binary64 :=
  [⟨0x3d2ae7f3e733b81f⟩, ⟨0xbda93974a8c07c9d⟩, ⟨0x3e21eed8eff8d898⟩,
   ⟨0xbe927e4fb7789f5c⟩, ⟨0x3efa01a01a01a01a⟩, ⟨0xbf56c16c16c16c17⟩,
   ⟨0x3fa5555555555555⟩, ⟨0xbfe0000000000000⟩]

def sinPolyCoeffs : List Binary64 :=
  [⟨0xbd6ae7f3e733b81f⟩, ⟨0x3de6124613a86d09⟩, ⟨0xbe5ae64567f544e4⟩,
   ⟨0x3ec71de3a556c734⟩, ⟨0xbf2a01a01a01a01a⟩, ⟨0x3f81111111111111⟩,
   ⟨0xbfc5555555555555⟩]

def cosTailSeries (u : Binary64) : Binary64 :=
  let a0 := Binary64.hornerStep u zero64 ⟨0x3d2ae7f3e733b81f⟩
  let a1 := Binary64.hornerStep u a0 ⟨0xbda93974a8c07c9d⟩
  let a2 := Binary64.hornerStep u a1 ⟨0x3e21eed8eff8d898⟩
  let a3 := Binary64.hornerStep u a2 ⟨0xbe927e4fb7789f5c⟩
  let a4 := Binary64.hornerStep u a3 ⟨0x3efa01a01a01a01a⟩
  let a5 := Binary64.hornerStep u a4 ⟨0xbf56c16c16c16c17⟩
  let a6 := Binary64.hornerStep u a5 ⟨0x3fa5555555555555⟩
  Binary64.hornerStep u a6 ⟨0xbfe0000000000000⟩

theorem cosTailSeries_eq (u : Binary64) :
    cosTailSeries u = Binary64.hornerFrom u zero64 cosPolyCoeffs := by
  rfl

def sinTailSeries (u : Binary64) : Binary64 :=
  let a0 := Binary64.hornerStep u zero64 ⟨0xbd6ae7f3e733b81f⟩
  let a1 := Binary64.hornerStep u a0 ⟨0x3de6124613a86d09⟩
  let a2 := Binary64.hornerStep u a1 ⟨0xbe5ae64567f544e4⟩
  let a3 := Binary64.hornerStep u a2 ⟨0x3ec71de3a556c734⟩
  let a4 := Binary64.hornerStep u a3 ⟨0xbf2a01a01a01a01a⟩
  let a5 := Binary64.hornerStep u a4 ⟨0x3f81111111111111⟩
  Binary64.hornerStep u a5 ⟨0xbfc5555555555555⟩

theorem sinTailSeries_eq (u : Binary64) :
    sinTailSeries u = Binary64.hornerFrom u zero64 sinPolyCoeffs := by
  rfl

def cosReduced (r : Binary64) : Binary64 :=
  let u := r.mul r
  one64.add (u.mul (cosTailSeries u))

def sinReduced (r : Binary64) : Binary64 :=
  let u := r.mul r
  r.add (r.mul (u.mul (sinTailSeries u)))

def quadrantMod4 (quadrant : Int32) : UInt32 :=
  quadrant.toUInt32 &&& (3 : UInt32)

theorem quadrantMod4_exact (quadrant : Int32) :
    (quadrantMod4 quadrant).toNat = (quadrant.toInt % 4).toNat := by
  have hMod : (quadrantMod4 quadrant).toNat = quadrant.toUInt32.toNat % 4 := by
    change (quadrant.toUInt32.toNat &&& (2 ^ 2 - 1)) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [hMod]
  have hRepr := BitVec.toInt_eq_toNat_cond quadrant.toBitVec
  change quadrant.toInt = if 2 * quadrant.toUInt32.toNat < 2 ^ 32 then
    (quadrant.toUInt32.toNat : Int) else (quadrant.toUInt32.toNat : Int) - (2 ^ 32 : Nat) at hRepr
  have hLt := quadrant.toUInt32.toNat_lt
  split at hRepr <;> omega

def sincosWide (value : Binary64) : Binary64 × Binary64 :=
  if !decide value.Finite || trigDomainBound64.less (abs64 value) then
    (qNaN64, qNaN64)
  else
    let quadrant := trigQuadrant value
    let r := trigRemainder value quadrant
    let c := cosReduced r
    let s := sinReduced r
    let q := quadrantMod4 quadrant
    if q == 0 then (c, s)
    else if q == 1 then (s.negate, c)
    else if q == 2 then (c.negate, s.negate)
    else (s, c.negate)

def cosWide (value : Binary64) : Binary64 := (sincosWide value).1

def sinWide (value : Binary64) : Binary64 := (sincosWide value).2

def cos (value : Binary32) : Binary32 :=
  if !decide value.Finite then qNaN32
  else
    let res := cosWide (Conversion.widen value)
    if res.isNaN then qNaN32 else Conversion.narrow res

def sin (value : Binary32) : Binary32 :=
  if !decide value.Finite then qNaN32
  else
    let res := sinWide (Conversion.widen value)
    if res.isNaN then qNaN32 else Conversion.narrow res

end Acorn.PortableTrig
