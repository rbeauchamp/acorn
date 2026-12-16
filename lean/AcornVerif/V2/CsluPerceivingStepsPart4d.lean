module

public import AcornVerif.V2.CsluPerceivingRepPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open AcornVerif.V2.CsluPerceiving

theorem perc_t2_wv_even_k1 (rSignV w0 w1 g0 c td2 e2 p1 v1 p2 stp2 v2 : ℚ)
    (hRs : |rSignV| = 1) (hW0 : |w0| ≤ 885 / 10000) (hW01 : |w0 + w1| ≤ 1 / 100000)
    (hG0Lo : 7 / 1000 ≤ g0) (hG0Hi : g0 ≤ 1 / 2) (hCLo : 76 / 100 ≤ c) (hCHi : c ≤ 77 / 100)
    (hT2Lo : 994 / 1000 ≤ rSignV * td2) (hT2Hi : rSignV * td2 ≤ 1001 / 1000)
    (hE2 : |e2 - (-(g0 * g0 * c))| ≤ 5 / 100000)
    (hP1A : let gp1 := rSignV * w0 * (g0 * c)
      (|gp1| + 1 / 10000) * |p1 - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) + 2 / 10000000)
    (hV1E : |v1 - abs (rSignV * w0 * (g0 * c))| ≤ 3 / 100000)
    (hP2E : |p2 - (p1 + stp2)| ≤ 1 / 100000)
    (hV2Dec : 1 / 1000000 ≤ v1 → (97 / 100) * v1 ≤ v2)
    (hV20 : 0 ≤ v2)
    (hStpA : |stp2 - (1 / 20) * (td2 * w1 * e2) / (v2 + 1 / 10000)| ≤ 4 / 10000) :
    0 ≤ rSignV * w0 * p2 + 1 / 100000 ∧
    (2 / 10000 ≤ |w0| * g0 → 265 / 10000 * |w0| ≤ rSignV * w0 * p2) := by
  dsimp only at hP1A
  set rw0 : ℚ := rSignV * w0
  set t2 : ℚ := rSignV * td2
  set gp1 : ℚ := rw0 * (g0 * c)
  set A : ℚ := |w0| * g0 * c
  have hG0Pos : 0 < g0 := by linarith only [hG0Lo]
  have hCPos : 0 < c := by linarith only [hCLo]
  have hAbsRw0 : |rw0| = |w0| := by dsimp only [rw0]; rw [abs_mul, hRs, one_mul]
  have hAGp1 : |gp1| = A := by
    dsimp only [gp1, rw0, A]
    rw [abs_mul, abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos, abs_of_pos hCPos]; ring
  have hANN : 0 ≤ A := mul_nonneg (mul_nonneg (abs_nonneg w0) hG0Pos.le) hCPos.le
  have hD1 : 0 < A + 1 / 10000 := by linarith only [hANN]
  have hD2 : 0 < v2 + 1 / 10000 := by linarith only [hV20]
  have hTd2Abs : |td2| ≤ 101 / 100 := by
    have h1 : |t2| = |td2| := by dsimp only [t2]; rw [abs_mul, hRs, one_mul]
    rw [← h1, abs_le]; constructor <;> linarith only [hT2Lo, hT2Hi]
  have hSqR : rSignV * rSignV = 1 := by
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hRs with h | h <;> rw [h] <;> norm_num
  have hGp2Tgt : td2 * (-w0) * (-(g0 * g0 * c)) = (t2 * g0) * gp1 := by
    dsimp only [t2, gp1, rw0]
    have h : (rSignV * td2 * g0) * (rSignV * w0 * (g0 * c)) =
        (rSignV * rSignV) * (td2 * w0 * (g0 * g0 * c)) := by ring
    rw [h, hSqR]; ring
  have hE2B : |e2| ≤ 2 / 10 := by
    have h1 := abs_le.mp hE2
    have hG2 : g0 * g0 * c ≤ 193 / 1000 := by nlinarith only [hG0Lo, hG0Hi, hCLo, hCHi]
    have hG20 : 0 ≤ g0 * g0 * c := by nlinarith only [hG0Lo, hCLo]
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hG2, hG20]
  have hGp2Err : |td2 * w1 * e2 - (t2 * g0) * gp1| ≤ 202 / 100000000 + (505 / 10000000) * |w0| := by
    rw [← hGp2Tgt]
    have hEq : td2 * w1 * e2 - td2 * (-w0) * (-(g0 * g0 * c)) =
        td2 * ((w0 + w1) * e2 + (-w0) * (e2 - (-(g0 * g0 * c)))) := by ring
    rw [hEq, abs_mul]
    have hTri := abs_add_le ((w0 + w1) * e2) ((-w0) * (e2 - (-(g0 * g0 * c))))
    rw [abs_mul, abs_mul, abs_neg] at hTri
    have hA1 := mul_le_mul hW01 hE2B (abs_nonneg e2) (by norm_num)
    have hA2 := mul_le_mul_of_nonneg_left hE2 (abs_nonneg w0)
    have hIn : |(w0 + w1) * e2 + -w0 * (e2 - -(g0 * g0 * c))| ≤
        2 / 1000000 + |w0| * (5 / 100000) := by linarith only [hTri, hA1, hA2]
    have hM := mul_le_mul hTd2Abs hIn (abs_nonneg _) (by norm_num)
    linarith only [hM]
  have hP1Lo : (1 / 20) * |w0| * A / (A + 1 / 10000) - (92 / 100000) * |w0| -
      (2 / 10000000) * |w0| / (A + 1 / 10000) ≤ rw0 * p1 := by
    rw [hAGp1] at hP1A
    have hDiv : |p1 - (1 / 20) * gp1 / (A + 1 / 10000)| ≤
        92 / 100000 + (2 / 10000000) / (A + 1 / 10000) := by
      have hEq : (A + 1 / 10000) * (92 / 100000 + (2 / 10000000) / (A + 1 / 10000)) =
          (92 / 100000) * (A + 1 / 10000) + 2 / 10000000 := by field_simp [hD1.ne']
      nlinarith only [hP1A, hEq, hD1]
    have hM := mul_le_mul_of_nonneg_left hDiv (abs_nonneg w0)
    rw [← hAbsRw0, ← abs_mul] at hM
    have h1 := (abs_le.mp hM).1
    have hRwGp : rw0 * ((1 / 20) * gp1 / (A + 1 / 10000)) =
        (1 / 20) * |w0| * A / (A + 1 / 10000) := by
      have hSq : rw0 * rw0 = |w0| * |w0| := by rw [← hAbsRw0, abs_mul_abs_self]
      dsimp only [gp1, A]
      have : rw0 * ((1 / 20) * (rw0 * (g0 * c)) / (|w0| * g0 * c + 1 / 10000)) =
          (1 / 20) * (rw0 * rw0) * (g0 * c) / (|w0| * g0 * c + 1 / 10000) := by ring
      rw [this, hSq]; ring
    rw [mul_sub, hRwGp] at h1
    have hId : |w0| * (92 / 100000 + (2 / 10000000) / (A + 1 / 10000)) =
        (92 / 100000) * |w0| + (2 / 10000000) * |w0| / (A + 1 / 10000) := by ring
    rw [hAbsRw0, hId] at h1
    linarith only [h1]
  have hStpLo : -((1 / 20) * |w0| * (202 / 100000000 + (505 / 10000000) * |w0|) /
      (v2 + 1 / 10000)) - (4 / 10000) * |w0| ≤ rw0 * stp2 := by
    have hM := mul_le_mul_of_nonneg_left hStpA (abs_nonneg w0)
    rw [← hAbsRw0, ← abs_mul] at hM
    have h1 := (abs_le.mp hM).1
    rw [hAbsRw0] at h1
    have hPos : 0 ≤ rw0 * ((t2 * g0) * gp1) := by
      have hSq : 0 ≤ rw0 * rw0 := mul_self_nonneg rw0
      dsimp only [gp1]
      have hEq : rw0 * ((t2 * g0) * (rw0 * (g0 * c))) = (t2 * g0 * g0 * c) * (rw0 * rw0) := by ring
      have hC0 : 0 ≤ t2 * g0 * g0 * c :=
        mul_nonneg (mul_nonneg (by nlinarith only [hT2Lo, hG0Lo]) hG0Pos.le) hCPos.le
      rw [hEq]; exact mul_nonneg hC0 hSq
    have hErrTerm : -(|w0| * (202 / 100000000 + (505 / 10000000) * |w0|)) ≤
        rw0 * (td2 * w1 * e2) := by
      have hD := mul_le_mul_of_nonneg_left hGp2Err (abs_nonneg w0)
      rw [← hAbsRw0, ← abs_mul] at hD
      have h1' := (abs_le.mp hD).1; rw [hAbsRw0] at h1'
      linarith only [h1', hPos, show rw0 * (td2 * w1 * e2 - t2 * g0 * gp1) =
        rw0 * (td2 * w1 * e2) - rw0 * (t2 * g0 * gp1) by ring]
    have hDiv : -((1 / 20) * |w0| * (202 / 100000000 + (505 / 10000000) * |w0|) /
        (v2 + 1 / 10000)) ≤ rw0 * ((1 / 20) * (td2 * w1 * e2) / (v2 + 1 / 10000)) := by
      rw [show rw0 * ((1 / 20) * (td2 * w1 * e2) / (v2 + 1 / 10000)) =
        (1 / 20) * (rw0 * (td2 * w1 * e2)) / (v2 + 1 / 10000) by ring,
        ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [hErrTerm]) hD2.le
    linarith only [h1, hDiv, show rw0 * (stp2 - (1 / 20) * (td2 * w1 * e2) / (v2 + 1 / 10000)) =
      rw0 * stp2 - rw0 * ((1 / 20) * (td2 * w1 * e2) / (v2 + 1 / 10000)) by ring]
  have hP2Diff : -((1 / 100000) * |w0|) ≤ rw0 * p2 - (rw0 * p1 + rw0 * stp2) := by
    have hM := mul_le_mul_of_nonneg_left hP2E (abs_nonneg w0)
    rw [← hAbsRw0, ← abs_mul] at hM
    have h1 := (abs_le.mp hM).1; rw [hAbsRw0] at h1
    linarith only [h1, show rw0 * (p2 - (p1 + stp2)) = rw0 * p2 - (rw0 * p1 + rw0 * stp2) by ring]
  have hD2Half : (1 / 2) * (A + 1 / 10000) ≤ v2 + 1 / 10000 := by
    by_cases hA1 : A ≤ 1 / 10000
    · linarith only [hA1, hV20]
    · push Not at hA1
      rw [hAGp1] at hV1E
      have hV1Lo : A - 3 / 100000 ≤ v1 := by linarith only [(abs_le.mp hV1E).1]
      have hV2G := hV2Dec (by linarith only [hV1Lo, hA1])
      linarith only [hV2G, hV1Lo, hA1]
  constructor
  · have hErrNum : 202 / 100000000 + (505 / 10000000) * |w0| ≤ 65 / 10000000 := by
      linarith only [hW0]
    have hStpBound : -((65 / 100000000) * |w0| / (A + 1 / 10000)) - (4 / 10000) * |w0| ≤
        rw0 * stp2 := by
      have hN1 : (1 / 20) * |w0| * (202 / 100000000 + (505 / 10000000) * |w0|) ≤
          (65 / 200000000) * |w0| := by
        nlinarith only [hErrNum, abs_nonneg w0]
      have hF1 : (1 / 20) * |w0| * (202 / 100000000 + (505 / 10000000) * |w0|) / (v2 + 1 / 10000) ≤
          (65 / 200000000) * |w0| / ((1 / 2) * (A + 1 / 10000)) :=
        (div_le_div_of_nonneg_right hN1 hD2.le).trans
          (div_le_div_of_nonneg_left (by nlinarith only [abs_nonneg w0]) (by linarith only [hD1])
            hD2Half)
      have hEq : (65 / 200000000) * |w0| / ((1 / 2) * (A + 1 / 10000)) =
          (65 / 100000000) * |w0| / (A + 1 / 10000) := by field_simp [hD1.ne']; ring
      rw [hEq] at hF1; linarith only [hStpLo, hF1]
    have hComb : (1 / 20) * |w0| * A / (A + 1 / 10000) -
        (85 / 100000000) * |w0| / (A + 1 / 10000) - (133 / 100000) * |w0| ≤ rw0 * p2 := by
      have hAddF : (2 / 10000000) * |w0| / (A + 1 / 10000) +
          (65 / 100000000) * |w0| / (A + 1 / 10000) =
          (85 / 100000000) * |w0| / (A + 1 / 10000) := by ring
      linarith only [hP1Lo, hStpBound, hP2Diff, hAddF]
    have hAGeT : (532 / 100000) * |w0| ≤ A := by
      have hGC : 532 / 100000 ≤ g0 * c := by nlinarith only [hG0Lo, hCLo]
      have hEq : A = |w0| * (g0 * c) := by dsimp only [A]; ring
      rw [hEq]; nlinarith only [hGC, abs_nonneg w0]
    have hNumPos : 0 ≤ (1 / 20) * |w0| * A - (85 / 100000000) * |w0| -
        (133 / 100000) * |w0| * (A + 1 / 10000) + (1 / 100000) * (A + 1 / 10000) := by
      have hTA : (532 / 100000) * |w0| ^ 2 ≤ |w0| * A := by
        nlinarith only [hAGeT, abs_nonneg w0]
      nlinarith only [hTA, hANN, sq_nonneg (|w0| - 19 / 10000)]
    have hDivPos : 0 ≤ ((1 / 20) * |w0| * A - (85 / 100000000) * |w0| -
        (133 / 100000) * |w0| * (A + 1 / 10000) + (1 / 100000) * (A + 1 / 10000)) /
        (A + 1 / 10000) := div_nonneg hNumPos hD1.le
    have hEq : ((1 / 20) * |w0| * A - (85 / 100000000) * |w0| -
        (133 / 100000) * |w0| * (A + 1 / 10000) + (1 / 100000) * (A + 1 / 10000)) /
        (A + 1 / 10000) =
        (1 / 20) * |w0| * A / (A + 1 / 10000) - (85 / 100000000) * |w0| / (A + 1 / 10000) -
        (133 / 100000) * |w0| + 1 / 100000 := by field_simp [hD1.ne']
    rw [hEq] at hDivPos; linarith only [hDivPos, hComb]
  · intro hBig
    have hABig : 152 / 1000000 ≤ A := by dsimp only [A]; nlinarith only [hBig, hCLo]
    have hV1Lo : A - 3 / 100000 ≤ v1 := by rw [hAGp1] at hV1E; linarith only [(abs_le.mp hV1E).1]
    have hV2G := hV2Dec (by linarith only [hV1Lo, hABig])
    have hD2Big : 218 / 1000000 ≤ v2 + 1 / 10000 := by linarith only [hV2G, hV1Lo, hABig]
    have hD1Big : 252 / 1000000 ≤ A + 1 / 10000 := by linarith only [hABig]
    have hRatio : 3015 / 100000 ≤ (1 / 20) * A / (A + 1 / 10000) := by
      rw [le_div_iff₀ hD1]; linarith only [hABig]
    have hP1Err : (2 / 10000000) / (A + 1 / 10000) ≤ 80 / 100000 := by
      rw [div_le_iff₀ hD1]; linarith only [hD1Big]
    have hErrNum : 202 / 100000000 + (505 / 10000000) * |w0| ≤ 65 / 10000000 := by
      linarith only [hW0]
    have hStpErr : (1 / 20) * (202 / 100000000 + (505 / 10000000) * |w0|) / (v2 + 1 / 10000) ≤
        150 / 100000 := by
      rw [div_le_iff₀ hD2]; linarith only [hErrNum, hD2Big]
    have h1 : (1 / 20) * |w0| * A / (A + 1 / 10000) = |w0| * ((1 / 20) * A / (A + 1 / 10000)) := by
      ring
    have h2 : (2 / 10000000) * |w0| / (A + 1 / 10000) =
        |w0| * ((2 / 10000000) / (A + 1 / 10000)) := by ring
    have h3 : (1 / 20) * |w0| * (202 / 100000000 + (505 / 10000000) * |w0|) / (v2 + 1 / 10000) =
        |w0| * ((1 / 20) * (202 / 100000000 + (505 / 10000000) * |w0|) / (v2 + 1 / 10000)) := by
      ring
    rw [h1, h2] at hP1Lo; rw [h3] at hStpLo
    nlinarith only [hP1Lo, hStpLo, hP2Diff, hRatio, hP1Err, hStpErr, abs_nonneg w0]


end AcornVerif.V2.CsluPerceivingSteps
