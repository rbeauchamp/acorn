module

public import AcornVerif.V2.CsluPerceivingRepPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open AcornVerif.V2.CsluPerceiving

theorem perc_t2_even_cancel (rSignV w0 w1 g0 c td2 e2 p1 v1 p2 stp2 v2 : ℚ)
    (hRs : |rSignV| = 1) (hW0 : |w0| ≤ 885 / 10000) (hW01 : |w0 + w1| ≤ 1 / 100000)
    (hG0Lo : 7 / 1000 ≤ g0) (hG0Hi : g0 ≤ 1 / 2) (hCLo : 76 / 100 ≤ c) (hCHi : c ≤ 1)
    (hT2Lo : 994 / 1000 ≤ rSignV * td2) (hT2Hi : rSignV * td2 ≤ 1001 / 1000)
    (hE2 : |e2 - g0 * (2 - g0) * c| ≤ 5 / 100000)
    (hP1B : |p1| ≤ 502 / 10000)
    (hP1A : let gp1 := rSignV * w0 * (g0 * c)
      (|gp1| + 1 / 10000) * |p1 - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) + 2 / 10000000)
    (hV1E : |v1 - abs (rSignV * w0 * (g0 * c))| ≤ 3 / 100000)
    (hP2E : |p2 - (p1 + stp2)| ≤ 1 / 100000) (hStpB : |stp2| ≤ 501 / 10000)
    (hV2Lo : |td2 * w1 * e2| - 1 / 1000000 ≤ v2)
    (hV2Hi : v2 ≤ max v1 (|td2 * w1 * e2| + 1 / 1000000))
    (hV20 : 0 ≤ v2)
    (hStpA : |stp2 - (1 / 20) * (td2 * w1 * e2) / (v2 + 1 / 10000)| ≤ 4 / 10000) :
    let A := |w0| * g0 * c
    A * |p2| ≤ (14 / 10000) * A + 6 / 1000000 ∧
    (99 / 100) * (A * (2 - g0)) - 1 / 100000 ≤ v2 := by
  dsimp only at hP1A ⊢
  set t2 : ℚ := rSignV * td2
  set gp1 : ℚ := rSignV * w0 * (g0 * c)
  set A : ℚ := |w0| * g0 * c
  have hG0Pos : 0 < g0 := by linarith only [hG0Lo]
  have hCPos : 0 < c := by linarith only [hCLo]
  have hAGp1 : |gp1| = A := by
    dsimp only [gp1, A]
    rw [abs_mul, abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos, abs_of_pos hCPos]; ring
  have hANN : 0 ≤ A := mul_nonneg (mul_nonneg (abs_nonneg w0) hG0Pos.le) hCPos.le
  have hTd2Abs : |td2| ≤ 101 / 100 := by
    have h1 : |t2| = |td2| := by dsimp only [t2]; rw [abs_mul, hRs, one_mul]
    rw [← h1, abs_le]; constructor <;> linarith only [hT2Lo, hT2Hi]
  have hSqR : rSignV * rSignV = 1 := by
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hRs with h | h <;> rw [h] <;> norm_num
  have hGp2Tgt : td2 * (-w0) * (g0 * (2 - g0) * c) = -(t2 * (2 - g0)) * gp1 := by
    dsimp only [t2, gp1]
    have h : -(rSignV * td2 * (2 - g0)) * (rSignV * w0 * (g0 * c)) =
        -(rSignV * rSignV) * (td2 * w0 * (g0 * (2 - g0) * c)) := by ring
    rw [h, hSqR]; ring
  have hE2B : |e2| ≤ 3 / 4 + 1 / 10000 := by
    have h1 := abs_le.mp hE2
    have hGC : g0 * (2 - g0) * c ≤ 3 / 4 := by
      have hQuad : g0 * (2 - g0) ≤ 3 / 4 := by nlinarith only [hG0Lo, hG0Hi, sq_nonneg (g0 - 1 / 2)]
      nlinarith only [hQuad, hCLo, hCHi, hG0Lo, hG0Hi]
    have hGC0 : 0 ≤ g0 * (2 - g0) * c := mul_nonneg (by nlinarith only [hG0Lo, hG0Hi]) hCPos.le
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hGC, hGC0]
  have hGp2Err : |td2 * w1 * e2 - (-(t2 * (2 - g0)) * gp1)| ≤ 13 / 1000000 := by
    rw [← hGp2Tgt]
    have hEq : td2 * w1 * e2 - td2 * (-w0) * (g0 * (2 - g0) * c) =
        td2 * ((w0 + w1) * e2 + (-w0) * (e2 - g0 * (2 - g0) * c)) := by ring
    rw [hEq, abs_mul]
    have hTri := abs_add_le ((w0 + w1) * e2) ((-w0) * (e2 - g0 * (2 - g0) * c))
    rw [abs_mul, abs_mul, abs_neg] at hTri
    have h1 := mul_le_mul hW01 hE2B (abs_nonneg e2) (by norm_num)
    have h2 := mul_le_mul hW0 hE2 (abs_nonneg _) (by norm_num)
    have hIn : |(w0 + w1) * e2 + -w0 * (e2 - g0 * (2 - g0) * c)| ≤ 125 / 10000000 := by
      linarith only [hTri, h1, h2]
    exact (mul_le_mul hTd2Abs hIn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hV2Lower : (99 / 100) * (A * (2 - g0)) - 1 / 100000 ≤ v2 := by
    have h1 := abs_sub_abs_le_abs_sub (-(t2 * (2 - g0)) * gp1) (td2 * w1 * e2)
    rw [abs_sub_comm] at h1
    have hAbsTgt : |-(t2 * (2 - g0)) * gp1| = t2 * (2 - g0) * A := by
      rw [abs_mul, abs_neg, hAGp1, abs_of_nonneg (by nlinarith only [hT2Lo, hG0Hi])]
    rw [hAbsTgt] at h1
    have hDiffE : |td2 * w1 * e2 - (-(t2 * (2 - g0)) * gp1)| ≤
        (101 / 100) * ((1 / 100000) * (3 / 4 + 1 / 10000) + |w0| * (5 / 100000)) := by
      rw [← hGp2Tgt]
      have hEq : td2 * w1 * e2 - td2 * (-w0) * (g0 * (2 - g0) * c) =
          td2 * ((w0 + w1) * e2 + (-w0) * (e2 - g0 * (2 - g0) * c)) := by ring
      rw [hEq, abs_mul]
      have hTri := abs_add_le ((w0 + w1) * e2) ((-w0) * (e2 - g0 * (2 - g0) * c))
      rw [abs_mul, abs_mul, abs_neg] at hTri
      have hA1 := mul_le_mul hW01 hE2B (abs_nonneg e2) (by norm_num)
      have hA2 := mul_le_mul_of_nonneg_left hE2 (abs_nonneg w0)
      have hIn : |(w0 + w1) * e2 + -w0 * (e2 - g0 * (2 - g0) * c)| ≤
          (1 / 100000) * (3 / 4 + 1 / 10000) + |w0| * (5 / 100000) := by
        linarith only [hTri, hA1, hA2]
      exact mul_le_mul hTd2Abs hIn (abs_nonneg _) (by norm_num)
    have hG2C : (4 / 1000) * (g0 * (2 - g0) * c) ≥ 42 / 1000000 := by
      have h1' : (7 / 1000 : ℚ) * (1993 / 1000) ≤ g0 * (2 - g0) := by
        nlinarith only [hG0Lo, hG0Hi]
      nlinarith only [h1', hCLo]
    have hMargin : (4 / 1000) * (A * (2 - g0)) ≥ (42 / 1000000) * |w0| := by
      have hEq : A * (2 - g0) = |w0| * (g0 * (2 - g0) * c) := by dsimp only [A]; ring
      rw [hEq]; nlinarith only [hG2C, abs_nonneg w0]
    have hRest : (t2 - 99 / 100) * (A * (2 - g0)) ≥ (4 / 1000) * (A * (2 - g0)) := by
      have hA20 : 0 ≤ A * (2 - g0) := mul_nonneg hANN (by linarith only [hG0Hi])
      nlinarith only [hT2Lo, hA20]
    have hW0Small : (101 / 100) * (5 / 100000) * |w0| - (42 / 1000000) * |w0| ≤ 8 / 10000000 := by
      nlinarith only [hW0, abs_nonneg w0]
    have hExpT : t2 * (2 - g0) * A =
        (99 / 100) * (A * (2 - g0)) + (t2 - 99 / 100) * (A * (2 - g0)) := by ring
    linarith only [h1, hDiffE, hV2Lo, hMargin, hRest, hW0Small, hExpT]
  refine ⟨?_, hV2Lower⟩
  have hAlphaLo : 149 / 100 ≤ t2 * (2 - g0) := by nlinarith only [hT2Lo, hG0Hi]
  have hAlphaHi : t2 * (2 - g0) ≤ 201 / 100 := by nlinarith only [hT2Lo, hT2Hi, hG0Lo, hG0Hi]
  by_cases hTiny : A < 15 / 1000000
  · have hP2B : |p2| ≤ 101 / 1000 := by
      have h1 := abs_le.mp hP2E; have h2 := abs_le.mp hP1B; have h3 := abs_le.mp hStpB
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    nlinarith only [hTiny, hANN, hP2B, abs_nonneg p2]
  · push Not at hTiny
    have hD1 : 0 < A + 1 / 10000 := by linarith only [hANN]
    have hD2 : 0 < v2 + 1 / 10000 := by linarith only [hV20]
    set gp2x : ℚ := td2 * w1 * e2
    have hOppSign : gp1 * gp2x ≤ 0 := by
      have hG2T : gp1 * (-(t2 * (2 - g0)) * gp1) = -(t2 * (2 - g0)) * A ^ 2 := by
        have hSq : gp1 ^ 2 = A ^ 2 := by rw [← hAGp1, sq_abs]
        have hId : gp1 * (-(t2 * (2 - g0)) * gp1) = -(t2 * (2 - g0)) * gp1 ^ 2 := by ring
        rw [hId, hSq]
      have hDiff : |gp1 * gp2x - gp1 * (-(t2 * (2 - g0)) * gp1)| ≤ A * (13 / 1000000) := by
        rw [show gp1 * gp2x - gp1 * (-(t2 * (2 - g0)) * gp1) =
          gp1 * (gp2x - -(t2 * (2 - g0)) * gp1) by ring, abs_mul, hAGp1]
        exact mul_le_mul_of_nonneg_left hGp2Err hANN
      have hD := (abs_le.mp hDiff).2
      rw [hG2T] at hD
      nlinarith only [hD, hAlphaLo, hTiny, hANN]
    by_cases hMid : A < 90 / 1000000
    · have hF1B : |p1 - (1 / 20) * gp1 / (A + 1 / 10000)| ≤ 3 / 1000 := by
        rw [hAGp1] at hP1A
        have h1 : |p1 - (1 / 20) * gp1 / (A + 1 / 10000)| ≤
            92 / 100000 + (2 / 10000000) / (A + 1 / 10000) := by
          have hMul : (A + 1 / 10000) * (92 / 100000 + (2 / 10000000) / (A + 1 / 10000)) =
              (92 / 100000) * (A + 1 / 10000) + 2 / 10000000 := by field_simp [hD1.ne']
          nlinarith only [hP1A, hMul, hD1]
        have h2 : (2 / 10000000 : ℚ) / (A + 1 / 10000) ≤ 2 / 1000 := by
          rw [div_le_iff₀ hD1]; linarith only [hANN]
        linarith only [h1, h2]
      set q1 : ℚ := (1 / 20) * gp1 / (A + 1 / 10000)
      set q2 : ℚ := (1 / 20) * gp2x / (v2 + 1 / 10000)
      have hQ1B : |q1| ≤ 25 / 1000 := by
        dsimp only [q1]
        rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), hAGp1,
          abs_of_pos hD1, div_le_iff₀ hD1]
        linarith only [hMid]
      have hQ2B : |q2| ≤ 1 / 20 := by
        dsimp only [q2]
        rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), abs_of_pos hD2,
          div_le_iff₀ hD2]
        have hG2V : |gp2x| ≤ v2 + 1 / 1000000 := by linarith only [hV2Lo]
        linarith only [hG2V]
      have hQOpp : q1 * q2 ≤ 0 := by
        dsimp only [q1, q2]
        rw [div_mul_div_comm]
        have hNum : (1 / 20) * gp1 * ((1 / 20) * gp2x) = (1 / 400) * (gp1 * gp2x) := by ring
        rw [hNum]; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hOppSign])
          (mul_pos hD1 hD2).le
      have hQSum : |q1 + q2| ≤ 1 / 20 := by
        have hSq : (q1 + q2) ^ 2 ≤ (1 / 20 : ℚ) ^ 2 := by
          have h1 : q1 ^ 2 ≤ (1 / 20 : ℚ) ^ 2 := by
            nlinarith only [abs_le.mp hQ1B]
          have h2 : q2 ^ 2 ≤ (1 / 20 : ℚ) ^ 2 := by
            nlinarith only [abs_le.mp hQ2B]
          nlinarith only [h1, h2, hQOpp]
        exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hSq]) (by norm_num))
      have hP2B : |p2| ≤ 55 / 1000 := by
        have h1 := abs_le.mp hP2E; have h2 := abs_le.mp hF1B; have h3 := abs_le.mp hStpA
        have h4 := abs_le.mp hQSum
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
      nlinarith only [hMid, hANN, hP2B, abs_nonneg p2]
    · push Not at hMid
      have hGp2Ge : 149 / 100 * A - 13 / 1000000 ≤ |gp2x| := by
        have h1 := abs_sub_abs_le_abs_sub (-(t2 * (2 - g0)) * gp1) gp2x
        rw [abs_sub_comm, abs_mul, abs_neg, hAGp1,
          abs_of_nonneg (by nlinarith only [hT2Lo, hG0Hi])] at h1
        nlinarith only [h1, hGp2Err, hAlphaLo, hANN]
      have hV1Le : v1 ≤ A + 3 / 100000 := by
        rw [hAGp1] at hV1E; linarith only [(abs_le.mp hV1E).2]
      have hV2Close : |v2 - abs gp2x| ≤ 1 / 1000000 := by
        have hGt : v1 ≤ |gp2x| + 1 / 1000000 := by linarith only [hV1Le, hGp2Ge, hMid]
        have hMx : max v1 (|gp2x| + 1 / 1000000) = |gp2x| + 1 / 1000000 := max_eq_right hGt
        rw [hMx] at hV2Hi
        rw [abs_le]; constructor <;> linarith only [hV2Lo, hV2Hi]
      have hD3 : 0 < |gp2x| + 1 / 10000 := by linarith only [abs_nonneg gp2x]
      have hGp2GtA : A ≤ |gp2x| := by linarith only [hGp2Ge, hMid]
      have hV2GeA : A ≤ v2 := by linarith only [hGp2Ge, hMid, hV2Lo]
      have hQ12 : A * |(1 / 20) * gp1 / (A + 1 / 10000) +
          (1 / 20) * gp2x / (|gp2x| + 1 / 10000)| ≤ 5 / 1000000 := by
        have hAbsId : |gp1 / (A + 1 / 10000) + gp2x / (|gp2x| + 1 / 10000)| =
            (1 / 10000) * (|gp2x| - A) / ((A + 1 / 10000) * (|gp2x| + 1 / 10000)) := by
          have hDiffEq : |gp2x| / (|gp2x| + 1 / 10000) - A / (A + 1 / 10000) =
              (1 / 10000) * (|gp2x| - A) / ((A + 1 / 10000) * (|gp2x| + 1 / 10000)) := by
            field_simp [hD1.ne', hD3.ne']; ring
          have hDiffNN : 0 ≤ |gp2x| / (|gp2x| + 1 / 10000) - A / (A + 1 / 10000) := by
            rw [hDiffEq]; exact div_nonneg (by linarith only [hGp2GtA]) (mul_pos hD1 hD3).le
          rw [← hDiffEq]
          by_cases hP : 0 ≤ gp1
          · have hG1 : gp1 = A := by rw [← hAGp1, abs_of_nonneg hP]
            have hG2N : gp2x ≤ 0 := by
              have hPos1 : 0 < gp1 := by linarith only [hG1, hMid]
              nlinarith only [hPos1, hOppSign]
            have hG2 : gp2x = -|gp2x| := by rw [abs_of_nonpos hG2N]; ring
            have hLHS : gp1 / (A + 1 / 10000) + gp2x / (|gp2x| + 1 / 10000) =
                -(|gp2x| / (|gp2x| + 1 / 10000) - A / (A + 1 / 10000)) := by
              have hG2D : gp2x / (|gp2x| + 1 / 10000) = -(|gp2x| / (|gp2x| + 1 / 10000)) := by
                nth_rw 1 [hG2]; ring
              rw [hG1, hG2D]; ring
            rw [hLHS, abs_neg, abs_of_nonneg hDiffNN]
          · push Not at hP
            have hG1 : gp1 = -A := by rw [← hAGp1, abs_of_neg hP]; ring
            have hG2P : 0 ≤ gp2x := by nlinarith only [hP, hOppSign]
            have hG2 : gp2x = |gp2x| := (abs_of_nonneg hG2P).symm
            have hLHS : gp1 / (A + 1 / 10000) + gp2x / (|gp2x| + 1 / 10000) =
                |gp2x| / (|gp2x| + 1 / 10000) - A / (A + 1 / 10000) := by
              have hG2D : gp2x / (|gp2x| + 1 / 10000) = |gp2x| / (|gp2x| + 1 / 10000) := by
                nth_rw 1 [hG2]
              rw [hG1, hG2D]; ring
            rw [hLHS, abs_of_nonneg hDiffNN]
        have hEq : (1 / 20) * gp1 / (A + 1 / 10000) + (1 / 20) * gp2x / (|gp2x| + 1 / 10000) =
            (1 / 20) * (gp1 / (A + 1 / 10000) + gp2x / (|gp2x| + 1 / 10000)) := by ring
        rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), hAbsId]
        have hProdPos : 0 < (A + 1 / 10000) * (|gp2x| + 1 / 10000) := mul_pos hD1 hD3
        have hEq2 : A * ((1 / 20) * ((1 / 10000) * (|gp2x| - A) /
            ((A + 1 / 10000) * (|gp2x| + 1 / 10000)))) =
            (5 / 1000000) * (A * (|gp2x| - A)) / ((A + 1 / 10000) * (|gp2x| + 1 / 10000)) := by
          ring
        rw [hEq2, div_le_iff₀ hProdPos]
        nlinarith only [hANN, hGp2GtA]
      have hV2Shift : A * |(1 / 20) * gp2x / (v2 + 1 / 10000) -
          (1 / 20) * gp2x / (|gp2x| + 1 / 10000)| ≤ 1 / 10000000 := by
        have hEq : (1 / 20) * gp2x / (v2 + 1 / 10000) - (1 / 20) * gp2x / (|gp2x| + 1 / 10000) =
            (1 / 20) * (gp2x / (|gp2x| + 1 / 10000)) * (|gp2x| - v2) / (v2 + 1 / 10000) := by
          field_simp [hD2.ne', hD3.ne']; ring
        rw [hEq, abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
          abs_of_pos hD2, abs_sub_comm]
        have hR1 : |gp2x / (|gp2x| + 1 / 10000)| ≤ 1 := by
          rw [abs_div, abs_of_pos hD3, div_le_one hD3]; linarith only [abs_nonneg gp2x]
        have hNum : (1 / 20) * |gp2x / (|gp2x| + 1 / 10000)| * |v2 - abs gp2x| ≤ 1 / 20000000 := by
          have hP := mul_le_mul hR1 hV2Close (abs_nonneg _) (by norm_num)
          linarith only [hP]
        have hDiv : (1 / 20) * |gp2x / (|gp2x| + 1 / 10000)| * |v2 - abs gp2x| / (v2 + 1 / 10000) ≤
            (1 / 20000000) / (v2 + 1 / 10000) := div_le_div_of_nonneg_right hNum hD2.le
        have hAMul := mul_le_mul_of_nonneg_left hDiv hANN
        have hAOverV : A * ((1 / 20000000) / (v2 + 1 / 10000)) ≤ 1 / 10000000 := by
          rw [← mul_div_assoc, div_le_iff₀ hD2]; linarith only [hV2GeA, hANN]
        exact hAMul.trans hAOverV
      have hP1Err : A * |p1 - (1 / 20) * gp1 / (A + 1 / 10000)| ≤
          (92 / 100000) * A + 2 / 10000000 := by
        rw [hAGp1] at hP1A
        have hDiv : |p1 - (1 / 20) * gp1 / (A + 1 / 10000)| ≤
            92 / 100000 + (2 / 10000000) / (A + 1 / 10000) := by
          have hEq : (A + 1 / 10000) * (92 / 100000 + (2 / 10000000) / (A + 1 / 10000)) =
              (92 / 100000) * (A + 1 / 10000) + 2 / 10000000 := by field_simp [hD1.ne']
          nlinarith only [hP1A, hEq, hD1]
        have hM := mul_le_mul_of_nonneg_left hDiv hANN
        rw [mul_add] at hM
        have hFrac : A * ((2 / 10000000) / (A + 1 / 10000)) ≤ 2 / 10000000 := by
          rw [← mul_div_assoc, div_le_iff₀ hD1]; linarith only [hANN]
        linarith only [hM, hFrac]
      have hP2Tri : |p2| ≤ |p2 - (p1 + stp2)| + |p1 - (1 / 20) * gp1 / (A + 1 / 10000)| +
          |stp2 - (1 / 20) * gp2x / (v2 + 1 / 10000)| +
          |(1 / 20) * gp2x / (v2 + 1 / 10000) - (1 / 20) * gp2x / (|gp2x| + 1 / 10000)| +
          |(1 / 20) * gp1 / (A + 1 / 10000) + (1 / 20) * gp2x / (|gp2x| + 1 / 10000)| := by
        set u1 : ℚ := p2 - (p1 + stp2)
        set u2 : ℚ := p1 - (1 / 20) * gp1 / (A + 1 / 10000)
        set u3 : ℚ := stp2 - (1 / 20) * gp2x / (v2 + 1 / 10000)
        set u4 : ℚ := (1 / 20) * gp2x / (v2 + 1 / 10000) - (1 / 20) * gp2x / (|gp2x| + 1 / 10000)
        set u5 : ℚ := (1 / 20) * gp1 / (A + 1 / 10000) + (1 / 20) * gp2x / (|gp2x| + 1 / 10000)
        have hId : p2 = u1 + u2 + u3 + u4 + u5 := by dsimp only [u1, u2, u3, u4, u5]; ring
        rw [hId]
        have h1 := abs_add_le (u1 + u2 + u3 + u4) u5
        have h2 := abs_add_le (u1 + u2 + u3) u4
        have h3 := abs_add_le (u1 + u2) u3
        have h4 := abs_add_le u1 u2
        linarith only [h1, h2, h3, h4]
      have hM := mul_le_mul_of_nonneg_left hP2Tri hANN
      nlinarith only [hM, hP2E, hP1Err, hStpA, hV2Shift, hQ12, hANN]


end AcornVerif.V2.CsluPerceivingSteps
