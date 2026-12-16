module

public import AcornVerif.V2.CsluPerceivingStepsPart4b1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open AcornVerif.V2.CsluPerceiving

theorem perc_t2_bv_odd (rSignV oddC oddM g0 td2 j2x e2 p1 v1 p2 stp2 v2 : ℚ)
    (hRs : |rSignV| = 1) (hC : |oddC| ≤ 283 / 10000) (hM : |oddM| ≤ 283 / 10000)
    (hG0Lo : 7 / 1000 ≤ g0) (hG0Hi : g0 ≤ 1 / 2)
    (hT2Lo : 994 / 1000 ≤ rSignV * td2) (hT2Hi : rSignV * td2 ≤ 1001 / 1000)
    (hJ2E : |j2x - (oddC - oddM)| ≤ 2 / 100000)
    (hE2 : |e2 - g0 * (2 - g0)| ≤ 5 / 100000)
    (_hP1B : |p1| ≤ 502 / 10000)
    (hP1A : let gp1 := rSignV * (oddC + oddM) * g0
      (|gp1| + 1 / 10000) * |p1 - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) + 12 / 10000000)
    (hV1E : |v1 - abs (rSignV * (oddC + oddM) * g0)| ≤ 3 / 100000)
    (hP2E : |p2 - (p1 + stp2)| ≤ 1 / 100000) (hStpB : |stp2| ≤ 501 / 10000)
    (hV2Lo : |td2 * j2x * e2| - 1 / 1000000 ≤ v2)
    (hV2Hi : v2 ≤ max v1 (|td2 * j2x * e2| + 1 / 1000000))
    (hV20 : 0 ≤ v2)
    (hStpA : |stp2 - (1 / 20) * (td2 * j2x * e2) / (v2 + 1 / 10000)| ≤ 4 / 10000) :
    let j1 := oddC + oddM;
    let j2 := oddC - oddM;
    -(14 / 10000) * (|j1| * g0) - 6 / 1000000 ≤ rSignV * j1 * g0 * p2 ∧
    (|j2| ≤ 283 / 10000 → -(55 / 100000) * g0 - 6 / 1000000 ≤ rSignV * j2 * g0 * p2) ∧
    (283 / 10000 < |j2| → -(14 / 10000) * (|j2| * g0) - 6 / 1000000 ≤ rSignV * j2 * g0 * p2) := by
  dsimp only at hP1A ⊢
  have hBase := perc_t2_bv_odd_base rSignV oddC oddM g0 td2 j2x e2 p1 v1 p2 stp2 v2
    hRs hC hM hG0Lo hG0Hi hT2Lo hT2Hi hJ2E hE2 _hP1B hP1A hV1E hP2E hStpB
    hV2Lo hV2Hi hV20 hStpA
  dsimp only at hBase
  set j1 : ℚ := oddC + oddM
  set j2 : ℚ := oddC - oddM
  set X1 : ℚ := rSignV * j1 * g0
  set X2 : ℚ := rSignV * j2 * g0
  set a : ℚ := |j1| * g0
  set b : ℚ := |j2| * g0
  set t2 : ℚ := rSignV * td2
  set α : ℚ := t2 * (2 - g0)
  obtain ⟨hJ1Part, hJ1B, hJ12Sum, hAlphaLo, hX2P2Base, hErrB2, hV2Up⟩ := hBase
  have hG0Pos : 0 < g0 := by linarith only [hG0Lo]
  have hAX1 : |X1| = a := by
    dsimp only [X1, a]; rw [abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos]
  have hBX2 : |X2| = b := by
    dsimp only [X2, b]; rw [abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos]
  have hANN : 0 ≤ a := mul_nonneg (abs_nonneg j1) hG0Pos.le
  have hBNN : 0 ≤ b := mul_nonneg (abs_nonneg j2) hG0Pos.le
  have hD1 : 0 < a + 1 / 10000 := by linarith only [hANN]
  have hD2 : 0 < v2 + 1 / 10000 := by linarith only [hV20]
  have hCaseGe : α * b ≥ a → -(14 / 10000) * b - 6 / 1000000 ≤ X2 * p2 := by
    intro hGe
    have hD2Le : v2 + 1 / 10000 ≤ α * b + 13 / 100000 := by
      have hMx : max (a + 3 / 100000) (α * b + 20 / 1000000) ≤ α * b + 3 / 100000 :=
        max_le (by linarith only [hGe]) (by linarith only [hBNN])
      linarith only [hV2Up, hMx]
    have hD3 : 0 < α * b + 13 / 100000 := by nlinarith only [hAlphaLo, hBNN]
    have hTerm2 : (1 / 20) * α * b ^ 2 / (α * b + 13 / 100000) ≤
        (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) :=
      div_le_div_of_nonneg_left (by nlinarith only [hAlphaLo, sq_nonneg b]) hD2 hD2Le
    have hComb : -(48 / 10000000) ≤ (1 / 20) * (X2 * X1) / (a + 1 / 10000) +
        (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) - (12 / 10000000) * b / (a + 1 / 10000) := by
      by_cases hB3 : b ≤ 3 * (a + 1 / 10000)
      · have hF1B : (12 / 10000000) * b / (a + 1 / 10000) ≤ 36 / 10000000 := by
          rw [div_le_iff₀ hD1]; linarith only [hB3]
        have hMainPr : -(12 / 10000000) ≤ (1 / 20) * (X2 * X1) / (a + 1 / 10000) +
            (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) := by
          by_cases hPos : 0 ≤ X2 * X1
          · have h1 : 0 ≤ (1 / 20) * (X2 * X1) / (a + 1 / 10000) :=
              div_nonneg (by linarith only [hPos]) hD1.le
            have h2 : 0 ≤ (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) :=
              div_nonneg (by nlinarith only [hAlphaLo, sq_nonneg b]) hD2.le
            linarith only [h1, h2]
          · have hXX : X2 * X1 = -(a * b) := by
              have hAbs : |X2 * X1| = a * b := by rw [abs_mul, hAX1, hBX2]; ring
              rw [abs_of_neg (lt_of_not_ge hPos)] at hAbs; linarith only [hAbs]
            rw [hXX]
            have hDiff : -(12 / 10000000) ≤
                (1 / 20) * -(a * b) / (a + 1 / 10000) +
                (1 / 20) * α * b ^ 2 / (α * b + 13 / 100000) := by
              have hEq : (1 / 20) * -(a * b) / (a + 1 / 10000) +
                  (1 / 20) * α * b ^ 2 / (α * b + 13 / 100000) + 12 / 10000000 =
                  ((1 / 20) * b * (α * b * (1 / 10000) - a * (13 / 100000)) +
                    (12 / 10000000) * (a + 1 / 10000) * (α * b + 13 / 100000)) /
                  ((a + 1 / 10000) * (α * b + 13 / 100000)) := by
                field_simp [hD1.ne', hD3.ne']; ring
              have hNum : 0 ≤ (1 / 20) * b * (α * b * (1 / 10000) - a * (13 / 100000)) +
                  (12 / 10000000) * (a + 1 / 10000) * (α * b + 13 / 100000) := by
                have hT1 : -(3 / 2000000) * (a * b) ≤
                    (1 / 20) * b * (α * b * (1 / 10000) - a * (13 / 100000)) := by
                  nlinarith only [hGe, hBNN]
                have hT3 : (12 / 10000000) * a * (α * b) ≤
                    (12 / 10000000) * (a + 1 / 10000) * (α * b + 13 / 100000) := by
                  nlinarith only [hANN, hBNN, hAlphaLo]
                have hAB : 0 ≤ a * b := mul_nonneg hANN hBNN
                have hSub : (3 / 2000000) * (a * b) ≤ (12 / 10000000) * α * (a * b) := by
                  nlinarith only [hAlphaLo, hAB]
                linarith only [hT1, hT3, hSub,
                  show (12 / 10000000) * a * (α * b) = (12 / 10000000) * α * (a * b) by ring]
              have hQ := div_nonneg hNum (mul_pos hD1 hD3).le
              rw [← hEq] at hQ; linarith only [hQ]
            linarith only [hDiff, hTerm2]
        linarith only [hMainPr, hF1B]
      · push Not at hB3
        have hXXLo : -(a * b) ≤ X2 * X1 := by
          have hAbs : |X2 * X1| = a * b := by rw [abs_mul, hAX1, hBX2]; ring
          have := (abs_le.mp (le_of_eq hAbs)).1; linarith only [this]
        have hT1 : (1 / 20) * -(a * b) / (a + 1 / 10000) ≤
            (1 / 20) * (X2 * X1) / (a + 1 / 10000) :=
          div_le_div_of_nonneg_right (by linarith only [hXXLo]) hD1.le
        have hDiff : 0 ≤ (1 / 20) * -(a * b) / (a + 1 / 10000) +
            (1 / 20) * α * b ^ 2 / (α * b + 13 / 100000) -
            (12 / 10000000) * b / (a + 1 / 10000) := by
          have hEq : (1 / 20) * -(a * b) / (a + 1 / 10000) +
              (1 / 20) * α * b ^ 2 / (α * b + 13 / 100000) -
              (12 / 10000000) * b / (a + 1 / 10000) =
              ((1 / 20) * b * ((76 / 1000000) * (α * b) - (13 / 100000) * a -
                312 / 100000000000)) /
              ((a + 1 / 10000) * (α * b + 13 / 100000)) := by
            field_simp [hD1.ne', hD3.ne']; ring
          have hABig : (447 / 100) * (a + 1 / 10000) ≤ α * b := by
            nlinarith only [hB3, hAlphaLo, hANN, hBNN]
          have hIn : 0 ≤ (76 / 1000000) * (α * b) - (13 / 100000) * a - 312 / 100000000000 := by
            linarith only [hABig, hANN]
          rw [hEq]
          exact div_nonneg (mul_nonneg (by linarith only [hBNN]) hIn) (mul_pos hD1 hD3).le
        linarith only [hT1, hTerm2, hDiff]
    linarith only [hX2P2Base, hComb, hErrB2, hBNN]
  refine ⟨hJ1Part, fun hSmall => ?_, fun hLarge => ?_⟩
  · by_cases hGe : α * b ≥ a
    · have h1 := hCaseGe hGe
      have hBL : b ≤ (283 / 10000) * g0 := by dsimp only [b]; nlinarith only [hSmall, hG0Lo]
      nlinarith only [h1, hBL, hG0Lo]
    · push Not at hGe
      have hD2Le : v2 + 1 / 10000 ≤ a + 13 / 100000 := by
        have hMx : max (a + 3 / 100000) (α * b + 20 / 1000000) ≤ a + 3 / 100000 :=
          max_le le_rfl (by linarith only [hGe])
        linarith only [hV2Up, hMx]
      have hD3 : 0 < a + 13 / 100000 := by linarith only [hANN]
      have hTerm2 : (1 / 20) * α * b ^ 2 / (a + 13 / 100000) ≤
          (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) :=
        div_le_div_of_nonneg_left (by nlinarith only [hAlphaLo, sq_nonneg b]) hD2 hD2Le
      have hMainPr : -(48 / 100000) * g0 - 11 / 10000000 ≤
          (1 / 20) * (X2 * X1) / (a + 1 / 10000) + (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) := by
        by_cases hPos : 0 ≤ X2 * X1
        · have h1 : 0 ≤ (1 / 20) * (X2 * X1) / (a + 1 / 10000) :=
            div_nonneg (by linarith only [hPos]) hD1.le
          have h2 : 0 ≤ (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) :=
            div_nonneg (by nlinarith only [hAlphaLo, sq_nonneg b]) hD2.le
          linarith only [h1, h2, hG0Lo]
        · have hXX : X2 * X1 = -(a * b) := by
            have hAbs : |X2 * X1| = a * b := by rw [abs_mul, hAX1, hBX2]; ring
            rw [abs_of_neg (lt_of_not_ge hPos)] at hAbs; linarith only [hAbs]
          rw [hXX]
          have hShift : (1 / 20) * α * b ^ 2 / (a + 1 / 10000) - 11 / 10000000 ≤
              (1 / 20) * α * b ^ 2 / (a + 13 / 100000) := by
            have hEq : (1 / 20) * α * b ^ 2 / (a + 1 / 10000) -
                (1 / 20) * α * b ^ 2 / (a + 13 / 100000) =
                (1 / 20) * α * b ^ 2 * (3 / 100000) / ((a + 1 / 10000) * (a + 13 / 100000)) := by
              field_simp [hD1.ne', hD3.ne']; ring
            have hLe : (1 / 20) * α * b ^ 2 * (3 / 100000) /
                ((a + 1 / 10000) * (a + 13 / 100000)) ≤ 11 / 10000000 := by
              rw [div_le_iff₀ (mul_pos hD1 hD3)]
              have hBA : b ≤ a / (149 / 100) := by nlinarith only [hGe, hAlphaLo, hBNN]
              have hAB2 : α * b ^ 2 ≤ a ^ 2 / (149 / 100) := by
                have h1 : α * b ≤ a := hGe.le
                nlinarith only [h1, hBA, hANN, hBNN, hAlphaLo]
              nlinarith only [hAB2, hANN]
            linarith only [hEq, hLe]
          have hQuad : -(48 / 100000) * g0 ≤
              (1 / 20) * -(a * b) / (a + 1 / 10000) + (1 / 20) * α * b ^ 2 / (a + 1 / 10000) := by
            rw [← add_div]
            have hAUp : a ≤ (566 / 10000) * g0 := by dsimp only [a]; nlinarith only [hJ1B, hG0Lo]
            have hQ1 : -a ^ 2 / (4 * α) ≤ α * b ^ 2 - a * b := by
              have hSq : 0 ≤ (2 * α * b - a) ^ 2 := sq_nonneg _
              have hAPos : 0 < 4 * α := by linarith only [hAlphaLo]
              rw [div_le_iff₀ hAPos]; nlinarith only [hSq]
            have hQ2 : -(48 / 100000) * g0 * (a + 1 / 10000) ≤ (1 / 20) * (α * b ^ 2 - a * b) := by
              have h1 : -(48 / 100000) * g0 * a ≤ (1 / 20) * (-a ^ 2 / (4 * α)) := by
                have hAPos : 0 < 4 * α := by linarith only [hAlphaLo]
                have h80Pos : 0 < 80 * α := by linarith only [hAlphaLo]
                have hEq : (1 / 20) * (-a ^ 2 / (4 * α)) = -(a ^ 2) / (80 * α) := by
                  field_simp [hAPos.ne', h80Pos.ne']; ring
                rw [hEq, le_div_iff₀ h80Pos]
                have hGA : a ≤ (48 / 100000) * g0 * (80 * α) := by
                  nlinarith only [hAUp, hAlphaLo, hG0Lo]
                nlinarith only [hGA, hANN]
              nlinarith only [h1, hQ1, hG0Lo]
            rw [le_div_iff₀ hD1]; linarith only [hQ2]
          linarith only [hTerm2, hShift, hQuad]
      have hBL : b ≤ (283 / 10000) * g0 := by dsimp only [b]; nlinarith only [hSmall, hG0Lo]
      have hErr1 : (12 / 10000000) * b / (a + 1 / 10000) ≤ 12 / 10000000 := by
        rw [div_le_iff₀ hD1]; nlinarith only [hGe, hAlphaLo, hBNN]
      nlinarith only [hX2P2Base, hMainPr, hBL, hErr1, hErrB2, hG0Lo]
  · have hJ1Lt : |j1| < |j2| := by linarith only [hJ12Sum, hLarge]
    have hGe : α * b ≥ a := by
      have hAB : a ≤ b := by dsimp only [a, b]; nlinarith only [hJ1Lt, hG0Lo]
      nlinarith only [hAB, hAlphaLo, hBNN]
    exact hCaseGe hGe


end AcornVerif.V2.CsluPerceivingSteps
