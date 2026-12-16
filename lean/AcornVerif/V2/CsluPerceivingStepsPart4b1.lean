module

public import AcornVerif.V2.CsluPerceivingRepPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open AcornVerif.V2.CsluPerceiving

theorem perc_t2_bv_odd_base (rSignV oddC oddM g0 td2 j2x e2 p1 v1 p2 stp2 v2 : ℚ)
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
    let X1 := rSignV * j1 * g0;
    let X2 := rSignV * j2 * g0;
    let a := |j1| * g0;
    let b := |j2| * g0;
    let α := (rSignV * td2) * (2 - g0);
    -(14 / 10000) * a - 6 / 1000000 ≤ X1 * p2 ∧
    |j1| ≤ 566 / 10000 ∧
    |j1| + |j2| ≤ 566 / 10000 ∧
    149 / 100 ≤ α ∧
    (1 / 20) * (X2 * X1) / (a + 1 / 10000) +
      (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) -
      (133 / 100000) * b - (12 / 10000000) * b / (a + 1 / 10000) -
      (19 / 20000000) * b / (v2 + 1 / 10000) ≤ X2 * p2 ∧
    (19 / 20000000) * b / (v2 + 1 / 10000) ≤ 8 / 10000000 ∧
    v2 ≤ max (a + 3 / 100000) (α * b + 20 / 1000000) := by
  dsimp only at hP1A ⊢
  set j1 : ℚ := oddC + oddM
  set j2 : ℚ := oddC - oddM
  set X1 : ℚ := rSignV * j1 * g0
  set X2 : ℚ := rSignV * j2 * g0
  set a : ℚ := |j1| * g0
  set b : ℚ := |j2| * g0
  set t2 : ℚ := rSignV * td2
  have hG0Pos : 0 < g0 := by linarith only [hG0Lo]
  have hAX1 : |X1| = a := by
    dsimp only [X1, a]; rw [abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos]
  have hBX2 : |X2| = b := by
    dsimp only [X2, b]; rw [abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos]
  have hANN : 0 ≤ a := mul_nonneg (abs_nonneg j1) hG0Pos.le
  have hBNN : 0 ≤ b := mul_nonneg (abs_nonneg j2) hG0Pos.le
  have hD1 : 0 < a + 1 / 10000 := by linarith only [hANN]
  have hD2 : 0 < v2 + 1 / 10000 := by linarith only [hV20]
  have hP1Div : |p1 - (1 / 20) * X1 / (a + 1 / 10000)| ≤
      92 / 100000 + (12 / 10000000) / (a + 1 / 10000) := by
    rw [hAX1] at hP1A
    have hEq : (a + 1 / 10000) * (92 / 100000 + (12 / 10000000) / (a + 1 / 10000)) =
        (92 / 100000) * (a + 1 / 10000) + 12 / 10000000 := by field_simp [hD1.ne']
    nlinarith only [hP1A, hEq, hD1]
  have hJ1Part : -(14 / 10000) * a - 6 / 1000000 ≤ X1 * p2 := by
    have hM := mul_le_mul_of_nonneg_left hP1Div hANN
    rw [← hAX1, ← abs_mul] at hM
    have h1 := (abs_le.mp hM).1
    rw [hAX1, mul_add] at h1
    have hX1Sq : X1 * ((1 / 20) * X1 / (a + 1 / 10000)) = (1 / 20) * a ^ 2 / (a + 1 / 10000) := by
      have hSq : X1 * X1 = a ^ 2 := by rw [← hAX1, ← sq, sq_abs]
      rw [show X1 * ((1 / 20) * X1 / (a + 1 / 10000)) = (1 / 20) * (X1 * X1) / (a + 1 / 10000)
        by ring, hSq]
    have hF1 : a * ((12 / 10000000) / (a + 1 / 10000)) ≤ 12 / 10000000 := by
      rw [← mul_div_assoc, div_le_iff₀ hD1]; linarith only [hANN]
    have hP1Lo : (1 / 20) * a ^ 2 / (a + 1 / 10000) - (92 / 100000) * a - 12 / 10000000 ≤
        X1 * p1 := by
      rw [mul_sub, hX1Sq] at h1; linarith only [h1, hF1]
    have hStpLo : -(502 / 10000) * a ≤ X1 * (p2 - p1) := by
      have hDiff : |p2 - p1| ≤ 502 / 10000 := by
        have hA := abs_le.mp hP2E; have hB := abs_le.mp hStpB
        rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2]
      have hMp := mul_le_mul_of_nonneg_left hDiff hANN
      rw [← hAX1, ← abs_mul] at hMp
      have := (abs_le.mp hMp).1; rw [hAX1] at this; linarith only [this]
    have hQuad : -46 / 10000000 ≤
        (1 / 20) * a ^ 2 / (a + 1 / 10000) - (502 / 10000) * a + (48 / 100000) * a := by
      have hEq : (1 / 20) * a ^ 2 / (a + 1 / 10000) - (502 / 10000) * a + (48 / 100000) * a +
          46 / 10000000 =
          ((28 / 100000) * a ^ 2 - (372 / 1000000000) * a + 46 / 100000000000) /
          (a + 1 / 10000) := by field_simp [hD1.ne']; ring
      have hNum : 0 ≤ (28 / 100000) * a ^ 2 - (372 / 1000000000) * a + 46 / 100000000000 := by
        nlinarith only [sq_nonneg (a - 66 / 100000)]
      have hQ := div_nonneg hNum hD1.le
      rw [← hEq] at hQ; linarith only [hQ]
    linarith only [hP1Lo, hStpLo, hQuad, show X1 * p2 = X1 * p1 + X1 * (p2 - p1) by ring]
  have hTd2Abs : |td2| ≤ 101 / 100 := by
    have h1 : |t2| = |td2| := by dsimp only [t2]; rw [abs_mul, hRs, one_mul]
    rw [← h1, abs_le]; constructor <;> linarith only [hT2Lo, hT2Hi]
  have hSqR : rSignV * rSignV = 1 := by
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hRs with h | h <;> rw [h] <;> norm_num
  have hJ1B : |j1| ≤ 566 / 10000 := by
    have h1 := abs_le.mp hC; have h2 := abs_le.mp hM
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hJ2B : |j2| ≤ 566 / 10000 := by
    have h1 := abs_le.mp hC; have h2 := abs_le.mp hM
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hJ12Sum : |j1| + |j2| ≤ 566 / 10000 := by
    have h1 := abs_le.mp hC; have h2 := abs_le.mp hM
    dsimp only [j1, j2]
    rcases le_total 0 (oddC + oddM) with hP1 | hN1 <;>
    rcases le_total 0 (oddC - oddM) with hP2 | hN2
    · rw [abs_of_nonneg hP1, abs_of_nonneg hP2]; linarith only [h1.2]
    · rw [abs_of_nonneg hP1, abs_of_nonpos hN2]; linarith only [h2.2]
    · rw [abs_of_nonpos hN1, abs_of_nonneg hP2]; linarith only [h2.1]
    · rw [abs_of_nonpos hN1, abs_of_nonpos hN2]; linarith only [h1.1]
  have hE2B : |e2| ≤ 3 / 4 + 1 / 10000 := by
    have h1 := abs_le.mp hE2
    have hQuad : g0 * (2 - g0) ≤ 3 / 4 := by nlinarith only [hG0Lo, hG0Hi, sq_nonneg (g0 - 1 / 2)]
    have hQ0 : 0 ≤ g0 * (2 - g0) := by nlinarith only [hG0Lo, hG0Hi]
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hQuad, hQ0]
  set α : ℚ := t2 * (2 - g0)
  have hAlphaLo : 149 / 100 ≤ α := by dsimp only [α]; nlinarith only [hT2Lo, hG0Hi]
  have hAlphaHi : α ≤ 201 / 100 := by dsimp only [α]; nlinarith only [hT2Lo, hT2Hi, hG0Lo, hG0Hi]
  have hGp2Tgt : td2 * j2 * (g0 * (2 - g0)) = α * X2 := by
    dsimp only [α, t2, X2]
    have h : rSignV * td2 * (2 - g0) * (rSignV * j2 * g0) =
        (rSignV * rSignV) * (td2 * j2 * (g0 * (2 - g0))) := by ring
    rw [h, hSqR]; ring
  set gp2x : ℚ := td2 * j2x * e2
  have hGp2Err : |gp2x - α * X2| ≤ 19 / 1000000 := by
    dsimp only [gp2x]; rw [← hGp2Tgt]
    have hEq : td2 * j2x * e2 - td2 * j2 * (g0 * (2 - g0)) =
        td2 * ((j2x - j2) * e2 + j2 * (e2 - g0 * (2 - g0))) := by ring
    rw [hEq, abs_mul]
    have hTri := abs_add_le ((j2x - j2) * e2) (j2 * (e2 - g0 * (2 - g0)))
    rw [abs_mul, abs_mul] at hTri
    have hA1 := mul_le_mul hJ2E hE2B (abs_nonneg e2) (by norm_num)
    have hA2 := mul_le_mul hJ2B hE2 (abs_nonneg _) (by norm_num)
    have hIn : |(j2x - j2) * e2 + j2 * (e2 - g0 * (2 - g0))| ≤ 18 / 1000000 := by
      linarith only [hTri, hA1, hA2]
    exact (mul_le_mul hTd2Abs hIn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX2P2Base : (1 / 20) * (X2 * X1) / (a + 1 / 10000) +
      (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) -
      (133 / 100000) * b - (12 / 10000000) * b / (a + 1 / 10000) -
      (19 / 20000000) * b / (v2 + 1 / 10000) ≤ X2 * p2 := by
    have hM1 := mul_le_mul_of_nonneg_left hP1Div hBNN
    rw [← hBX2, ← abs_mul] at hM1
    have h1 := (abs_le.mp hM1).1; rw [hBX2, mul_add] at h1
    have hM2 := mul_le_mul_of_nonneg_left hStpA hBNN
    rw [← hBX2, ← abs_mul] at hM2
    have h2 := (abs_le.mp hM2).1; rw [hBX2] at h2
    have hM3 := mul_le_mul_of_nonneg_left hP2E hBNN
    rw [← hBX2, ← abs_mul] at hM3
    have h3 := (abs_le.mp hM3).1; rw [hBX2] at h3
    have hM4 := mul_le_mul_of_nonneg_left hGp2Err hBNN
    rw [← hBX2, ← abs_mul] at hM4
    have h4 := (abs_le.mp hM4).1; rw [hBX2] at h4
    have hX2Sq : X2 * (α * X2) = α * b ^ 2 := by
      have hSq : X2 * X2 = b ^ 2 := by rw [← hBX2, ← sq, sq_abs]
      rw [show X2 * (α * X2) = α * (X2 * X2) by ring, hSq]
    have hGp2Lo : α * b ^ 2 - (19 / 1000000) * b ≤ X2 * gp2x := by
      rw [mul_sub, hX2Sq] at h4; linarith only [h4]
    have hDiv2 : (1 / 20) * α * b ^ 2 / (v2 + 1 / 10000) -
        (19 / 20000000) * b / (v2 + 1 / 10000) ≤
        X2 * ((1 / 20) * gp2x / (v2 + 1 / 10000)) := by
      rw [show X2 * ((1 / 20) * gp2x / (v2 + 1 / 10000)) =
        (1 / 20) * (X2 * gp2x) / (v2 + 1 / 10000) by ring, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [hGp2Lo]) hD2.le
    have hEq1 : X2 * ((1 / 20) * X1 / (a + 1 / 10000)) =
        (1 / 20) * (X2 * X1) / (a + 1 / 10000) := by ring
    have hEqF1 : b * ((12 / 10000000) / (a + 1 / 10000)) =
        (12 / 10000000) * b / (a + 1 / 10000) := by ring
    rw [mul_sub, hEq1, hEqF1] at h1
    linarith only [h1, h2, h3, hDiv2,
      show X2 * (stp2 - (1 / 20) * gp2x / (v2 + 1 / 10000)) =
        X2 * stp2 - X2 * ((1 / 20) * gp2x / (v2 + 1 / 10000)) by ring,
      show X2 * (p2 - (p1 + stp2)) = X2 * p2 - (X2 * p1 + X2 * stp2) by ring]
  have hErrB2 : (19 / 20000000) * b / (v2 + 1 / 10000) ≤ 8 / 10000000 := by
    have hAbsG2 : α * b - 19 / 1000000 ≤ |gp2x| := by
      have h1 := abs_sub_abs_le_abs_sub (α * X2) gp2x
      rw [abs_sub_comm, abs_mul, hBX2, abs_of_nonneg (by linarith only [hAlphaLo])] at h1
      linarith only [h1, hGp2Err]
    have hV2B : α * b - 20 / 1000000 ≤ v2 := by linarith only [hAbsG2, hV2Lo]
    rw [div_le_iff₀ hD2]
    nlinarith only [hV2B, hV20, hAlphaLo, hBNN]
  have hV2Up : v2 ≤ max (a + 3 / 100000) (α * b + 20 / 1000000) := by
    have hV1U : v1 ≤ a + 3 / 100000 := by rw [hAX1] at hV1E; linarith only [(abs_le.mp hV1E).2]
    have hG2U : |gp2x| + 1 / 1000000 ≤ α * b + 20 / 1000000 := by
      have h1 := abs_sub_abs_le_abs_sub gp2x (α * X2)
      have hAbsT : |α * X2| = α * b := by
        rw [abs_mul, hBX2, abs_of_nonneg (by linarith only [hAlphaLo])]
      rw [hAbsT] at h1
      linarith only [h1, hGp2Err]
    exact hV2Hi.trans (max_le_max hV1U hG2U)
  exact ⟨hJ1Part, hJ1B, hJ12Sum, hAlphaLo, hX2P2Base, hErrB2, hV2Up⟩

end AcornVerif.V2.CsluPerceivingSteps
