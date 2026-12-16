module

public import AcornVerif.V2.CsluPerceivingRepPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open AcornVerif.V2.CsluPerceiving

theorem perc_t2_wv_odd_sum (rSignV oddC oddM g0 c td2 j2x eC eM wc1 wm1 wc2 wm2 stpC stpM
    vC vM : ℚ)
    (hRs : |rSignV| = 1) (hC : |oddC| ≤ 283 / 10000) (hM : |oddM| ≤ 283 / 10000)
    (hG0Lo : 7 / 1000 ≤ g0) (hG0Hi : g0 ≤ 1 / 2) (hCLo : 76 / 100 ≤ c) (hCHi : c ≤ 77 / 100)
    (hT2Lo : 994 / 1000 ≤ rSignV * td2) (hT2Hi : rSignV * td2 ≤ 1001 / 1000)
    (hJ2E : |j2x - (oddC - oddM)| ≤ 2 / 100000)
    (hEC : |eC - (-(g0 * g0 * c))| ≤ 5 / 100000)
    (hEM : |eM - g0 * (2 - g0) * c| ≤ 5 / 100000)
    (hWC1B : |wc1| ≤ 502 / 10000) (hWM1B : |wm1| ≤ 502 / 10000)
    (hSym : |wc1 - wm1| ≤ 2 / 1000000)
    (hWC1A : let gp1 := rSignV * (oddC + oddM) * (g0 * c)
      (|gp1| + 1 / 10000) * |wc1 - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) + 12 / 10000000)
    (hWM1A : let gp1 := rSignV * (oddC + oddM) * (g0 * c)
      (|gp1| + 1 / 10000) * |wm1 - (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
        (92 / 100000) * (|gp1| + 1 / 10000) + 12 / 10000000)
    (hWC2E : |wc2 - (wc1 + stpC)| ≤ 1 / 1000000) (hWM2E : |wm2 - (wm1 + stpM)| ≤ 1 / 1000000)
    (hStpCB : |stpC| ≤ 501 / 10000) (hStpMB : |stpM| ≤ 501 / 10000)
    (hVC0 : 0 ≤ vC) (hVM0 : 0 ≤ vM)
    (hVCLo : |td2 * j2x * eC| - 1 / 1000000 ≤ vC)
    (hStpCA : |stpC - (1 / 20) * (td2 * j2x * eC) / (vC + 1 / 10000)| ≤ 4 / 10000)
    (hStpMA : |stpM - (1 / 20) * (td2 * j2x * eM) / (vM + 1 / 10000)| ≤ 4 / 10000) :
    let j1 := oddC + oddM;
    |wc2 + wm2| ≤ 156 / 1000 ∧
    |-wc2 + wm2| ≤ 101 / 1000 ∧
    -(26 / 10000) * (|j1| * g0 * c) - 6 / 1000000 ≤
      rSignV * j1 * g0 * c * (wc2 + wm2) := by
  dsimp only at hWC1A hWM1A ⊢
  set j1 : ℚ := oddC + oddM
  set j2 : ℚ := oddC - oddM
  set X1 : ℚ := rSignV * j1 * (g0 * c)
  set X2 : ℚ := rSignV * j2 * (g0 * c)
  set a : ℚ := |j1| * g0 * c
  set b : ℚ := |j2| * g0 * c
  set t2 : ℚ := rSignV * td2
  set gC : ℚ := td2 * j2x * eC
  set gM : ℚ := td2 * j2x * eM
  have hG0Pos : 0 < g0 := by linarith only [hG0Lo]
  have hCPos : 0 < c := by linarith only [hCLo]
  have hAX1 : |X1| = a := by
    dsimp only [X1, a]; rw [abs_mul, abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos,
      abs_of_pos hCPos]; ring
  have hBX2 : |X2| = b := by
    dsimp only [X2, b]; rw [abs_mul, abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos,
      abs_of_pos hCPos]; ring
  have hANN : 0 ≤ a := mul_nonneg (mul_nonneg (abs_nonneg j1) hG0Pos.le) hCPos.le
  have hBNN : 0 ≤ b := mul_nonneg (mul_nonneg (abs_nonneg j2) hG0Pos.le) hCPos.le
  have hD1 : 0 < a + 1 / 10000 := by linarith only [hANN]
  have hDC : 0 < vC + 1 / 10000 := by linarith only [hVC0]
  have hDM : 0 < vM + 1 / 10000 := by linarith only [hVM0]
  have hTd2Abs : |td2| ≤ 101 / 100 := by
    have h1 : |t2| = |td2| := by dsimp only [t2]; rw [abs_mul, hRs, one_mul]
    rw [← h1, abs_le]; constructor <;> linarith only [hT2Lo, hT2Hi]
  have hSqR : rSignV * rSignV = 1 := by
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hRs with h | h <;> rw [h] <;> norm_num
  have hJ2B : |j2| ≤ 566 / 10000 := by
    have h1 := abs_le.mp hC; have h2 := abs_le.mp hM
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hECB : |eC| ≤ 2 / 10 := by
    have h1 := abs_le.mp hEC
    have hG2 : g0 * g0 * c ≤ 193 / 1000 := by nlinarith only [hG0Lo, hG0Hi, hCLo, hCHi]
    have hG20 : 0 ≤ g0 * g0 * c := by nlinarith only [hG0Lo, hCLo]
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hG2, hG20]
  have hEMB : |eM| ≤ 6 / 10 := by
    have h1 := abs_le.mp hEM
    have hG2 : g0 * (2 - g0) * c ≤ 58 / 100 := by
      have hQ : g0 * (2 - g0) ≤ 3 / 4 := by nlinarith only [hG0Lo, hG0Hi, sq_nonneg (g0 - 1 / 2)]
      nlinarith only [hQ, hCLo, hCHi, hG0Lo, hG0Hi]
    have hG20 : 0 ≤ g0 * (2 - g0) * c := mul_nonneg (by nlinarith only [hG0Lo, hG0Hi]) hCPos.le
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hG2, hG20]
  have hGCTgt : td2 * j2 * (-(g0 * g0 * c)) = -(t2 * g0) * X2 := by
    dsimp only [t2, X2]
    have h : -(rSignV * td2 * g0) * (rSignV * j2 * (g0 * c)) =
        -(rSignV * rSignV) * (td2 * j2 * (g0 * g0 * c)) := by ring
    rw [h, hSqR]; ring
  have hGMTgt : td2 * j2 * (g0 * (2 - g0) * c) = (t2 * (2 - g0)) * X2 := by
    dsimp only [t2, X2]
    have h : rSignV * td2 * (2 - g0) * (rSignV * j2 * (g0 * c)) =
        (rSignV * rSignV) * (td2 * j2 * (g0 * (2 - g0) * c)) := by ring
    rw [h, hSqR]; ring
  have hGCErr : |gC - (-(t2 * g0) * X2)| ≤ 7 / 1000000 := by
    dsimp only [gC]; rw [← hGCTgt]
    have hEq : td2 * j2x * eC - td2 * j2 * (-(g0 * g0 * c)) =
        td2 * ((j2x - j2) * eC + j2 * (eC - (-(g0 * g0 * c)))) := by ring
    rw [hEq, abs_mul]
    have hTri := abs_add_le ((j2x - j2) * eC) (j2 * (eC - (-(g0 * g0 * c))))
    rw [abs_mul, abs_mul] at hTri
    have hA1 := mul_le_mul hJ2E hECB (abs_nonneg eC) (by norm_num)
    have hA2 := mul_le_mul hJ2B hEC (abs_nonneg _) (by norm_num)
    have hIn : |(j2x - j2) * eC + j2 * (eC - -(g0 * g0 * c))| ≤ 69 / 10000000 := by
      linarith only [hTri, hA1, hA2]
    exact (mul_le_mul hTd2Abs hIn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hGMErr : |gM - (t2 * (2 - g0)) * X2| ≤ 15 / 1000000 := by
    dsimp only [gM]; rw [← hGMTgt]
    have hEq : td2 * j2x * eM - td2 * j2 * (g0 * (2 - g0) * c) =
        td2 * ((j2x - j2) * eM + j2 * (eM - g0 * (2 - g0) * c)) := by ring
    rw [hEq, abs_mul]
    have hTri := abs_add_le ((j2x - j2) * eM) (j2 * (eM - g0 * (2 - g0) * c))
    rw [abs_mul, abs_mul] at hTri
    have hA1 := mul_le_mul hJ2E hEMB (abs_nonneg eM) (by norm_num)
    have hA2 := mul_le_mul hJ2B hEM (abs_nonneg _) (by norm_num)
    have hIn : |(j2x - j2) * eM + j2 * (eM - g0 * (2 - g0) * c)| ≤ 1485 / 100000000 := by
      linarith only [hTri, hA1, hA2]
    exact (mul_le_mul hTd2Abs hIn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hAlphaLo : 149 / 100 ≤ t2 * (2 - g0) := by nlinarith only [hT2Lo, hG0Hi]
  have hAlphaHi : t2 * (2 - g0) ≤ 201 / 100 := by nlinarith only [hT2Lo, hT2Hi, hG0Lo, hG0Hi]
  have hStpSum : |stpC + stpM| ≤ 548 / 10000 := by
    set qC : ℚ := (1 / 20) * gC / (vC + 1 / 10000)
    set qM : ℚ := (1 / 20) * gM / (vM + 1 / 10000)
    have hQCB : |qC| ≤ 1 / 20 := by
      dsimp only [qC]
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), abs_of_pos hDC,
        div_le_iff₀ hDC]
      linarith only [hVCLo]
    have hQMB : |qM| ≤ 505 / 10000 := by
      have h1 := abs_le.mp hStpMA; have h2 := abs_le.mp hStpMB
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hQSum : |qC + qM| ≤ 540 / 10000 := by
      by_cases hOpp : gC * gM ≤ 0
      · have hQOpp : qC * qM ≤ 0 := by
          dsimp only [qC, qM]
          rw [div_mul_div_comm]
          have hNum : (1 / 20) * gC * ((1 / 20) * gM) = (1 / 400) * (gC * gM) := by ring
          rw [hNum]; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hOpp])
            (mul_pos hDC hDM).le
        have hSq : (qC + qM) ^ 2 ≤ (505 / 10000 : ℚ) ^ 2 := by
          have h1 : qC ^ 2 ≤ (505 / 10000 : ℚ) ^ 2 := by nlinarith only [abs_le.mp hQCB]
          have h2 : qM ^ 2 ≤ (505 / 10000 : ℚ) ^ 2 := by nlinarith only [abs_le.mp hQMB]
          nlinarith only [h1, h2, hQOpp]
        have hA : |qC + qM| ≤ 505 / 10000 :=
          abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hSq]) (by norm_num))
        exact hA.trans (by norm_num)
      · push Not at hOpp
        by_cases hCSmall : |gC| ≤ 7 / 1000000
        · have hQCS : |qC| ≤ 35 / 10000 := by
            dsimp only [qC]
            rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), abs_of_pos hDC,
              div_le_iff₀ hDC]
            linarith only [hCSmall, hVC0]
          have h1 := abs_le.mp hQCS; have h2 := abs_le.mp hQMB
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
        · push Not at hCSmall
          have hSameSign : gC * (-(t2 * g0) * X2) > 0 := by
            have hE := abs_le.mp hGCErr
            by_cases hP : 0 ≤ gC
            · rw [abs_of_nonneg hP] at hCSmall
              have hPos2 : 0 < -(t2 * g0) * X2 := by linarith only [hE.2, hCSmall]
              nlinarith only [hP, hCSmall, hPos2]
            · push Not at hP; rw [abs_of_neg hP] at hCSmall
              have hNeg2 : -(t2 * g0) * X2 < 0 := by linarith only [hE.1, hCSmall]
              nlinarith only [hP, hCSmall, hNeg2]
          have hOppM : gM * ((t2 * (2 - g0)) * X2) < 0 := by
            have hT2G0 : 0 < t2 * g0 := by nlinarith only [hT2Lo, hG0Lo]
            have hT22G : 0 < t2 * (2 - g0) := by linarith only [hAlphaLo]
            have hProd : (gC * gM) * (-(t2 * g0) * X2) * ((t2 * (2 - g0)) * X2) =
                (gC * (-(t2 * g0) * X2)) * (gM * ((t2 * (2 - g0)) * X2)) := by ring
            have hT2Prod : 0 < (t2 * g0) * (t2 * (2 - g0)) := mul_pos hT2G0 hT22G
            have hLHS : (gC * gM) * (-(t2 * g0) * X2) * ((t2 * (2 - g0)) * X2) ≤ 0 := by
              have hEq : (-(t2 * g0) * X2) * ((t2 * (2 - g0)) * X2) =
                  -((t2 * g0) * (t2 * (2 - g0))) * X2 ^ 2 := by ring
              rw [mul_assoc, hEq]
              have hNegF : -((t2 * g0) * (t2 * (2 - g0))) * X2 ^ 2 ≤ 0 := by
                nlinarith only [hT2Prod, sq_nonneg X2]
              nlinarith only [hOpp, hNegF]
            have hNotPos : ¬ (0 ≤ gM * ((t2 * (2 - g0)) * X2)) := by
              intro hGe
              have hNonneg : 0 ≤ (gC * (-(t2 * g0) * X2)) * (gM * ((t2 * (2 - g0)) * X2)) :=
                mul_nonneg hSameSign.le hGe
              have hZero : (gC * (-(t2 * g0) * X2)) * (gM * ((t2 * (2 - g0)) * X2)) = 0 :=
                le_antisymm (hProd ▸ hLHS) hNonneg
              have hGMZ : gM * ((t2 * (2 - g0)) * X2) = 0 :=
                (mul_eq_zero.mp hZero).resolve_left hSameSign.ne'
              rcases mul_eq_zero.mp hGMZ with hM0 | hX0
              · rw [hM0, mul_zero] at hOpp; exact lt_irrefl 0 hOpp
              · have hX20 : X2 = 0 := (mul_eq_zero.mp hX0).resolve_left hT22G.ne'
                rw [hX20, mul_zero, mul_zero] at hSameSign; exact lt_irrefl 0 hSameSign
            exact lt_of_not_ge hNotPos
          have hMSmall : |gM| ≤ 15 / 1000000 ∧ |t2 * (2 - g0) * X2| ≤ 15 / 1000000 := by
            have hE := abs_le.mp hGMErr
            by_cases hP : 0 ≤ gM
            · have hNeg2 : (t2 * (2 - g0)) * X2 ≤ 0 := by nlinarith only [hP, hOppM]
              rw [abs_of_nonneg hP, abs_of_nonpos hNeg2]
              exact ⟨by linarith only [hE.2, hNeg2], by linarith only [hE.2, hP]⟩
            · push Not at hP
              have hPos2 : 0 ≤ (t2 * (2 - g0)) * X2 := by nlinarith only [hP, hOppM]
              rw [abs_of_neg hP, abs_of_nonneg hPos2]
              exact ⟨by linarith only [hE.1, hPos2], by linarith only [hE.1, hP]⟩
          have hX2S : b ≤ 11 / 1000000 := by
            have h1 := hMSmall.2
            rw [abs_mul, hBX2, abs_of_nonneg (by linarith only [hAlphaLo])] at h1
            nlinarith only [h1, hAlphaLo, hBNN]
          have hGCB2 : |gC| ≤ 13 / 1000000 := by
            have hE := abs_le.mp hGCErr
            have hT : |-(t2 * g0) * X2| ≤ 6 / 1000000 := by
              rw [abs_mul, abs_neg, hBX2, abs_of_nonneg (by nlinarith only [hT2Lo, hG0Lo])]
              have hTG : t2 * g0 ≤ 51 / 100 := by nlinarith only [hT2Lo, hT2Hi, hG0Lo, hG0Hi]
              nlinarith only [hTG, hX2S, hBNN]
            have hT' := abs_le.mp hT
            rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hT'.1, hT'.2]
          have hQCS2 : |qC| ≤ 65 / 10000 := by
            dsimp only [qC]
            rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), abs_of_pos hDC,
              div_le_iff₀ hDC]
            linarith only [hGCB2, hVC0]
          have hQMS : |qM| ≤ 75 / 10000 := by
            dsimp only [qM]
            rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20), abs_of_pos hDM,
              div_le_iff₀ hDM]
            linarith only [hMSmall.1, hVM0]
          have h1 := abs_le.mp hQCS2; have h2 := abs_le.mp hQMS
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have h1 := abs_le.mp hStpCA; have h2 := abs_le.mp hStpMA; have h3 := abs_le.mp hQSum
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hBndSum : |wc2 + wm2| ≤ 156 / 1000 := by
    have h1 := abs_le.mp hWC2E; have h2 := abs_le.mp hWM2E
    have h3 := abs_le.mp hWC1B; have h4 := abs_le.mp hWM1B; have h5 := abs_le.mp hStpSum
    rw [abs_le]; constructor <;>
      linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hBndDiff : |-wc2 + wm2| ≤ 101 / 1000 := by
    have h1 := abs_le.mp hWC2E; have h2 := abs_le.mp hWM2E
    have h3 := abs_le.mp hSym; have h4 := abs_le.mp hStpCB; have h5 := abs_le.mp hStpMB
    rw [abs_le]; constructor <;>
      linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hJ1Part : -(26 / 10000) * a - 6 / 1000000 ≤ X1 * (wc2 + wm2) := by
    have hDivC : |wc1 - (1 / 20) * X1 / (a + 1 / 10000)| ≤
        92 / 100000 + (12 / 10000000) / (a + 1 / 10000) := by
      rw [hAX1] at hWC1A
      have hEq : (a + 1 / 10000) * (92 / 100000 + (12 / 10000000) / (a + 1 / 10000)) =
          (92 / 100000) * (a + 1 / 10000) + 12 / 10000000 := by field_simp [hD1.ne']
      nlinarith only [hWC1A, hEq, hD1]
    have hDivM : |wm1 - (1 / 20) * X1 / (a + 1 / 10000)| ≤
        92 / 100000 + (12 / 10000000) / (a + 1 / 10000) := by
      rw [hAX1] at hWM1A
      have hEq : (a + 1 / 10000) * (92 / 100000 + (12 / 10000000) / (a + 1 / 10000)) =
          (92 / 100000) * (a + 1 / 10000) + 12 / 10000000 := by field_simp [hD1.ne']
      nlinarith only [hWM1A, hEq, hD1]
    have hM1 := mul_le_mul_of_nonneg_left hDivC hANN
    have hM2 := mul_le_mul_of_nonneg_left hDivM hANN
    rw [← hAX1, ← abs_mul] at hM1 hM2
    have h1 := (abs_le.mp hM1).1; have h2 := (abs_le.mp hM2).1
    rw [hAX1, mul_add] at h1 h2
    have hX1Sq : X1 * ((1 / 20) * X1 / (a + 1 / 10000)) = (1 / 20) * a ^ 2 / (a + 1 / 10000) := by
      have hSq : X1 * X1 = a ^ 2 := by rw [← hAX1, ← sq, sq_abs]
      rw [show X1 * ((1 / 20) * X1 / (a + 1 / 10000)) = (1 / 20) * (X1 * X1) / (a + 1 / 10000)
        by ring, hSq]
    have hF1 : a * ((12 / 10000000) / (a + 1 / 10000)) ≤ 12 / 10000000 := by
      rw [← mul_div_assoc, div_le_iff₀ hD1]; linarith only [hANN]
    rw [mul_sub, hX1Sq] at h1 h2
    have hSum1Lo : (1 / 10) * a ^ 2 / (a + 1 / 10000) - (184 / 100000) * a - 24 / 10000000 ≤
        X1 * (wc1 + wm1) := by
      have hEq : X1 * (wc1 + wm1) = X1 * wc1 + X1 * wm1 := by ring
      have h20 : (1 / 20) * a ^ 2 / (a + 1 / 10000) + (1 / 20) * a ^ 2 / (a + 1 / 10000) =
          (1 / 10) * a ^ 2 / (a + 1 / 10000) := by ring
      linarith only [h1, h2, hF1, hEq, h20]
    have hStpLo : -(55 / 1000) * a ≤ X1 * (wc2 + wm2 - (wc1 + wm1)) := by
      have hD : |wc2 + wm2 - (wc1 + wm1)| ≤ 55 / 1000 := by
        have hA := abs_le.mp hWC2E; have hB := abs_le.mp hWM2E; have hS := abs_le.mp hStpSum
        rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2, hS.1, hS.2]
      have hMp := mul_le_mul_of_nonneg_left hD hANN
      rw [← hAX1, ← abs_mul] at hMp
      have := (abs_le.mp hMp).1; rw [hAX1] at this; linarith only [this]
    have hQuad : -2 / 1000000 ≤ (1 / 10) * a ^ 2 / (a + 1 / 10000) - (55 / 1000) * a := by
      have hEq : (1 / 10) * a ^ 2 / (a + 1 / 10000) - (55 / 1000) * a + 2 / 1000000 =
          ((45 / 1000) * a ^ 2 - (35 / 10000000) * a + 2 / 10000000000) / (a + 1 / 10000) := by
        field_simp [hD1.ne']; ring
      have hNum : 0 ≤ (45 / 1000) * a ^ 2 - (35 / 10000000) * a + 2 / 10000000000 := by
        nlinarith only [sq_nonneg (a - 39 / 1000000)]
      have hQ := div_nonneg hNum hD1.le
      rw [← hEq] at hQ; linarith only [hQ]
    linarith only [hSum1Lo, hStpLo, hQuad, hANN,
      show X1 * (wc2 + wm2) = X1 * (wc1 + wm1) + X1 * (wc2 + wm2 - (wc1 + wm1)) by ring]
  exact ⟨hBndSum, hBndDiff, by
    have hEq : rSignV * j1 * g0 * c * (wc2 + wm2) = X1 * (wc2 + wm2) := by dsimp only [X1]; ring
    rw [hEq]; exact hJ1Part⟩

end AcornVerif.V2.CsluPerceivingSteps
