module

public import AcornVerif.V2.CsluPerceivingRepPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open AcornVerif.V2.CsluPerceiving

theorem perc_t2_wv_odd_j2 (rSignV oddC oddM g0 c td2 j2x eC eM wc1 wm1 v1 wc2 wm2 stpC stpM
    vC vM : ℚ)
    (hRs : |rSignV| = 1) (hC : |oddC| ≤ 283 / 10000) (hM : |oddM| ≤ 283 / 10000)
    (hG0Lo : 7 / 1000 ≤ g0) (hG0Hi : g0 ≤ 1 / 2) (hCLo : 76 / 100 ≤ c) (hCHi : c ≤ 77 / 100)
    (hT2Lo : 994 / 1000 ≤ rSignV * td2) (hT2Hi : rSignV * td2 ≤ 1001 / 1000)
    (hJ2E : |j2x - (oddC - oddM)| ≤ 2 / 100000)
    (hEC : |eC - (-(g0 * g0 * c))| ≤ 5 / 100000)
    (hEM : |eM - g0 * (2 - g0) * c| ≤ 5 / 100000)
    (hSym : |wc1 - wm1| ≤ 2 / 1000000)
    (hWC2E : |wc2 - (wc1 + stpC)| ≤ 1 / 1000000) (hWM2E : |wm2 - (wm1 + stpM)| ≤ 1 / 1000000)
    (hVC0 : 0 ≤ vC) (hVM0 : 0 ≤ vM)
    (hVCDec : 1 / 1000000 ≤ v1 → (97 / 100) * v1 ≤ vC)
    (hVMHi : vM ≤ max v1 (|td2 * j2x * eM| + 1 / 1000000))
    (hStpCA : |stpC - (1 / 20) * (td2 * j2x * eC) / (vC + 1 / 10000)| ≤ 4 / 10000)
    (hStpMA : |stpM - (1 / 20) * (td2 * j2x * eM) / (vM + 1 / 10000)| ≤ 4 / 10000) :
    let j2 := oddC - oddM;
    -(10 / 10000) * (|j2| * g0 * c) - 2 / 1000000 ≤
      rSignV * j2 * g0 * c * (-wc2 + wm2) := by
  dsimp only
  set j2 : ℚ := oddC - oddM
  set X2 : ℚ := rSignV * j2 * (g0 * c)
  set b : ℚ := |j2| * g0 * c
  set t2 : ℚ := rSignV * td2
  set gC : ℚ := td2 * j2x * eC
  set gM : ℚ := td2 * j2x * eM
  have hG0Pos : 0 < g0 := by linarith only [hG0Lo]
  have hCPos : 0 < c := by linarith only [hCLo]
  have hBX2 : |X2| = b := by
    dsimp only [X2, b]; rw [abs_mul, abs_mul, abs_mul, hRs, one_mul, abs_of_pos hG0Pos,
      abs_of_pos hCPos]; ring
  have hBNN : 0 ≤ b := mul_nonneg (mul_nonneg (abs_nonneg j2) hG0Pos.le) hCPos.le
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
  have hJ2Part : -(10 / 10000) * b - 2 / 1000000 ≤ X2 * (-wc2 + wm2) := by
    have hBaseErr : -(804 / 1000000) * b ≤
        X2 * (-wc2 + wm2) - X2 * (-(1 / 20) * gC / (vC + 1 / 10000) +
          (1 / 20) * gM / (vM + 1 / 10000)) := by
      have hDiff : |(-wc2 + wm2) - (-(1 / 20) * gC / (vC + 1 / 10000) +
          (1 / 20) * gM / (vM + 1 / 10000))| ≤ 804 / 1000000 := by
        have h1 := abs_le.mp hWC2E; have h2 := abs_le.mp hWM2E
        have h3 := abs_le.mp hSym; have h4 := abs_le.mp hStpCA; have h5 := abs_le.mp hStpMA
        have hNegDiv : -(1 / 20) * gC / (vC + 1 / 10000) =
            -((1 / 20) * gC / (vC + 1 / 10000)) := by ring
        rw [hNegDiv, abs_le]; constructor <;>
          linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
      have hM := mul_le_mul_of_nonneg_left hDiff hBNN
      rw [← hBX2, ← abs_mul] at hM
      have := (abs_le.mp hM).1; rw [hBX2] at this
      linarith only [this, show X2 * ((-wc2 + wm2) - (-(1 / 20) * gC / (vC + 1 / 10000) +
          (1 / 20) * gM / (vM + 1 / 10000))) =
        X2 * (-wc2 + wm2) - X2 * (-(1 / 20) * gC / (vC + 1 / 10000) +
          (1 / 20) * gM / (vM + 1 / 10000)) by ring]
    have hX2Sq : X2 * X2 = b ^ 2 := by rw [← hBX2, ← sq, sq_abs]
    have hCLo : (t2 * g0) * b ^ 2 - (7 / 1000000) * b ≤ -(X2 * gC) := by
      have hM := mul_le_mul_of_nonneg_left hGCErr hBNN
      rw [← hBX2, ← abs_mul] at hM
      have h1 := (abs_le.mp hM).2; rw [hBX2] at h1
      have hEq : X2 * (gC - -(t2 * g0) * X2) = X2 * gC + (t2 * g0) * b ^ 2 := by
        have hId : X2 * (gC - -(t2 * g0) * X2) = X2 * gC + (t2 * g0) * (X2 * X2) := by ring
        rw [hId, hX2Sq]
      rw [hEq] at h1; linarith only [h1]
    have hMLo : (t2 * (2 - g0)) * b ^ 2 - (15 / 1000000) * b ≤ X2 * gM := by
      have hM := mul_le_mul_of_nonneg_left hGMErr hBNN
      rw [← hBX2, ← abs_mul] at hM
      have h1 := (abs_le.mp hM).1; rw [hBX2] at h1
      have hEq : X2 * (gM - t2 * (2 - g0) * X2) = X2 * gM - (t2 * (2 - g0)) * b ^ 2 := by
        have hId : X2 * (gM - t2 * (2 - g0) * X2) = X2 * gM - (t2 * (2 - g0)) * (X2 * X2) := by ring
        rw [hId, hX2Sq]
      rw [hEq] at h1; linarith only [h1]
    have hPrLo : -(2 / 1000000) ≤ X2 * (-(1 / 20) * gC / (vC + 1 / 10000) +
        (1 / 20) * gM / (vM + 1 / 10000)) := by
      have hRewrite : X2 * (-(1 / 20) * gC / (vC + 1 / 10000) +
          (1 / 20) * gM / (vM + 1 / 10000)) =
          (1 / 20) * (-(X2 * gC)) / (vC + 1 / 10000) + (1 / 20) * (X2 * gM) / (vM + 1 / 10000) := by
        ring
      rw [hRewrite]
      have hT1 : (1 / 20) * ((t2 * g0) * b ^ 2 - (7 / 1000000) * b) / (vC + 1 / 10000) ≤
          (1 / 20) * (-(X2 * gC)) / (vC + 1 / 10000) :=
        div_le_div_of_nonneg_right (by linarith only [hCLo]) hDC.le
      have hT2 : (1 / 20) * ((t2 * (2 - g0)) * b ^ 2 - (15 / 1000000) * b) / (vM + 1 / 10000) ≤
          (1 / 20) * (X2 * gM) / (vM + 1 / 10000) :=
        div_le_div_of_nonneg_right (by linarith only [hMLo]) hDM.le
      have hTG0 : 0 ≤ t2 * g0 := by nlinarith only [hT2Lo, hG0Lo]
      by_cases hBSmall : b ≤ 15 / 100000
      · have hC1 : -(7 / 20000000) * b / (vC + 1 / 10000) ≥ -(6 / 10000000) := by
          have h1 : (7 / 20000000) * b / (vC + 1 / 10000) ≤ 6 / 10000000 := by
            rw [div_le_iff₀ hDC]; linarith only [hBSmall, hVC0]
          linarith only [h1, show -(7 / 20000000) * b / (vC + 1 / 10000) =
            -((7 / 20000000) * b / (vC + 1 / 10000)) by ring]
        have hM1 : -(15 / 20000000) * b / (vM + 1 / 10000) ≥ -(12 / 10000000) := by
          have h1 : (15 / 20000000) * b / (vM + 1 / 10000) ≤ 12 / 10000000 := by
            rw [div_le_iff₀ hDM]; linarith only [hBSmall, hVM0]
          linarith only [h1, show -(15 / 20000000) * b / (vM + 1 / 10000) =
            -((15 / 20000000) * b / (vM + 1 / 10000)) by ring]
        have hP1 : 0 ≤ (1 / 20) * (t2 * g0) * b ^ 2 / (vC + 1 / 10000) :=
          div_nonneg (by nlinarith only [hTG0, sq_nonneg b]) hDC.le
        have hP2 : 0 ≤ (1 / 20) * (t2 * (2 - g0)) * b ^ 2 / (vM + 1 / 10000) :=
          div_nonneg (by nlinarith only [hAlphaLo, sq_nonneg b]) hDM.le
        have hSpC : (1 / 20) * ((t2 * g0) * b ^ 2 - (7 / 1000000) * b) / (vC + 1 / 10000) =
            (1 / 20) * (t2 * g0) * b ^ 2 / (vC + 1 / 10000) +
            -(7 / 20000000) * b / (vC + 1 / 10000) := by ring
        have hSpM : (1 / 20) * ((t2 * (2 - g0)) * b ^ 2 - (15 / 1000000) * b) / (vM + 1 / 10000) =
            (1 / 20) * (t2 * (2 - g0)) * b ^ 2 / (vM + 1 / 10000) +
            -(15 / 20000000) * b / (vM + 1 / 10000) := by ring
        rw [hSpC] at hT1; rw [hSpM] at hT2
        linarith only [hT1, hT2, hC1, hM1, hP1, hP2]
      · push Not at hBSmall
        have hGMUp : |gM| + 1 / 1000000 ≤ (201 / 100) * b + 16 / 1000000 := by
          have h1 := abs_sub_abs_le_abs_sub gM ((t2 * (2 - g0)) * X2)
          have hAbsT : |(t2 * (2 - g0)) * X2| = t2 * (2 - g0) * b := by
            rw [abs_mul, hBX2, abs_of_nonneg (by linarith only [hAlphaLo])]
          rw [hAbsT] at h1
          nlinarith only [h1, hGMErr, hAlphaHi, hBNN]
        have hMNumPos : (139 / 100) * b ^ 2 ≤ (t2 * (2 - g0)) * b ^ 2 - (15 / 1000000) * b := by
          nlinarith only [hAlphaLo, hBSmall, hBNN]
        have hCNumLo : -(7 / 1000000) * b ≤ (t2 * g0) * b ^ 2 - (7 / 1000000) * b := by
          nlinarith only [hTG0, sq_nonneg b]
        by_cases hV1Big : (201 / 100) * b + 16 / 1000000 ≤ v1
        · have hVMLe : vM ≤ v1 := hVMHi.trans (max_le le_rfl (hGMUp.trans hV1Big))
          have hVCGe : (97 / 100) * v1 ≤ vC := hVCDec (by linarith only [hV1Big, hBSmall])
          have hDMRel : vM + 1 / 10000 ≤ (100 / 97) * (vC + 1 / 10000) := by
            linarith only [hVMLe, hVCGe]
          have hMOverC : (1 / 20) * ((97 / 100) * (139 / 100) * b ^ 2) / (vC + 1 / 10000) ≤
              (1 / 20) * ((139 / 100) * b ^ 2) / (vM + 1 / 10000) := by
            have h1 := div_le_div_of_nonneg_left
              (show 0 ≤ (1 / 20) * ((139 / 100) * b ^ 2) by nlinarith only [sq_nonneg b])
              hDM hDMRel
            have hEq : (1 / 20) * ((139 / 100) * b ^ 2) / ((100 / 97) * (vC + 1 / 10000)) =
                (1 / 20) * ((97 / 100) * (139 / 100) * b ^ 2) / (vC + 1 / 10000) := by
              field_simp [hDC.ne']
            rwa [hEq] at h1
          have hSumPos : 0 ≤ (1 / 20) * (-(7 / 1000000) * b) / (vC + 1 / 10000) +
              (1 / 20) * ((97 / 100) * (139 / 100) * b ^ 2) / (vC + 1 / 10000) := by
            rw [← add_div]
            exact div_nonneg (by nlinarith only [hBSmall, hBNN]) hDC.le
          have hT1' : (1 / 20) * (-(7 / 1000000) * b) / (vC + 1 / 10000) ≤
              (1 / 20) * (-(X2 * gC)) / (vC + 1 / 10000) :=
            (div_le_div_of_nonneg_right (by linarith only [hCNumLo]) hDC.le).trans hT1
          have hT2' : (1 / 20) * ((139 / 100) * b ^ 2) / (vM + 1 / 10000) ≤
              (1 / 20) * (X2 * gM) / (vM + 1 / 10000) :=
            (div_le_div_of_nonneg_right (by linarith only [hMNumPos]) hDM.le).trans hT2
          linarith only [hT1', hT2', hMOverC, hSumPos]
        · push Not at hV1Big
          have hVMLe : vM ≤ (201 / 100) * b + 16 / 1000000 :=
            hVMHi.trans (max_le hV1Big.le hGMUp)
          have hDMLe : vM + 1 / 10000 ≤ (28 / 10) * b := by linarith only [hVMLe, hBSmall]
          have hMGe : (24 / 1000) * b ≤
              (1 / 20) * ((139 / 100) * b ^ 2) / (vM + 1 / 10000) := by
            rw [le_div_iff₀ hDM]
            have hP := mul_le_mul_of_nonneg_left hDMLe
              (by linarith only [hBNN] : 0 ≤ (24 / 1000) * b)
            nlinarith only [hP, sq_nonneg b]
          have hCGe : -(35 / 10000) * b ≤
              (1 / 20) * (-(7 / 1000000) * b) / (vC + 1 / 10000) := by
            have h1 : (7 / 20000000) * b / (vC + 1 / 10000) ≤ (35 / 10000) * b := by
              rw [div_le_iff₀ hDC]; nlinarith only [hVC0, hBNN]
            linarith only [h1, show (1 / 20) * (-(7 / 1000000) * b) / (vC + 1 / 10000) =
              -((7 / 20000000) * b / (vC + 1 / 10000)) by ring]
          have hT1' : (1 / 20) * (-(7 / 1000000) * b) / (vC + 1 / 10000) ≤
              (1 / 20) * (-(X2 * gC)) / (vC + 1 / 10000) :=
            (div_le_div_of_nonneg_right (by linarith only [hCNumLo]) hDC.le).trans hT1
          have hT2' : (1 / 20) * ((139 / 100) * b ^ 2) / (vM + 1 / 10000) ≤
              (1 / 20) * (X2 * gM) / (vM + 1 / 10000) :=
            (div_le_div_of_nonneg_right (by linarith only [hMNumPos]) hDM.le).trans hT2
          linarith only [hT1', hT2', hMGe, hCGe, hBNN]
    linarith only [hBaseErr, hPrLo, hBNN]
  have hEq : rSignV * j2 * g0 * c * (-wc2 + wm2) = X2 * (-wc2 + wm2) := by dsimp only [X2]; ring
  rw [hEq]; exact hJ2Part


end AcornVerif.V2.CsluPerceivingSteps
