module

public import AcornVerif.V2.CsluPerceivingInv

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep4

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving

set_option maxRecDepth 16384 in
theorem g0Val_pair_tight (k : Nat) (hk : k < 8) :
    let g := g0Val (2 * k)
    match k with
    | 0 => g = 1 / 2
    | 1 => 275 / 1000 ≤ g ∧ g ≤ 277 / 1000
    | 2 => 152 / 1000 ≤ g ∧ g ≤ 153 / 1000
    | 3 => 84 / 1000 ≤ g ∧ g ≤ 845 / 10000
    | 4 => 46 / 1000 ≤ g ∧ g ≤ 47 / 1000
    | 5 => 25 / 1000 ≤ g ∧ g ≤ 26 / 1000
    | 6 => 14 / 1000 ≤ g ∧ g ≤ 15 / 1000
    | _ => 7 / 1000 ≤ g ∧ g ≤ 8 / 1000 := by
  dsimp only
  have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit (2 * k))).1
  have hBetween : ∀ (lo hi : Binary32) (a b : ℚ),
      lo.Finite → hi.Finite → a ≤ numerical32 lo → numerical32 hi ≤ b →
      lo.less (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))) = true →
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))).less hi = true →
      a ≤ g0Val (2 * k) ∧ g0Val (2 * k) ≤ b := by
    intro lo hi a b hLF hHF hLa hHb hLt1 hLt2
    rw [numerical32_less _ _ hLF hF, decide_eq_true_eq] at hLt1
    rw [numerical32_less _ _ hF hHF, decide_eq_true_eq] at hLt2
    exact ⟨hLa.trans (le_of_lt hLt1), (le_of_lt hLt2).trans hHb⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hEq : Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit 0) = ⟨0x3f000000⟩ := by decide
    unfold g0Val; rw [hEq]
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  · exact hBetween ⟨0x3e8d4000⟩ ⟨0x3e8d6000⟩ _ _ (by decide) (by decide)
      (by change (275 : ℚ) / 1000 ≤ (1 : ℚ) * 9256960 * (2 : ℚ) ^ (-25 : Int); norm_num)
      (by change (1 : ℚ) * 9265152 * (2 : ℚ) ^ (-25 : Int) ≤ 277 / 1000; norm_num)
      (by decide) (by decide)
  · exact hBetween ⟨0x3e1be000⟩ ⟨0x3e1c2000⟩ _ _ (by decide) (by decide)
      (by change (152 : ℚ) / 1000 ≤ (1 : ℚ) * 10215424 * (2 : ℚ) ^ (-26 : Int); norm_num)
      (by change (1 : ℚ) * 10231808 * (2 : ℚ) ^ (-26 : Int) ≤ 153 / 1000; norm_num)
      (by decide) (by decide)
  · exact hBetween ⟨0x3dac4000⟩ ⟨0x3dac8000⟩ _ _ (by decide) (by decide)
      (by change (84 : ℚ) / 1000 ≤ (1 : ℚ) * 11288576 * (2 : ℚ) ^ (-27 : Int); norm_num)
      (by change (1 : ℚ) * 11304960 * (2 : ℚ) ^ (-27 : Int) ≤ 845 / 10000; norm_num)
      (by decide) (by decide)
  · exact hBetween ⟨0x3d3d8000⟩ ⟨0x3d3f0000⟩ _ _ (by decide) (by decide)
      (by change (46 : ℚ) / 1000 ≤ (1 : ℚ) * 12419072 * (2 : ℚ) ^ (-28 : Int); norm_num)
      (by change (1 : ℚ) * 12517376 * (2 : ℚ) ^ (-28 : Int) ≤ 47 / 1000; norm_num)
      (by decide) (by decide)
  · exact hBetween ⟨0x3cd10000⟩ ⟨0x3cd30000⟩ _ _ (by decide) (by decide)
      (by change (25 : ℚ) / 1000 ≤ (1 : ℚ) * 13697024 * (2 : ℚ) ^ (-29 : Int); norm_num)
      (by change (1 : ℚ) * 13828096 * (2 : ℚ) ^ (-29 : Int) ≤ 26 / 1000; norm_num)
      (by decide) (by decide)
  · exact hBetween ⟨0x3c660000⟩ ⟨0x3c6a0000⟩ _ _ (by decide) (by decide)
      (by change (14 : ℚ) / 1000 ≤ (1 : ℚ) * 15073280 * (2 : ℚ) ^ (-30 : Int); norm_num)
      (by change (1 : ℚ) * 15335424 * (2 : ℚ) ^ (-30 : Int) ≤ 15 / 1000; norm_num)
      (by decide) (by decide)
  · exact hBetween ⟨0x3bfc0000⟩ ⟨0x3c020000⟩ _ _ (by decide) (by decide)
      (by change (7 : ℚ) / 1000 ≤ (1 : ℚ) * 16515072 * (2 : ℚ) ^ (-31 : Int); norm_num)
      (by change (1 : ℚ) * 8519680 * (2 : ℚ) ^ (-30 : Int) ≤ 8 / 1000; norm_num)
      (by decide) (by decide)

theorem sum_g0Val_even_tight_le :
    ∑ k ∈ Finset.range 8, g0Val (2 * k) ≤ 1112 / 1000 := by
  let bnd : Nat → ℚ := fun k => match k with
    | 0 => (1 / 2 : ℚ) | 1 => 277 / 1000 | 2 => 153 / 1000 | 3 => 85 / 1000
    | 4 => 47 / 1000 | 5 => 26 / 1000 | 6 => 15 / 1000 | _ => 8 / 1000
  have h1 : ∀ k, k < 8 → g0Val (2 * k) ≤ bnd k := by
    intro k hk
    have hG := g0Val_pair_tight k hk; dsimp only at hG
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [bnd]; rw [hG]; exact le_rfl
    · exact hG.2
    · exact hG.2
    · exact hG.2.trans (by dsimp only [bnd]; norm_num)
    · exact hG.2
    · exact hG.2
    · exact hG.2
    · exact hG.2
  calc ∑ k ∈ Finset.range 8, g0Val (2 * k)
      ≤ ∑ k ∈ Finset.range 8, bnd k := Finset.sum_le_sum fun k hk => h1 k (Finset.mem_range.mp hk)
    _ ≤ 1112 / 1000 := by simp [bnd, Finset.sum_range_succ]; norm_num

theorem sum_g0Val_even_mul_one_sub_tight_le :
    ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ≤ 752 / 1000 := by
  let bnd : Nat → ℚ := fun k => match k with
    | 0 => (1 / 4 : ℚ) | 1 => 2009 / 10000 | 2 => 1298 / 10000 | 3 => 775 / 10000
    | 4 => 449 / 10000 | 5 => 254 / 10000 | 6 => 148 / 10000 | _ => 80 / 10000
  have h1 : ∀ k, k < 8 → g0Val (2 * k) * (1 - g0Val (2 * k)) ≤ bnd k := by
    intro k hk
    have hG := g0Val_pair_tight k hk; dsimp only at hG
    have hPr : ∀ (g a b : ℚ), 0 ≤ a → a ≤ g → g ≤ b → b ≤ 1 →
        g * (1 - g) ≤ b * (1 - a) := fun g a b ha hag hgb hb =>
      mul_le_mul hgb (by linarith only [hag]) (by linarith only [hgb, hb])
        (by linarith only [ha, hag, hgb])
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [bnd]; rw [hG]; norm_num
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hPr _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
  calc ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))
      ≤ ∑ k ∈ Finset.range 8, bnd k := Finset.sum_le_sum fun k hk => h1 k (Finset.mem_range.mp hk)
    _ ≤ 752 / 1000 := by simp [bnd, Finset.sum_range_succ]; norm_num

theorem sum_g0Val_even_mul_one_sub_sq_le :
    ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 ≤ 542 / 1000 := by
  let bnd : Nat → ℚ := fun k => match k with
    | 0 => (1 / 8 : ℚ) | 1 => 1456 / 10000 | 2 => 1101 / 10000 | 3 => 710 / 10000
    | 4 => 428 / 10000 | 5 => 248 / 10000 | 6 => 146 / 10000 | _ => 79 / 10000
  have h1 : ∀ k, k < 8 → g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2 ≤ bnd k := by
    intro k hk
    have hG := g0Val_pair_tight k hk; dsimp only at hG
    have hSq : ∀ (g a b : ℚ), 0 ≤ a → a ≤ g → g ≤ b → b ≤ 1 →
        g * (1 - g) ^ 2 ≤ b * (1 - a) ^ 2 := by
      intro g a b ha hag hgb hb
      have h1mNN : 0 ≤ 1 - g := by linarith only [hgb, hb]
      exact mul_le_mul hgb (pow_le_pow_left₀ h1mNN (by linarith only [hag]) 2)
        (pow_nonneg h1mNN 2) (by linarith only [ha, hag, hgb])
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [bnd]; rw [hG]; norm_num
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
    · exact (hSq _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans (by dsimp only [bnd]; norm_num)
  calc ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2
      ≤ ∑ k ∈ Finset.range 8, bnd k := Finset.sum_le_sum fun k hk => h1 k (Finset.mem_range.mp hk)
    _ ≤ 542 / 1000 := by simp [bnd, Finset.sum_range_succ]; norm_num

theorem sum_g0Val_even_mul_one_sub_cb_le :
    ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 ≤ 414 / 1000 := by
  let bnd : Nat → ℚ := fun k => match k with
    | 0 => (1 / 16 : ℚ) | 1 => 1056 / 10000 | 2 => 934 / 10000 | 3 => 650 / 10000
    | 4 => 409 / 10000 | 5 => 242 / 10000 | 6 => 144 / 10000 | _ => 79 / 10000
  have h1 : ∀ k, k < 8 → g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 ≤ bnd k := by
    intro k hk
    have hG := g0Val_pair_tight k hk; dsimp only at hG
    have hCube : ∀ (g a b : ℚ), 0 ≤ a → a ≤ g → g ≤ b → b ≤ 1 →
        g * (1 - g) ^ 3 ≤ b * (1 - a) ^ 3 := by
      intro g a b ha hag hgb hb
      have h1m : 1 - g ≤ 1 - a := by linarith only [hag]
      have h1mNN : 0 ≤ 1 - g := by linarith only [hgb, hb]
      have hP : (1 - g) ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ h1mNN h1m 3
      exact mul_le_mul hgb hP (pow_nonneg h1mNN 3) (by linarith only [ha, hag, hgb])
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [bnd]; rw [hG]; norm_num
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
    · exact (hCube _ _ _ (by norm_num) hG.1 hG.2 (by norm_num)).trans
        (by dsimp only [bnd]; norm_num)
  calc ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3
      ≤ ∑ k ∈ Finset.range 8, bnd k := Finset.sum_le_sum fun k hk => h1 k (Finset.mem_range.mp hk)
    _ ≤ 414 / 1000 := by simp [bnd, Finset.sum_range_succ]; norm_num

theorem sum_g0Val_even_mul_two_sub_le :
    ∑ k ∈ Finset.range 8, g0Val (2 * k) * (2 - g0Val (2 * k)) ≤ 190 / 100 := by
  have hEq : ∑ k ∈ Finset.range 8, g0Val (2 * k) * (2 - g0Val (2 * k)) =
      (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) +
      (∑ k ∈ Finset.range 8, g0Val (2 * k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hEq]; linarith only [sum_g0Val_even_mul_one_sub_le, sum_g0Val_even_le]

theorem sum_g0Val_even_1m_sq_le :
    ∑ k ∈ Finset.range 8, (1 - g0Val (2 * k)) ^ 2 ≤ 616 / 100 := by
  have hEq : ∑ k ∈ Finset.range 8, (1 - g0Val (2 * k)) ^ 2 =
      8 - (∑ k ∈ Finset.range 8, g0Val (2 * k)) -
      (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) := by
    have h8 : (8 : ℚ) = ∑ _ ∈ Finset.range 8, (1 : ℚ) := by simp
    rw [h8, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : 1103 / 1000 ≤ ∑ k ∈ Finset.range 8, g0Val (2 * k) := by
    let bnd : Nat → ℚ := fun k => match k with
      | 0 => (1 / 2 : ℚ) | 1 => 275 / 1000 | 2 => 152 / 1000 | 3 => 84 / 1000
      | 4 => 46 / 1000 | 5 => 25 / 1000 | 6 => 14 / 1000 | _ => 7 / 1000
    have hLo : ∀ k, k < 8 → bnd k ≤ g0Val (2 * k) := by
      intro k hk
      have hG := g0Val_pair_tight k hk; dsimp only at hG
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [bnd]; rw [hG]; exact le_rfl
      · exact hG.1
      · exact hG.1
      · exact hG.1
      · exact hG.1
      · exact hG.1
      · exact hG.1
      · exact hG.1
    calc (1103 / 1000 : ℚ)
        ≤ ∑ k ∈ Finset.range 8, bnd k := by simp [bnd, Finset.sum_range_succ]; norm_num
      _ ≤ ∑ k ∈ Finset.range 8, g0Val (2 * k) :=
          Finset.sum_le_sum fun k hk => hLo k (Finset.mem_range.mp hk)
  have h2 : 743 / 1000 ≤ ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) := by
    have hProd : ∀ (g a b : ℚ), 0 ≤ a → a ≤ g → g ≤ b → b ≤ 1 →
        a * (1 - b) ≤ g * (1 - g) := fun g a b ha hag hgb hb =>
      mul_le_mul hag (by linarith only [hgb]) (by linarith only [hb]) (by linarith only [ha, hag])
    let bnd : Nat → ℚ := fun k => match k with
      | 0 => (2500 / 10000 : ℚ) | 1 => 1988 / 10000 | 2 => 1287 / 10000 | 3 => 769 / 10000
      | 4 => 438 / 10000 | 5 => 243 / 10000 | 6 => 137 / 10000 | _ => 69 / 10000
    have hLo : ∀ k, k < 8 → bnd k ≤ g0Val (2 * k) * (1 - g0Val (2 * k)) := by
      intro k hk
      have hG := g0Val_pair_tight k hk; dsimp only at hG
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [bnd]; rw [hG]; norm_num
      · exact (by norm_num : (1988 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
      · exact (by norm_num : (1287 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
      · exact (by norm_num : (769 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
      · exact (by norm_num : (438 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
      · exact (by norm_num : (243 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
      · exact (by norm_num : (137 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
      · exact (by norm_num : (69 / 10000 : ℚ) ≤ _).trans
          (hProd _ _ _ (by norm_num) hG.1 hG.2 (by norm_num))
    calc (743 / 1000 : ℚ)
        ≤ ∑ k ∈ Finset.range 8, bnd k := by simp [bnd, Finset.sum_range_succ]; norm_num
      _ ≤ ∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) :=
          Finset.sum_le_sum fun k hk => hLo k (Finset.mem_range.mp hk)
  rw [hEq]; linarith only [h1, h2]

private def percB0N (u : Nat) : Nat :=
  if u % 2 = 0 then 4 * percPCnt u * percQCnt u else percPCnt u * (10 + percQCnt u)

private theorem percB0_eq_N (u : Nat) : percB0 u = (percB0N u : ℚ) / 100 := by
  unfold percB0 percB0N; split <;> push_cast <;> ring

theorem sum_percB0_sq_p0_le :
    ∑ u ∈ Finset.range 32, percB0 u * percB0 u ≤ 305 / 1000 := by
  have hNat : ∑ u ∈ Finset.range 32, percB0N u * percB0N u ≤ 3050 := by decide
  have hEq : ∑ u ∈ Finset.range 32, percB0 u * percB0 u =
      ((∑ u ∈ Finset.range 32, percB0N u * percB0N u : Nat) : ℚ) / 10000 := by
    rw [div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [percB0_eq_N, Nat.cast_mul]; ring
  rw [hEq]
  have hQ : ((∑ u ∈ Finset.range 32, percB0N u * percB0N u : Nat) : ℚ) ≤ 3050 :=
    Nat.cast_le.mpr hNat
  linarith only [hQ]

theorem sum_percB0_p0_le :
    ∑ u ∈ Finset.range 32, percB0 u ≤ 226 / 100 := by
  have hNat : ∑ u ∈ Finset.range 32, percB0N u ≤ 226 := by decide
  have hEq : ∑ u ∈ Finset.range 32, percB0 u =
      ((∑ u ∈ Finset.range 32, percB0N u : Nat) : ℚ) / 100 := by
    rw [div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [percB0_eq_N, div_eq_mul_inv]
  rw [hEq]
  have hQ : ((∑ u ∈ Finset.range 32, percB0N u : Nat) : ℚ) ≤ 226 := Nat.cast_le.mpr hNat
  linarith only [hQ]

theorem sum_percB0_odd_p0_le :
    ∑ u ∈ Finset.range 32, (if u % 2 = 1 then percB0 u else 0) ≤ 170 / 100 := by
  have hNat : ∑ u ∈ Finset.range 32, (if u % 2 = 1 then percB0N u else 0) ≤ 170 := by decide
  have hEq : ∑ u ∈ Finset.range 32, (if u % 2 = 1 then percB0 u else 0) =
      ((∑ u ∈ Finset.range 32, (if u % 2 = 1 then percB0N u else 0) : Nat) : ℚ) / 100 := by
    rw [div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    split
    · rw [percB0_eq_N, div_eq_mul_inv]
    · simp
  rw [hEq]
  have hQ : ((∑ u ∈ Finset.range 32,
      (if u % 2 = 1 then percB0N u else 0) : Nat) : ℚ) ≤ 170 := Nat.cast_le.mpr hNat
  linarith only [hQ]


end AcornVerif.V2.CsluPerceivingStep4
