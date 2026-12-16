module

public import AcornVerif.V2.CsluBridgePart1a2

@[expose] public section

namespace AcornVerif.V2.CsluStreamRegimeShift

open AcornVerif.V2.CsluBridge

def rsH6Abs (i : Nat) : ℚ := min ((570 / 1000) * initGateUpper i) (205 / 1000)

def rsH7Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 2336 / 10000 | 1 => 1920 / 10000 | 2 => 1205 / 10000 | 3 => 765 / 10000
  | 4 => 398 / 10000 | 5 => 269 / 10000 | 6 => 137 / 10000 | _ => 69 / 10000

def rsH8Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 2776 / 10000 | 1 => 2320 / 10000 | 2 => 1573 / 10000 | 3 => 1039 / 10000
  | 4 => 558 / 10000 | 5 => 381 / 10000 | 6 => 196 / 10000 | _ => 99 / 10000

def rsH9Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 3282 / 10000 | 1 => 2781 / 10000 | 2 => 1989 / 10000 | 3 => 1357 / 10000
  | 4 => 748 / 10000 | 5 => 516 / 10000 | 6 => 268 / 10000 | _ => 136 / 10000

def rsF9Abs (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 3811 / 10000 | 1 => 3282 / 10000 | 2 => 2446 / 10000 | 3 => 1717 / 10000
  | 4 => 969 / 10000 | 5 => 674 / 10000 | 6 => 353 / 10000 | _ => 180 / 10000

def rsH8Neg (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 410 / 10000 | 1 => 350 / 10000 | 2 => 266 / 10000 | 3 => 196 / 10000
  | 4 => 126 / 10000 | 5 => 98 / 10000 | 6 => 60 / 10000 | _ => 45 / 10000

def rsH9Neg (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 487 / 10000 | 1 => 417 / 10000 | 2 => 321 / 10000 | 3 => 238 / 10000
  | 4 => 152 / 10000 | 5 => 117 / 10000 | 6 => 70 / 10000 | _ => 51 / 10000

def rsF9Neg (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 874 / 10000 | 1 => 663 / 10000 | 2 => 480 / 10000 | 3 => 345 / 10000
  | 4 => 211 / 10000 | 5 => 158 / 10000 | 6 => 92 / 10000 | _ => 62 / 10000

def rsH7Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 398 / 10000 | 1 => 261 / 10000 | 2 => 183 / 10000 | 3 => 143 / 10000
  | 4 => 114 / 10000 | 5 => 104 / 10000 | 6 => 94 / 10000 | _ => 89 / 10000

def rsH8Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 850 / 10000 | 1 => 565 / 10000 | 2 => 368 / 10000 | 3 => 259 / 10000
  | 4 => 174 / 10000 | 5 => 145 / 10000 | 6 => 115 / 10000 | _ => 100 / 10000

def rsH9Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 1360 / 10000 | 1 => 962 / 10000 | 2 => 631 / 10000 | 3 => 431 / 10000
  | 4 => 266 / 10000 | 5 => 208 / 10000 | 6 => 147 / 10000 | _ => 117 / 10000

def rsF9Pos (i : Nat) : ℚ :=
  match i / 2 with
  | 0 => 1890 / 10000 | 1 => 1422 / 10000 | 2 => 961 / 10000 | 3 => 656 / 10000
  | 4 => 390 / 10000 | 5 => 293 / 10000 | 6 => 191 / 10000 | _ => 140 / 10000

theorem sum_rsH6Abs : ∑ k ∈ Finset.range 8, rsH6Abs (2 * k) = 7241 / 12800 := by
  simp [Finset.sum_range_succ, rsH6Abs, initGateUpper]; norm_num

theorem sum_rsH7Abs : ∑ k ∈ Finset.range 8, rsH7Abs (2 * k) = 7099 / 10000 := by
  simp [Finset.sum_range_succ, rsH7Abs]; norm_num

theorem sum_rsH8Abs : ∑ k ∈ Finset.range 8, rsH8Abs (2 * k) = 8942 / 10000 := by
  simp [Finset.sum_range_succ, rsH8Abs]; norm_num

theorem sum_rsH9Abs : ∑ k ∈ Finset.range 8, rsH9Abs (2 * k) = 11077 / 10000 := by
  simp [Finset.sum_range_succ, rsH9Abs]; norm_num

theorem sum_rsF9Neg : ∑ k ∈ Finset.range 8, rsF9Neg (2 * k) = 577 / 2000 := by
  simp [Finset.sum_range_succ, rsF9Neg]; norm_num

theorem sum_rsF9Pos : ∑ k ∈ Finset.range 8, rsF9Pos (2 * k) = 5943 / 10000 := by
  simp [Finset.sum_range_succ, rsF9Pos]; norm_num

theorem sum_rsDrift :
    ∑ k ∈ Finset.range 8,
      ((134 / 10000) * initGateUpper (2 * k) + (24 / 1000) * rsH7Abs (2 * k) +
        (6 / 1000) * rsH8Abs (2 * k) + 7 / 100000) * rsF9Abs (2 * k) ≤ 116 / 10000 := by
  simp [Finset.sum_range_succ, initGateUpper, rsH7Abs, rsH8Abs, rsF9Abs]; norm_num

end AcornVerif.V2.CsluStreamRegimeShift
