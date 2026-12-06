module

public import Acorn.Handcrafted.Agent
public import AcornContracts.Rng
public import AcornContracts.Word
public import AcornVerif.CurrentExplorer
public import AcornVerif.CurrentTemporal
public import AcornVerif.TemporalSupport
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace AcornVerif.CurrentXoshiroPeriod
open Acorn Acorn.Features Acorn.Handcrafted
open Polynomial (modByMonic)
open AcornVerif.CurrentExplorer AcornVerif.CurrentTemporal AcornVerif.TemporalSupport

private def mask64 : Nat := (1 <<< 64) - 1
private def mask255 : Nat := (1 <<< 255) - 1
private def mask256 : Nat := (1 <<< 256) - 1

private def stepNat (v : Nat) : Nat :=
  let s0 := v &&& mask64
  let s1 := (v >>> 64) &&& mask64
  let s2 := (v >>> 128) &&& mask64
  let s3 := (v >>> 192) &&& mask64
  let shifted := (s1 <<< 17) &&& mask64
  let s2a := s2 ^^^ s0
  let s3a := s3 ^^^ s1
  let s1b := s1 ^^^ s2a
  let s0b := s0 ^^^ s3a
  let s2b := s2a ^^^ shifted
  let s3b := ((s3a <<< 45) &&& mask64) ||| (s3a >>> 19)
  s0b ||| (s1b <<< 64) ||| (s2b <<< 128) ||| (s3b <<< 192)

private def pLow : Nat :=
  0x3c03c3f3ecb1904b4edcf26259f850280002bcefd1a5e9d116f2bb0f0f001

private def barrettQ0 : Nat :=
  0x8001e01cb799614c0995b0f93bc5b4f0d5094bf56eaf3b5bc9d4836cab7de244

private def repMask : Nat → Nat → Nat → Nat
  | acc, _, 0 => acc
  | acc, period, k + 1 => repMask (acc ||| (acc <<< period)) (2 * period) k

private def stageLo (b k : Nat) : Nat := repMask ((1 <<< b) - 1) (32 * b) k
private def sHi (b k : Nat) : Nat := (stageLo b k) <<< b
private def cHi (b k : Nat) : Nat := (stageLo b k) <<< (16 * b)
private def lane0Mask : Nat := repMask 1 16 9

private def mSLo128 := stageLo 128 0
private def mSHi128 := sHi 128 0
private def mSLo64 := stageLo 64 1
private def mSHi64 := sHi 64 1
private def mSLo32 := stageLo 32 2
private def mSHi32 := sHi 32 2
private def mSLo16 := stageLo 16 3
private def mSHi16 := sHi 16 3
private def mSLo8 := stageLo 8 4
private def mSHi8 := sHi 8 4
private def mSLo4 := stageLo 4 5
private def mSHi4 := sHi 4 5
private def mSLo2 := stageLo 2 6
private def mSHi2 := sHi 2 6
private def mSLo1 := stageLo 1 7
private def mSHi1 := sHi 1 7

private def mCLo1 := stageLo 1 8
private def mCHi1 := cHi 1 8
private def mCLo2 := stageLo 2 7
private def mCHi2 := cHi 2 7
private def mCLo4 := stageLo 4 6
private def mCHi4 := cHi 4 6
private def mCLo8 := stageLo 8 5
private def mCHi8 := cHi 8 5
private def mCLo16 := stageLo 16 4
private def mCHi16 := cHi 16 4
private def mCLo32 := stageLo 32 3
private def mCHi32 := cHi 32 3
private def mCLo64 := stageLo 64 2
private def mCHi64 := cHi 64 2
private def mCLo128 := stageLo 128 1
private def mCHi128 := cHi 128 1
private def mCLo256 := stageLo 256 0
private def mCHi256 := cHi 256 0

private def sStep (mLo mHi s x : Nat) : Nat := (x &&& mLo) ||| ((x &&& mHi) <<< s)
private def cStep (mLo mHi s x : Nat) : Nat := (x &&& mLo) ||| ((x &&& mHi) >>> s)

private def spread16 (x : Nat) : Nat :=
  sStep mSLo1 mSHi1 15 <| sStep mSLo2 mSHi2 30 <| sStep mSLo4 mSHi4 60 <|
    sStep mSLo8 mSHi8 120 <| sStep mSLo16 mSHi16 240 <| sStep mSLo32 mSHi32 480 <|
    sStep mSLo64 mSHi64 960 <| sStep mSLo128 mSHi128 1920 x

private def compress16 (y : Nat) : Nat :=
  cStep mCLo256 mCHi256 3840 <| cStep mCLo128 mCHi128 1920 <| cStep mCLo64 mCHi64 960 <|
    cStep mCLo32 mCHi32 480 <| cStep mCLo16 mCHi16 240 <| cStep mCLo8 mCHi8 120 <|
    cStep mCLo4 mCHi4 60 <| cStep mCLo2 mCHi2 30 <| cStep mCLo1 mCHi1 15 <| (y &&& lane0Mask)

private def clMul (a b : Nat) : Nat := compress16 (spread16 a * spread16 b)

private def polyMul (a b : Nat) : Nat :=
  let c := clMul a b
  let q := (clMul (c >>> 256) barrettQ0) >>> 255
  (c ^^^ clMul q pLow) &&& mask256

private def polyPowGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, a, e, acc =>
    if e == 0 then acc
    else
      let acc1 := if e &&& 1 == 1 then (if acc == 1 then a else polyMul acc a) else acc
      let e1 := e >>> 1
      if e1 == 0 then acc1
      else polyPowGo fuel (polyMul a a) e1 acc1

private def polyPow (a e : Nat) : Nat := polyPowGo 257 a e 1

private def polyPow2Pow (a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => polyPow2Pow (polyMul a a) k

private def polyPow2M1 (a : Nat) : Nat → Nat
  | 0 => a
  | r + 1 =>
    let x := polyPow2M1 a r
    polyMul (polyPow2Pow x (2 ^ r)) x

private def evalPolyGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, f, cur, acc =>
    let acc1 := if f &&& 1 == 1 then acc ^^^ cur else acc
    evalPolyGo n (f >>> 1) (stepNat cur) acc1

private def evalPoly (f : Nat) : Nat := evalPolyGo 256 f 1 0

private def iterStep : Nat → Nat → Nat
  | 0, v => v
  | n + 1, v => iterStep n (stepNat v)

private inductive FactorTree where
  | leaf : Nat → FactorTree
  | node : FactorTree → FactorTree → FactorTree
  | fermat : Nat → FactorTree → FactorTree → FactorTree

private def FactorTree.prod : FactorTree → Nat
  | .leaf p => p
  | .node l r => l.prod * r.prod
  | .fermat _ l r => l.prod * r.prod

private def FactorTree.toList : FactorTree → List Nat
  | .leaf p => [p]
  | .node l r => l.toList ++ r.toList
  | .fermat _ l r => l.toList ++ r.toList

private def FactorTree.fermatValid : FactorTree → Bool
  | .leaf _ => true
  | .node l r => l.fermatValid && r.fermatValid
  | .fermat k l r =>
    (l.prod == 2 ^ (2 ^ k) + 1) && (r.prod == 2 ^ (2 ^ k) - 1) &&
      l.fermatValid && r.fermatValid

private def factorTree256 : FactorTree :=
  .fermat 7
    (.node (.leaf 5704689200685129054721) (.leaf 59649589127497217))
    (.fermat 6
      (.node (.leaf 67280421310721) (.leaf 274177))
      (.fermat 5
        (.node (.leaf 6700417) (.leaf 641))
        (.fermat 4 (.leaf 65537)
          (.fermat 3 (.leaf 257)
            (.fermat 2 (.leaf 17)
              (.fermat 1 (.leaf 5) (.leaf 3)))))))

private def primeFactors256 : List Nat := factorTree256.toList

private def checkTree (g : Nat) : FactorTree → Bool
  | .leaf q => (g != 1) && (q != 3 || polyPow g 3 == 1)
  | .node l r => checkTree (polyPow g r.prod) l && checkTree (polyPow g l.prod) r
  | .fermat k l r =>
    let gMinus := polyPow2M1 g k
    let gPlus := polyMul gMinus (polyMul g g)
    checkTree gMinus l && checkTree gPlus r

private theorem spread16_basis_all :
    (List.range 256).all (fun i => spread16 (1 <<< i) == 1 <<< (16 * i)) = true := by
  decide +kernel

private theorem compress16_basis_all :
    (List.range 512).all (fun k => compress16 (1 <<< (16 * k)) == 1 <<< k) = true := by
  decide +kernel

private theorem barrett_rem_bound :
    ((clMul barrettQ0 pLow ^^^ (barrettQ0 <<< 256)) ^^^ (1 <<< 511)) < 2 ^ 256 := by
  decide +kernel

private theorem charpoly_check : evalPoly pLow = iterStep 256 1 := by decide +kernel

private theorem tree_check : checkTree 2 factorTree256 = true := by decide +kernel

private theorem factorTree256_valid : factorTree256.fermatValid = true := by decide +kernel

private theorem factorTree256_prod : factorTree256.prod = 2 ^ 256 - 1 := by decide +kernel

private theorem factorTree_prod_eq_toList_prod : ∀ t : FactorTree, t.prod = t.toList.prod
  | .leaf p => (Nat.mul_one p).symm
  | .node l r => by
    simp only [FactorTree.prod, FactorTree.toList, List.prod_append,
      factorTree_prod_eq_toList_prod l, factorTree_prod_eq_toList_prod r]
  | .fermat _ l r => by
    simp only [FactorTree.prod, FactorTree.toList, List.prod_append,
      factorTree_prod_eq_toList_prod l, factorTree_prod_eq_toList_prod r]

private theorem primeFactors256_prod : primeFactors256.prod = 2 ^ 256 - 1 :=
  (factorTree_prod_eq_toList_prod factorTree256).symm.trans factorTree256_prod

private theorem pLow_lt : pLow < 2 ^ 256 := by decide
private theorem barrettQ0_lt : barrettQ0 < 2 ^ 256 := by decide

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem pow255_pos : 0 < 2 ^ 255 := Nat.two_pow_pos 255
private theorem pow256_pos : 0 < 2 ^ 256 := Nat.two_pow_pos 256
private theorem one_lt_pow256 : 1 < 2 ^ 256 := Nat.one_lt_two_pow (by decide)
private theorem two_lt_pow256 : 2 < 2 ^ 256 := two_pow_lt_two_pow (by decide : 1 < 256)
private theorem pow256_sub_one_pos : 0 < 2 ^ 256 - 1 := Nat.sub_pos_of_lt one_lt_pow256
private theorem pow256_sub_one_lt : 2 ^ 256 - 1 < 2 ^ 256 := Nat.sub_lt pow256_pos (by decide)
private theorem pow256_lt_pow257 : 2 ^ 256 < 2 ^ 257 := two_pow_lt_two_pow (by decide : 256 < 257)

private theorem mask255_def : mask255 = (1 <<< 255) - 1 := rfl
private theorem mask256_def : mask256 = (1 <<< 256) - 1 := rfl

private theorem mask255_eq : mask255 = 2 ^ 255 - 1 := by
  simp only [mask255, Nat.shiftLeft_eq, Nat.one_mul]

private theorem mask256_eq : mask256 = 2 ^ 256 - 1 := by
  simp only [mask256, Nat.shiftLeft_eq, Nat.one_mul]

private theorem and_mask255_lt (x : Nat) : x &&& mask255 < 2 ^ 255 := by
  rw [mask255_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ pow255_pos

private theorem and_mask256_lt (x : Nat) : x &&& mask256 < 2 ^ 256 := by
  rw [mask256_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ pow256_pos

private theorem and_mask256_testBit (x k : Nat) :
    (x &&& mask256).testBit k = (decide (k < 256) && x.testBit k) := by
  rw [mask256_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Bool.and_comm]

private theorem lor_and (a b m : Nat) : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit k <;> cases b.testBit k <;> cases m.testBit k <;> rfl

private theorem lor_shiftLeft (a b s : Nat) : (a ||| b) <<< s = (a <<< s) ||| (b <<< s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : s ≤ k
  · simp only [decide_eq_true h, Bool.true_and]
  · simp only [decide_eq_false h, Bool.false_and, Bool.or_self]

private theorem lor_shiftRight (a b s : Nat) : (a ||| b) >>> s = (a >>> s) ||| (b >>> s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftRight]

private theorem or_distrib_stepL (a b mLo mHi s : Nat) :
    ((a ||| b) &&& mLo) ||| (((a ||| b) &&& mHi) <<< s) =
      ((a &&& mLo) ||| ((a &&& mHi) <<< s)) ||| ((b &&& mLo) ||| ((b &&& mHi) <<< s)) := by
  rw [lor_and, lor_and, lor_shiftLeft]
  ac_rfl

private theorem or_distrib_stepR (a b mLo mHi s : Nat) :
    ((a ||| b) &&& mLo) ||| (((a ||| b) &&& mHi) >>> s) =
      ((a &&& mLo) ||| ((a &&& mHi) >>> s)) ||| ((b &&& mLo) ||| ((b &&& mHi) >>> s)) := by
  rw [lor_and, lor_and, lor_shiftRight]
  ac_rfl

private theorem sStep_lor (mLo mHi s a b : Nat) :
    sStep mLo mHi s (a ||| b) = sStep mLo mHi s a ||| sStep mLo mHi s b :=
  or_distrib_stepL a b mLo mHi s

private theorem cStep_lor (mLo mHi s a b : Nat) :
    cStep mLo mHi s (a ||| b) = cStep mLo mHi s a ||| cStep mLo mHi s b :=
  or_distrib_stepR a b mLo mHi s

private theorem spread16_zero : spread16 0 = 0 := by decide

private theorem spread16_lor (a b : Nat) : spread16 (a ||| b) = spread16 a ||| spread16 b := by
  unfold spread16
  simp only [sStep_lor]

private theorem compress16_zero : compress16 0 = 0 := by decide

private theorem compress16_lor (a b : Nat) :
    compress16 (a ||| b) = compress16 a ||| compress16 b := by
  unfold compress16
  rw [lor_and]
  simp only [cStep_lor]

private theorem compress16_mask (y : Nat) : compress16 (y &&& lane0Mask) = compress16 y := by
  unfold compress16
  have hIdem : (y &&& lane0Mask) &&& lane0Mask = y &&& lane0Mask := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Bool.and_assoc, Bool.and_self]
  rw [hIdem]

private theorem add_eq_lor_of_disjoint_aux :
    ∀ n a b : Nat,
      a + b ≤ n → (∀ k, (a.testBit k && b.testBit k) = false) → a + b = a ||| b
  | 0, a, b, hle, _ => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | n + 1, a, b, hle, hDisj => by
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩; rfl
    · have h0 := hDisj 0
      simp only [Nat.testBit_zero] at h0
      have hBoth : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        intro ⟨ha, hb⟩
        rw [ha, hb] at h0
        cases h0
      have hRec := add_eq_lor_of_disjoint_aux n (a / 2) (b / 2) (by omega) (fun k => by
        have hk := hDisj (k + 1)
        rwa [Nat.testBit_succ, Nat.testBit_succ] at hk)
      have hOrDiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ,
          Nat.testBit_succ]
      have hOrMod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have hbt : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at hbt
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one (a ||| b) with ho | ho
        · rw [ha, hb, ho]
        · rw [ha, hb, ho] at hbt; cases hbt
        · rw [ha, hb, ho] at hbt; cases hbt
        · rw [ha, hb, ho]
        · rw [ha, hb, ho] at hbt; cases hbt
        · rw [ha, hb, ho]
        · exact absurd ⟨ha, hb⟩ hBoth
        · exact absurd ⟨ha, hb⟩ hBoth
      omega

private theorem add_eq_lor_of_disjoint {a b : Nat}
    (hDisj : ∀ k, (a.testBit k && b.testBit k) = false) : a + b = a ||| b :=
  add_eq_lor_of_disjoint_aux (a + b) a b (le_refl _) hDisj

private theorem testBit_two_pow_mul (a s k : Nat) :
    (a * 2 ^ s).testBit k = if k < s then false else a.testBit (k - s) := by
  rw [← Nat.shiftLeft_eq]
  simp only [Nat.testBit_shiftLeft]
  by_cases h : k < s
  · simp only [h, ↓reduceIte, decide_eq_false (show ¬ s ≤ k by omega), Bool.false_and]
  · simp only [h, ↓reduceIte, decide_eq_true (show s ≤ k by omega), Bool.true_and]

private theorem testBit_sum_pow_mul (m : Nat) (hm : 0 < m) (P : Nat → Bool) :
    ∀ (S : Finset Nat) (k : Nat),
      (∑ i ∈ S, if P i then 2 ^ (m * i) else 0).testBit k =
        decide (∃ i ∈ S, k = m * i ∧ P i = true) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.sum_empty, Nat.zero_testBit]
    exact (decide_eq_false fun ⟨_, h, _⟩ => Finset.notMem_empty _ h).symm
  | @insert a U ha ih =>
    intro k
    have hDisj : ∀ t, ((if P a then 2 ^ (m * a) else 0).testBit t &&
        (∑ i ∈ U, if P i then 2 ^ (m * i) else 0).testBit t) = false := by
      intro t
      by_cases ht : t = m * a
      · subst ht
        have hF : (∑ i ∈ U, if P i then 2 ^ (m * i) else 0).testBit (m * a) = false := by
          rw [ih]
          exact decide_eq_false (fun ⟨i, hi, heq, _⟩ =>
            ha ((Nat.eq_of_mul_eq_mul_left hm heq) ▸ hi))
        rw [hF, Bool.and_false]
      · have hF : (if P a then 2 ^ (m * a) else 0).testBit t = false := by
          split
          · rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm ht)
          · exact Nat.zero_testBit t
        rw [hF, Bool.false_and]
    rw [Finset.sum_insert ha, add_eq_lor_of_disjoint hDisj, Nat.testBit_or, ih]
    by_cases hk : k = m * a
    · subst hk
      by_cases hpa : P a = true
      · simp only [hpa, ↓reduceIte, Nat.testBit_two_pow, decide_true, Bool.true_or]
        exact (decide_eq_true ⟨a, Finset.mem_insert_self a U, rfl, hpa⟩).symm
      · have hpaf : P a = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_or]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨i, hi, heq, hpi⟩
          exact ⟨i, Finset.mem_insert_of_mem hi, heq, hpi⟩
        · rintro ⟨i, hi, heq, hpi⟩
          rcases Finset.mem_insert.mp hi with rfl | hiU
          · exact absurd hpi hpa
          · exact ⟨i, hiU, heq, hpi⟩
    · have hF : (if P a then 2 ^ (m * a) else 0).testBit k = false := by
        split
        · rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk)
        · exact Nat.zero_testBit k
      rw [hF, Bool.false_or]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨i, hi, heq, hpi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, heq, hpi⟩
      · rintro ⟨i, hi, heq, hpi⟩
        rcases Finset.mem_insert.mp hi with rfl | hiU
        · exact absurd heq hk
        · exact ⟨i, hiU, heq, hpi⟩

private def foldOr : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => g n ||| foldOr n g

private theorem foldOr_congr :
    ∀ {n : Nat} {g1 g2 : Nat → Nat}, (∀ i < n, g1 i = g2 i) → foldOr n g1 = foldOr n g2
  | 0, _, _, _ => (Nat.xor_self 0).symm
  | n + 1, g1, g2, h => by
    simp only [foldOr, h n (Nat.lt_succ_self n),
      foldOr_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]

private theorem range_fold_lor_pow (f : Nat → Nat) (hf0 : f 0 = 0)
    (hfLor : ∀ x y, f (x ||| y) = f x ||| f y) (m mult N : Nat) (hm : 0 < m)
    (P : Nat → Bool) (hfBasis : ∀ i < N, f (1 <<< (mult * i)) = 2 ^ (m * i)) :
    ∀ M ≤ N,
      f (foldOr M (fun i => if P i then 1 <<< (mult * i) else 0)) =
        ∑ i ∈ Finset.range M, if P i then 2 ^ (m * i) else 0 := by
  intro M hMN
  induction M with
  | zero => rw [foldOr, hf0, Finset.sum_range_zero]
  | succ k ih =>
    simp only [foldOr]
    rw [hfLor, Finset.sum_range_succ, ih (by omega)]
    have hkLt : k < N := by omega
    have hT : f (if P k then 1 <<< (mult * k) else 0) = if P k then 2 ^ (m * k) else 0 := by
      split
      · exact hfBasis k hkLt
      · exact hf0
    rw [hT, Nat.add_comm]
    symm
    apply add_eq_lor_of_disjoint
    intro t
    rw [testBit_sum_pow_mul m hm P (Finset.range k) t]
    by_cases ht : t = m * k
    · subst ht
      have hF : decide (∃ i ∈ Finset.range k, m * k = m * i ∧ P i = true) = false :=
        decide_eq_false (fun ⟨i, hi, heq, _⟩ => by
          have := Finset.mem_range.mp hi
          have := Nat.eq_of_mul_eq_mul_left hm heq
          omega)
      rw [hF, Bool.and_false]
    · have hF : (if P k then 2 ^ (m * k) else 0).testBit t = false := by
        split
        · rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm ht)
        · exact Nat.zero_testBit t
      rw [hF, Bool.false_and]

private theorem nat_decomp_lor (n : Nat) :
    ∀ x, x < 2 ^ n →
      x = foldOr n (fun i => if x.testBit i then 1 <<< i else 0) := by
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    rfl
  | succ m ih =>
    intro x hx
    let lo := x &&& ((1 <<< m) - 1)
    have hLoLt : lo < 2 ^ m := by
      simp only [lo, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos m)
    have hLoBit : ∀ i < m, lo.testBit i = x.testBit i := by
      intro i hi
      simp only [lo, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
    have hLoEq :
        foldOr m (fun i => if x.testBit i then 1 <<< i else 0) =
        foldOr m (fun i => if lo.testBit i then 1 <<< i else 0) :=
      foldOr_congr fun i hi => by rw [hLoBit i hi]
    rw [foldOr, hLoEq, ← ih lo hLoLt]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_or, lo, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
    by_cases hm : k = m
    · subst hm
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.or_false]
      cases hbit : x.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      · simp only [↓reduceIte, Nat.testBit_two_pow_self]
    · by_cases hkm : k < m
      · have hB : (if x.testBit m = true then 2 ^ m else 0).testBit k = false := by
          split
          · rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hm)
          · exact Nat.zero_testBit k
        simp only [hkm, decide_true, Bool.true_and, hB, Bool.false_or]
      · have hGe : m + 1 ≤ k := by omega
        have hXFalse : x.testBit k = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hGe))
        have hB : (if x.testBit m = true then 2 ^ m else 0).testBit k = false := by
          split
          · rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hm)
          · exact Nat.zero_testBit k
        simp only [decide_eq_false hkm, Bool.false_and, hXFalse, hB, Bool.or_self]

private theorem lt_two_pow_of_testBit_eq_false {x K : Nat}
    (h : ∀ k, K ≤ k → x.testBit k = false) : x < 2 ^ K := by
  by_contra hGe
  have hPos : x ≠ 0 := by
    intro hz; subst hz; exact hGe (Nat.two_pow_pos K)
  have hLog : K ≤ Nat.log2 x := (Nat.le_log2 hPos).mpr (by omega)
  have hTrue := Nat.testBit_log2 hPos
  rw [h (Nat.log2 x) hLog] at hTrue
  contradiction

private theorem spread16_spec (x : Nat) (hx : x < 2 ^ 256) :
    spread16 x = ∑ i ∈ Finset.range 256, if x.testBit i then 2 ^ (16 * i) else 0 := by
  have hB : ∀ i < 256, spread16 (1 <<< (1 * i)) = 2 ^ (16 * i) := fun i hi => by
    have hAll := eq_of_beq ((List.all_eq_true.mp spread16_basis_all) i (List.mem_range.mpr hi))
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hAll
  have h1 : spread16 x =
      spread16 (foldOr 256 (fun i => if x.testBit i then 1 <<< (1 * i) else 0)) := by
    simp only [Nat.one_mul]
    rw [← nat_decomp_lor 256 x hx]
  exact h1.trans (range_fold_lor_pow spread16 spread16_zero spread16_lor 16 1 256 (by decide) _ hB
    256 (le_refl 256))

private def polyCoeffSum (a b k : Nat) : Nat :=
  ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
    if i + j = k ∧ a.testBit i ∧ b.testBit j then 1 else 0

private theorem polyCoeffSum_le (a b k : Nat) : polyCoeffSum a b k ≤ 256 := by
  unfold polyCoeffSum
  have h1 : (∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
      if i + j = k ∧ a.testBit i ∧ b.testBit j then 1 else 0) ≤
      ∑ _i ∈ Finset.range 256, 1 := by
    apply Finset.sum_le_sum; intro i _
    by_cases hi : k - i < 256 ∧ i ≤ k
    · rw [Finset.sum_eq_single (k - i)]
      · split_ifs <;> omega
      · intro j _ hne; split_ifs with h <;> first | rfl | omega
      · intro habs; exfalso; exact habs (Finset.mem_range.mpr hi.1)
    · exact Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero fun j hj => by
        split_ifs with h <;> first | rfl | (exfalso; have := Finset.mem_range.mp hj; omega)))
        (Nat.zero_le 1)
  have h2 : (∑ _i ∈ Finset.range 256, (1 : Nat)) = 256 := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
  exact h1.trans_eq h2

private theorem testBit_chunked_sum (f : Nat → Nat) (hf : ∀ k, f k < 2 ^ 16) :
    ∀ (N t : Nat),
      (∑ k ∈ Finset.range N, f k * 2 ^ (16 * k)).testBit t =
        if t / 16 < N then (f (t / 16)).testBit (t % 16) else false := by
  intro N
  induction N with
  | zero =>
    intro t
    simp only [Finset.sum_range_zero, Nat.zero_testBit, Nat.not_lt_zero, ↓reduceIte]
  | succ m ih =>
    intro t
    have hDisj : ∀ k, ((∑ x ∈ Finset.range m, f x * 2 ^ (16 * x)).testBit k &&
        (f m * 2 ^ (16 * m)).testBit k) = false := by
      intro k
      rw [ih k, testBit_two_pow_mul]
      by_cases hk : k < 16 * m
      · simp only [hk, ↓reduceIte, Bool.and_false]
      · simp only [show ¬ k / 16 < m by omega, ↓reduceIte, Bool.false_and]
    rw [Finset.sum_range_succ, add_eq_lor_of_disjoint hDisj, Nat.testBit_or, ih t,
      testBit_two_pow_mul]
    by_cases htm : t / 16 < m
    · have hF : (if t < 16 * m then false else (f m).testBit (t - 16 * m)) = false := by
        split_ifs with hlt
        · rfl
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf m)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [htm, ↓reduceIte, Nat.lt_succ_of_lt htm, hF, Bool.or_false]
    · by_cases heq : t / 16 = m
      · have hmod : t - 16 * m = t % 16 := by omega
        have hNotLt : ¬ t < 16 * m := by omega
        have hLt1 : m < m + 1 := Nat.lt_succ_self m
        simp only [heq, hNotLt, hmod, hLt1, Nat.lt_irrefl, ↓reduceIte, Bool.false_or]
      · have hNotLt2 : ¬ t / 16 < m + 1 := by omega
        simp only [htm, ↓reduceIte, hNotLt2, Bool.false_or]
        split_ifs with hlt
        · rfl
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf m)
            (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem repMask_testBit :
    ∀ (k acc s W u : Nat), 0 < s → 0 < W →
      (∀ t, acc.testBit t = decide (t % s = 0 ∧ t / s < W)) →
      (repMask acc (s * W) k).testBit u = decide (u % s = 0 ∧ u / s < 2 ^ k * W)
  | 0, acc, s, W, u, _, _, hAcc => by
    simp only [repMask, Nat.pow_zero, Nat.one_mul]
    exact hAcc u
  | k + 1, acc, s, W, u, hs, hW, hAcc => by
    unfold repMask
    rw [show 2 * (s * W) = s * (2 * W) from Nat.mul_left_comm 2 s W]
    have hNext : ∀ t, (acc ||| (acc <<< (s * W))).testBit t =
        decide (t % s = 0 ∧ t / s < 2 * W) := by
      intro t
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hAcc t]
      by_cases hlt : t < s * W
      · have hNotLe : ¬ s * W ≤ t := by omega
        have hDivLt : t / s < W :=
          (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact hlt)
        have hDiv2 : t / s < 2 * W := by omega
        simp only [decide_eq_false hNotLe, Bool.false_and, Bool.or_false, hDivLt, hDiv2, and_true]
      · have hLe : s * W ≤ t := by omega
        have hNotDiv : ¬ t / s < W := by
          intro hLt; have hM := (Nat.div_lt_iff_lt_mul hs).mp hLt; rw [Nat.mul_comm] at hM; omega
        rw [hAcc (t - s * W)]
        have hSub : (t - s * W) % s = t % s := by
          have hEq : t = (t - s * W) + s * W := (Nat.sub_add_cancel hLe).symm
          conv_rhs => rw [hEq]
          rw [Nat.add_mul_mod_self_left]
        have hDivSub : (t - s * W) / s < W ↔ t / s < 2 * W := by
          rw [Nat.div_lt_iff_lt_mul hs, Nat.div_lt_iff_lt_mul hs]
          have hMul : 2 * W * s = 2 * (s * W) :=
            (Nat.mul_assoc 2 W s).trans (congrArg (2 * ·) (Nat.mul_comm W s))
          rw [hMul, Nat.mul_comm W s]
          omega
        simp only [decide_eq_true hLe, Bool.true_and, hNotDiv, and_false, decide_false,
          Bool.false_or, hSub, hDivSub]
    have hRec := repMask_testBit k (acc ||| (acc <<< (s * W))) s (2 * W) u hs (by omega) hNext
    rw [hRec, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 W, ← Nat.mul_assoc (2 ^ k)]

private theorem lane0Mask_testBit (u : Nat) :
    lane0Mask.testBit u = decide (u % 16 = 0 ∧ u / 16 < 512) := by
  have hOne : ∀ t, (1 : Nat).testBit t = decide (t % 16 = 0 ∧ t / 16 < 1) := by
    intro t
    by_cases ht : t = 0
    · subst ht; decide
    · have hBit : (1 : Nat).testBit t = false :=
        Bool.eq_false_iff.mpr fun h => ht (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      rw [hBit]
      symm
      exact decide_eq_false fun ⟨hM, hD⟩ => ht (by omega)
  have hRes := repMask_testBit 9 1 16 1 u (by decide) (by decide) hOne
  exact hRes

private theorem clMul_testBit (a b k : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (clMul a b).testBit k = decide (k < 512 ∧ polyCoeffSum a b k % 2 = 1) := by
  let S : Nat := ∑ j ∈ Finset.range 512, polyCoeffSum a b j * 2 ^ (16 * j)
  have hProd : spread16 a * spread16 b = S := by
    rw [spread16_spec a ha, spread16_spec b hb, Finset.sum_mul]
    simp only [Finset.mul_sum]
    have hStep1 :
        (∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
          (if a.testBit i then 2 ^ (16 * i) else 0) *
            (if b.testBit j then 2 ^ (16 * j) else 0)) =
        ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
          (if a.testBit i ∧ b.testBit j then 1 else 0) * 2 ^ (16 * (i + j)) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      cases h1 : a.testBit i <;> cases h2 : b.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, and_false, Nat.mul_zero, Nat.zero_mul]
      · simp only [↓reduceIte, and_self, Nat.one_mul, Nat.mul_add, Nat.pow_add]
    have hSwap :
        ∑ i ∈ Finset.range 256, ∑ u ∈ Finset.range 512, ∑ j ∈ Finset.range 256,
          (if i + j = u ∧ a.testBit i ∧ b.testBit j then 1 else 0) * 2 ^ (16 * u) =
        ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
          (if a.testBit i ∧ b.testBit j then 1 else 0) * 2 ^ (16 * (i + j)) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      have hiLt := Finset.mem_range.mp hi
      have hjLt := Finset.mem_range.mp hj
      rw [Finset.sum_eq_single (i + j)]
      · simp only [true_and]
      · intro u _ hne
        simp only [Ne.symm hne, false_and, ↓reduceIte, Nat.zero_mul]
      · intro habs; exfalso; exact habs (Finset.mem_range.mpr (by omega))
    rw [hStep1, ← hSwap, Finset.sum_comm]
    dsimp only [S]
    simp only [polyCoeffSum, Finset.sum_mul]
  have hBound : ∀ j, polyCoeffSum a b j < 2 ^ 16 := fun j =>
    lt_of_le_of_lt (polyCoeffSum_le a b j) (by decide)
  have hFoldBit : ∀ (M : Nat) (t : Nat),
      (foldOr M
        (fun j => if polyCoeffSum a b j % 2 == 1 then 1 <<< (16 * j) else 0)).testBit t =
        decide (t / 16 < M ∧ t % 16 = 0 ∧ polyCoeffSum a b (t / 16) % 2 = 1) := by
    intro M t
    induction M with
    | zero =>
      simp only [foldOr, Nat.zero_testBit, Nat.not_lt_zero, false_and, decide_false]
    | succ r ih =>
      rw [foldOr, Nat.testBit_or, ih]
      by_cases hm : t = 16 * r
      · subst hm
        have hDiv : (16 * r) / 16 = r := by omega
        have hMod : (16 * r) % 16 = 0 := by omega
        rw [hDiv, hMod]
        have hLtR : ¬ r < r := Nat.lt_irrefl r
        have hLtS : r < r + 1 := Nat.lt_succ_self r
        by_cases hp : polyCoeffSum a b r % 2 = 1
        · simp only [hp, beq_self_eq_true, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow_self, Bool.true_or, hLtS, and_self, decide_true]
        · have hpf : (polyCoeffSum a b r % 2 == 1) = false := beq_false_of_ne hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_or,
            hLtR, hp, and_false, decide_false]
      · have hB : (if polyCoeffSum a b r % 2 == 1 then 1 <<< (16 * r) else 0).testBit t =
            false := by
          split_ifs
          · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            exact decide_eq_false (Ne.symm hm)
          · exact Nat.zero_testBit t
        rw [hB, Bool.false_or]
        by_cases h0 : t % 16 = 0
        · have hNe : t / 16 ≠ r := by omega
          simp only [h0, show t / 16 < r + 1 ↔ t / 16 < r by omega]
        · simp only [h0, false_and, and_false, decide_false]
  have hLane0 : S &&& lane0Mask =
      foldOr 512
        (fun j => if polyCoeffSum a b j % 2 == 1 then 1 <<< (16 * j) else 0) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and, testBit_chunked_sum _ hBound, lane0Mask_testBit, hFoldBit]
    by_cases hLt : t / 16 < 512 <;> by_cases hM : t % 16 = 0
    · simp only [hLt, hM, ↓reduceIte, and_self, decide_true, Bool.and_true, true_and]
      rw [Nat.testBit_zero]
    · simp only [hLt, hM, ↓reduceIte, and_false, false_and, decide_false, Bool.and_false]
    · simp only [hLt, hM, ↓reduceIte, Bool.false_and, false_and, decide_false]
    · simp only [hLt, hM, ↓reduceIte, Bool.false_and, false_and, decide_false]
  have hBComp : ∀ j < 512, compress16 (1 <<< (16 * j)) = 2 ^ (1 * j) := fun j hj => by
    have hAll := eq_of_beq ((List.all_eq_true.mp compress16_basis_all) j (List.mem_range.mpr hj))
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hAll
  have hComp : clMul a b =
      ∑ j ∈ Finset.range 512, if polyCoeffSum a b j % 2 == 1 then 2 ^ (1 * j) else 0 := by
    unfold clMul
    rw [hProd, ← compress16_mask, hLane0]
    exact range_fold_lor_pow compress16 compress16_zero compress16_lor 1 16 512 (by decide) _
      hBComp 512 (le_refl 512)
  rw [hComp, testBit_sum_pow_mul 1 (by decide) (fun j => polyCoeffSum a b j % 2 == 1)
    (Finset.range 512) k]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, hi, heq, hp⟩
    rw [Nat.one_mul] at heq
    subst heq
    exact ⟨Finset.mem_range.mp hi, eq_of_beq hp⟩
  · rintro ⟨hk, hp⟩
    exact ⟨k, Finset.mem_range.mpr hk, (Nat.one_mul k).symm, beq_iff_eq.mpr hp⟩

private theorem clMul_lt_pow {a b M N K : Nat} (_hM0 : 0 < M) (_hN0 : 0 < N)
    (hM : M ≤ 256) (hN : N ≤ 256) (hK : M + N - 1 = K) (ha : a < 2 ^ M) (hb : b < 2 ^ N) :
    clMul a b < 2 ^ K := by
  subst hK
  apply lt_two_pow_of_testBit_eq_false
  intro k hk
  have ha256 : a < 2 ^ 256 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hM)
  have hb256 : b < 2 ^ 256 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hN)
  rw [clMul_testBit a b k ha256 hb256]
  have hSum0 : polyCoeffSum a b k = 0 := by
    unfold polyCoeffSum
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    split_ifs with h
    · exfalso
      rcases h with ⟨hij, hai, hbj⟩
      have hiLt : i < M := by
        by_contra hGe
        have hF := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : M ≤ i)))
        rw [hF] at hai
        contradiction
      have hjLt : j < N := by
        by_contra hGe
        have hF := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega : N ≤ j)))
        rw [hF] at hbj
        contradiction
      omega
    · rfl
  simp only [hSum0, Nat.zero_mod, zero_ne_one, and_false, decide_false]

private noncomputable def natToPoly : Nat → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 =>
    Polynomial.C (((n + 1) % 2 : Nat) : ZMod 2) + Polynomial.X * natToPoly ((n + 1) / 2)
  termination_by n => n

private theorem natToPoly_coeff (n k : Nat) :
    (natToPoly n).coeff k = if n.testBit k then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => rw [natToPoly, Polynomial.coeff_zero, Nat.zero_testBit]; rfl
    | succ m =>
      rw [natToPoly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        add_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
  | succ r ih =>
    cases n with
    | zero => rw [natToPoly, Polynomial.coeff_zero, Nat.zero_testBit]; rfl
    | succ m =>
      rw [natToPoly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
        ih ((m + 1) / 2), Nat.testBit_succ]

private theorem natToPoly_inj {a b : Nat} (h : natToPoly a = natToPoly b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) h
  rw [natToPoly_coeff, natToPoly_coeff] at hk
  cases ha : a.testBit k <;> cases hb : b.testBit k
  · rfl
  · rw [ha, hb] at hk; exact absurd hk (by decide)
  · rw [ha, hb] at hk; exact absurd hk (by decide)
  · rfl

private theorem natToPoly_zero : natToPoly 0 = 0 := by rw [natToPoly]

private theorem natToPoly_one : natToPoly 1 = 1 := by
  ext k
  rw [natToPoly_coeff, Polynomial.coeff_one]
  cases k with
  | zero => rfl
  | succ r =>
    have hF : (1 : Nat).testBit (r + 1) = false :=
      Bool.eq_false_iff.mpr fun h => Nat.succ_ne_zero r
        (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
    rw [hF]
    simp only [Bool.false_eq_true, Nat.succ_ne_zero, ↓reduceIte]

private theorem natToPoly_two : natToPoly 2 = Polynomial.X := by
  ext k
  rw [natToPoly_coeff, Polynomial.coeff_X]
  rcases k with _ | _ | r
  · rfl
  · rfl
  · have hF : Nat.testBit 2 (r + 2) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hNe : ¬ 1 = r + 2 := by omega
    simp only [hF, Bool.false_eq_true, hNe, ↓reduceIte]

private theorem natToPoly_xor (a b : Nat) :
    natToPoly (a ^^^ b) = natToPoly a + natToPoly b := by
  ext k
  simp only [Polynomial.coeff_add, natToPoly_coeff, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

private theorem poly_add_self_zmod2 (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

private theorem natToPoly_shiftLeft (n s : Nat) :
    natToPoly (n <<< s) = natToPoly n * Polynomial.X ^ s := by
  ext k
  rw [natToPoly_coeff, Nat.testBit_shiftLeft, Polynomial.coeff_mul_X_pow']
  by_cases h : s ≤ k
  · simp only [h, decide_true, Bool.true_and, ↓reduceIte, natToPoly_coeff]
  · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem natToPoly_shiftRight_add (n s : Nat) :
    natToPoly n = natToPoly (n >>> s) * Polynomial.X ^ s + natToPoly (n &&& ((1 <<< s) - 1)) := by
  ext k
  simp only [Polynomial.coeff_add, natToPoly_coeff, Polynomial.coeff_mul_X_pow',
    Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : s ≤ k
  · have hk : ¬ k < s := by omega
    simp only [h, ↓reduceIte, Nat.add_sub_cancel' h, Nat.testBit_mod_two_pow,
      decide_eq_false hk, Bool.false_and, Bool.false_eq_true, add_zero]
  · have hk : k < s := by omega
    simp only [h, ↓reduceIte, zero_add, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]

private theorem poly_finset_sum_coeff {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (ZMod 2)) (k : Nat) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Polynomial.coeff_zero]
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem natToPoly_degree_lt (n N : Nat) (hn : n < 2 ^ N) :
    (natToPoly n).degree < (N : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [natToPoly_coeff]
  have hF : n.testBit m = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hm))
  simp only [hF, Bool.false_eq_true, ↓reduceIte]

private theorem natToPoly_eq_sum (x N : Nat) (hx : x < 2 ^ N) :
    natToPoly x = ∑ i ∈ Finset.range N, if x.testBit i then Polynomial.X ^ i else 0 := by
  ext k
  rw [natToPoly_coeff, poly_finset_sum_coeff]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k]
    · split
      · simp only [Polynomial.coeff_X_pow_self]
      · exact Polynomial.coeff_zero k
    · intro b _ hne
      split
      · simp only [Polynomial.coeff_X_pow, Ne.symm hne, ↓reduceIte]
      · exact Polynomial.coeff_zero k
    · intro habs; exfalso; exact habs (Finset.mem_range.mpr hk)
  · have hF : x.testBit k = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hbLt := Finset.mem_range.mp hb
    split
    · simp only [Polynomial.coeff_X_pow, show ¬ k = b by omega, ↓reduceIte]
    · exact Polynomial.coeff_zero k

private theorem natCast_zmod2 (m : Nat) :
    ((m : Nat) : ZMod 2) = if m % 2 = 1 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    subst hk
    have hz : ((2 * k : Nat) : ZMod 2) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
    simp only [hz, h0, zero_ne_one, ↓reduceIte]
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    subst hk
    have ho : ((2 * k + 1 : Nat) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    simp only [ho, h1, ↓reduceIte]

private theorem natToPoly_clMul (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    natToPoly (clMul a b) = natToPoly a * natToPoly b := by
  rw [natToPoly_eq_sum a 256 ha, natToPoly_eq_sum b 256 hb, Finset.sum_mul]
  simp only [Finset.mul_sum]
  have hProd : (∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
      (if a.testBit i = true then (Polynomial.X : Polynomial (ZMod 2)) ^ i else 0) *
      (if b.testBit j = true then Polynomial.X ^ j else 0)) =
      ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
        if a.testBit i = true ∧ b.testBit j = true then
          (Polynomial.X : Polynomial (ZMod 2)) ^ (i + j) else 0 := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    cases h1 : a.testBit i <;> cases h2 : b.testBit j
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, zero_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, zero_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, and_false, mul_zero]
    · simp only [↓reduceIte, and_self, pow_add]
  rw [hProd]
  ext k
  rw [natToPoly_coeff, clMul_testBit a b k ha hb, poly_finset_sum_coeff]
  have hInner : (∑ i ∈ Finset.range 256,
      (∑ j ∈ Finset.range 256,
        if a.testBit i = true ∧ b.testBit j = true then
          (Polynomial.X : Polynomial (ZMod 2)) ^ (i + j) else 0).coeff k) =
      ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
        (if a.testBit i = true ∧ b.testBit j = true then
          (Polynomial.X : Polynomial (ZMod 2)) ^ (i + j) else 0).coeff k := by
    apply Finset.sum_congr rfl; intro i _; exact poly_finset_sum_coeff _ _ k
  rw [hInner]
  have hCoeff : (∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
      (if a.testBit i = true ∧ b.testBit j = true then
        (Polynomial.X : Polynomial (ZMod 2)) ^ (i + j) else 0).coeff k) =
      ((polyCoeffSum a b k : Nat) : ZMod 2) := by
    unfold polyCoeffSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro j _
    by_cases h1 : i + j = k <;> cases h2 : a.testBit i <;> cases h3 : b.testBit j
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Polynomial.coeff_zero, Nat.cast_zero]
    · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, Polynomial.coeff_zero,
        Nat.cast_zero]
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Polynomial.coeff_zero, Nat.cast_zero]
    · simp only [h1, and_self, ↓reduceIte, Polynomial.coeff_X_pow_self, Nat.cast_one]
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Polynomial.coeff_zero, Nat.cast_zero]
    · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, Polynomial.coeff_zero,
        Nat.cast_zero]
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Polynomial.coeff_zero, Nat.cast_zero]
    · simp only [h1, false_and, and_self, ↓reduceIte, Polynomial.coeff_X_pow, Ne.symm h1,
        Nat.cast_zero]
  rw [hCoeff, natCast_zmod2]
  by_cases hk : k < 512
  · simp only [hk, true_and, decide_eq_true_eq]
  · have hS0 : polyCoeffSum a b k = 0 := by
      unfold polyCoeffSum
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro j hj
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      split_ifs with h
      · exfalso; omega
      · rfl
    simp only [hk, false_and, decide_false, Bool.false_eq_true, hS0, Nat.zero_mod, zero_ne_one,
      ↓reduceIte]

private noncomputable def charPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 256 + natToPoly pLow

private theorem charPoly_monic : charPoly.Monic :=
  Polynomial.monic_X_pow_add (natToPoly_degree_lt pLow 256 pLow_lt)

private theorem charPoly_degree : charPoly.degree = (256 : WithBot ℕ) := by
  have hLt : (natToPoly pLow).degree < (Polynomial.X ^ 256 : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]
    exact natToPoly_degree_lt pLow 256 pLow_lt
  unfold charPoly
  rw [Polynomial.degree_add_eq_left_of_degree_lt hLt, Polynomial.degree_X_pow]
  rfl

private theorem degree_mul_X_pow_lt {S : Polynomial (ZMod 2)} {m N : Nat}
    (h : (S * Polynomial.X ^ m).degree < ((N + m : Nat) : WithBot ℕ)) :
    S.degree < (N : WithBot ℕ) := by
  by_cases hS : S = 0
  · subst hS
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe N
  · have hMul : (S * Polynomial.X ^ m).degree = S.degree + (m : WithBot ℕ) := by
      have hNe : S.leadingCoeff * ((Polynomial.X : Polynomial (ZMod 2)) ^ m).leadingCoeff ≠ 0 := by
        rw [(Polynomial.monic_X_pow m).leadingCoeff, mul_one]
        exact Polynomial.leadingCoeff_ne_zero.mpr hS
      rw [Polynomial.degree_mul' hNe, Polynomial.degree_X_pow]
    rw [hMul] at h
    rw [Polynomial.degree_eq_natDegree hS] at h ⊢
    have hNat : S.natDegree + m < N + m :=
      Nat.cast_lt.mp (show ((S.natDegree + m : Nat) : WithBot ℕ) < ((N + m : Nat) : WithBot ℕ)
        from h)
    exact Nat.cast_lt.mpr (Nat.lt_of_add_lt_add_right hNat)

private theorem modByMonic_mul_left (p q : Polynomial (ZMod 2)) :
    modByMonic (modByMonic p charPoly * q) charPoly = modByMonic (p * q) charPoly := by
  have hIdem : modByMonic (modByMonic p charPoly) charPoly = modByMonic p charPoly :=
    (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr
      (Polynomial.degree_modByMonic_lt _ charPoly_monic)
  rw [Polynomial.mul_modByMonic _ _ charPoly, hIdem, ← Polynomial.mul_modByMonic p q charPoly]

private theorem modByMonic_mul_right (p q : Polynomial (ZMod 2)) :
    modByMonic (p * modByMonic q charPoly) charPoly = modByMonic (p * q) charPoly := by
  have hIdem : modByMonic (modByMonic q charPoly) charPoly = modByMonic q charPoly :=
    (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr
      (Polynomial.degree_modByMonic_lt _ charPoly_monic)
  rw [Polynomial.mul_modByMonic _ _ charPoly, hIdem, ← Polynomial.mul_modByMonic p q charPoly]

private theorem add_charPoly_modByMonic (p : Polynomial (ZMod 2)) :
    modByMonic (p + charPoly) charPoly = modByMonic p charPoly := by
  rw [Polynomial.add_modByMonic, Polynomial.modByMonic_self charPoly_monic, add_zero]

private theorem withBot_add_lt {a b : WithBot ℕ} {m n : Nat}
    (ha : a < (m : WithBot ℕ)) (hb : b < (n : WithBot ℕ)) :
    a + b < ((m + n : Nat) : WithBot ℕ) := by
  cases a with
  | bot => rw [WithBot.bot_add]; exact WithBot.bot_lt_coe _
  | coe x =>
    cases b with
    | bot => rw [WithBot.add_bot]; exact WithBot.bot_lt_coe _
    | coe y =>
      have hx : x < m := Nat.cast_lt.mp ha
      have hy : y < n := Nat.cast_lt.mp hb
      change ((x + y : Nat) : WithBot ℕ) < ((m + n : Nat) : WithBot ℕ)
      exact Nat.cast_lt.mpr (Nat.add_lt_add hx hy)

private def barrettR0 : Nat :=
  (clMul barrettQ0 pLow ^^^ (barrettQ0 <<< 256)) ^^^ (1 <<< 511)

private theorem barrettR0_deg : (natToPoly barrettR0).degree < (256 : WithBot ℕ) :=
  natToPoly_degree_lt barrettR0 256 barrett_rem_bound

private theorem barrettR0_poly :
    natToPoly barrettR0 = natToPoly barrettQ0 * charPoly + Polynomial.X ^ 511 := by
  unfold barrettR0
  rw [natToPoly_xor, natToPoly_xor, natToPoly_clMul barrettQ0 pLow barrettQ0_lt pLow_lt,
    natToPoly_shiftLeft, natToPoly_shiftLeft, natToPoly_one, one_mul]
  unfold charPoly
  rw [mul_add, add_comm (natToPoly barrettQ0 * Polynomial.X ^ 256)]

private theorem barrett_alg {c M q R0 : Nat}
    (hcHiLt : c >>> 256 < 2 ^ 255) (hcLoLt : c &&& mask256 < 2 ^ 256)
    (hq : q = M >>> 255) (hqLt : q < 2 ^ 255) (hmLoLt : M &&& mask255 < 2 ^ 255)
    (hR0Deg : (natToPoly R0).degree < (256 : WithBot ℕ))
    (hR0Poly : natToPoly R0 = natToPoly barrettQ0 * charPoly + Polynomial.X ^ 511)
    (hMPoly : natToPoly M = natToPoly (c >>> 256) * natToPoly barrettQ0) :
    natToPoly ((c ^^^ clMul q pLow) &&& mask256) = modByMonic (natToPoly c) charPoly := by
  have hqLt256 : q < 2 ^ 256 := lt_trans hqLt (two_pow_lt_two_pow (by decide : 255 < 256))
  have hOutLt : (c ^^^ clMul q pLow) &&& mask256 < 2 ^ 256 := and_mask256_lt _
  have hMDecomp : natToPoly M = natToPoly q * Polynomial.X ^ 255 + natToPoly (M &&& mask255) := by
    rw [hq, mask255_def]
    exact natToPoly_shiftRight_add M 255
  have hCDecomp : natToPoly c = natToPoly (c >>> 256) * Polynomial.X ^ 256 +
      natToPoly (c &&& mask256) := by
    rw [mask256_def]
    exact natToPoly_shiftRight_add c 256
  let S : Polynomial (ZMod 2) :=
    natToPoly q * charPoly + natToPoly (c >>> 256) * Polynomial.X ^ 256
  have hSX : S * Polynomial.X ^ 255 =
      natToPoly (c >>> 256) * natToPoly R0 + natToPoly (M &&& mask255) * charPoly := by
    have hPow :
        (Polynomial.X : Polynomial (ZMod 2)) ^ 511 = Polynomial.X ^ 256 * Polynomial.X ^ 255 := by
      rw [← pow_add]
    have hZ1 := poly_add_self_zmod2 (natToPoly (M &&& mask255) * charPoly)
    have h1 : S * Polynomial.X ^ 255 =
        S * Polynomial.X ^ 255 +
          (natToPoly (M &&& mask255) * charPoly + natToPoly (M &&& mask255) * charPoly) := by
      rw [hZ1, add_zero]
    have h2 : S * Polynomial.X ^ 255 +
          (natToPoly (M &&& mask255) * charPoly + natToPoly (M &&& mask255) * charPoly) =
        (natToPoly q * Polynomial.X ^ 255 + natToPoly (M &&& mask255)) * charPoly +
          natToPoly (c >>> 256) * Polynomial.X ^ 511 +
          natToPoly (M &&& mask255) * charPoly := by
      dsimp only [S]
      rw [add_mul, mul_right_comm (natToPoly q) charPoly, mul_assoc (natToPoly (c >>> 256)),
        ← hPow, ← add_assoc, add_right_comm (natToPoly q * Polynomial.X ^ 255 * charPoly),
        ← add_mul]
    have h3 : (natToPoly q * Polynomial.X ^ 255 + natToPoly (M &&& mask255)) * charPoly +
          natToPoly (c >>> 256) * Polynomial.X ^ 511 +
          natToPoly (M &&& mask255) * charPoly =
        natToPoly (c >>> 256) * (natToPoly barrettQ0 * charPoly + Polynomial.X ^ 511) +
          natToPoly (M &&& mask255) * charPoly := by
      rw [← hMDecomp, hMPoly, mul_assoc, ← mul_add]
    exact h1.trans (h2.trans (h3.trans (by rw [← hR0Poly])))
  have hDeg1 : (natToPoly (c >>> 256) * natToPoly R0).degree < (511 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    exact withBot_add_lt (natToPoly_degree_lt _ 255 hcHiLt) hR0Deg
  have hDeg2 : (natToPoly (M &&& mask255) * charPoly).degree < (511 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    rw [charPoly_degree]
    exact WithBot.add_lt_add_right WithBot.coe_ne_bot (natToPoly_degree_lt _ 255 hmLoLt)
  have hSDeg : S.degree < (256 : WithBot ℕ) := by
    apply degree_mul_X_pow_lt (m := 255) (N := 256)
    rw [hSX]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hDeg1 hDeg2)
  let rem : Polynomial (ZMod 2) := S + natToPoly (c &&& mask256)
  have hRemDeg : rem.degree < charPoly.degree := by
    rw [charPoly_degree]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt hSDeg (natToPoly_degree_lt _ 256 hcLoLt))
  have hRemEq : rem = natToPoly q * charPoly + natToPoly c := by
    dsimp only [rem, S]
    rw [hCDecomp, add_assoc]
  have hDiv : rem + charPoly * natToPoly q = natToPoly c := by
    rw [hRemEq, mul_comm (natToPoly q) charPoly, add_comm (charPoly * natToPoly q), add_assoc,
      poly_add_self_zmod2, add_zero]
  have hMod : modByMonic (natToPoly c) charPoly = rem :=
    (Polynomial.div_modByMonic_unique (natToPoly q) rem charPoly_monic ⟨hDiv, hRemDeg⟩).2
  rw [hMod]
  ext k
  by_cases hk : k < 256
  · have hMaskBit : ∀ u, ((u &&& mask256).testBit k) = u.testBit k := fun u => by
      rw [and_mask256_testBit, decide_eq_true hk, Bool.true_and]
    rw [natToPoly_coeff, hMaskBit]
    have hXorBit : natToPoly (c ^^^ clMul q pLow) =
        natToPoly c + natToPoly q * natToPoly pLow := by
      rw [natToPoly_xor, natToPoly_clMul q pLow hqLt256 pLow_lt]
    have hRemSum : rem = (natToPoly c + natToPoly q * natToPoly pLow) +
        natToPoly q * Polynomial.X ^ 256 := by
      rw [hRemEq]; unfold charPoly
      rw [mul_add, add_comm (natToPoly q * Polynomial.X ^ 256), add_comm (natToPoly q * _ + _),
        ← add_assoc]
    have hX256 : (natToPoly q * Polynomial.X ^ 256).coeff k = 0 := by
      rw [Polynomial.coeff_mul_X_pow']
      simp only [show ¬ 256 ≤ k by omega, ↓reduceIte]
    rw [hRemSum, Polynomial.coeff_add, hX256, add_zero, ← hXorBit, natToPoly_coeff]
  · have hRemZero : rem.coeff k = 0 := by
      rw [charPoly_degree] at hRemDeg
      exact (Polynomial.degree_lt_iff_coeff_zero _ 256).mp hRemDeg k (by omega)
    have hOutZero : (natToPoly ((c ^^^ clMul q pLow) &&& mask256)).coeff k = 0 := by
      have hLtK : (natToPoly ((c ^^^ clMul q pLow) &&& mask256)).degree < (256 : WithBot ℕ) :=
        natToPoly_degree_lt _ 256 hOutLt
      exact (Polynomial.degree_lt_iff_coeff_zero _ 256).mp hLtK k (by omega)
    rw [hRemZero, hOutZero]

set_option exponentiation.threshold 1024 in
private theorem natToPoly_polyMul {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    polyMul a b < 2 ^ 256 ∧
      natToPoly (polyMul a b) = modByMonic (natToPoly a * natToPoly b) charPoly := by
  unfold polyMul
  dsimp only
  set c := clMul a b
  have hcLt : c < 2 ^ 511 :=
    clMul_lt_pow (by decide) (by decide) (le_refl 256) (le_refl 256) rfl ha hb
  have hcHiLt : c >>> 256 < 2 ^ 255 := by
    have h511 : (2 : Nat) ^ 256 * 2 ^ 255 = 2 ^ 511 := by
      have h : 256 + 255 = 511 := by decide
      rw [← Nat.pow_add, h]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [h511]; exact hcLt)
  have hMLt : clMul (c >>> 256) barrettQ0 < 2 ^ 510 :=
    clMul_lt_pow (by decide) (by decide) (by decide) (le_refl 256) rfl hcHiLt barrettQ0_lt
  set M := clMul (c >>> 256) barrettQ0
  set q := M >>> 255
  have hqLt : q < 2 ^ 255 := by
    have h510 : (2 : Nat) ^ 255 * 2 ^ 255 = 2 ^ 510 := by
      have h : 255 + 255 = 510 := by decide
      rw [← Nat.pow_add, h]
    simp only [q, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [h510]; exact hMLt)
  have hMPoly : natToPoly M = natToPoly (c >>> 256) * natToPoly barrettQ0 :=
    natToPoly_clMul (c >>> 256) barrettQ0
      (lt_trans hcHiLt (two_pow_lt_two_pow (by decide : 255 < 256))) barrettQ0_lt
  refine ⟨and_mask256_lt _, ?_⟩
  rw [← natToPoly_clMul a b ha hb]
  exact barrett_alg hcHiLt (and_mask256_lt c) rfl hqLt (and_mask255_lt M) barrettR0_deg
    barrettR0_poly hMPoly

private theorem poly_pow_modByMonic_idem (f : Polynomial (ZMod 2)) (m : Nat) :
    modByMonic (modByMonic f charPoly ^ m) charPoly = modByMonic (f ^ m) charPoly := by
  induction m with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ, modByMonic_mul_right, ← modByMonic_mul_left, ih, modByMonic_mul_left]

private theorem natToPoly_polyPowGo :
    ∀ (fuel a e acc : Nat), e < 2 ^ fuel → a < 2 ^ 256 → acc < 2 ^ 256 →
      polyPowGo fuel a e acc < 2 ^ 256 ∧
        natToPoly (polyPowGo fuel a e acc) =
          modByMonic (natToPoly acc * natToPoly a ^ e) charPoly
  | 0, a, e, acc, he, _, hacc => by
    have he0 : e = 0 := by omega
    subst he0
    simp only [polyPowGo, pow_zero, mul_one]
    have hDegAcc : (natToPoly acc).degree < charPoly.degree := by
      rw [charPoly_degree]
      exact natToPoly_degree_lt acc 256 hacc
    have hMod := (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr hDegAcc
    exact ⟨hacc, hMod.symm⟩
  | fuel + 1, a, e, acc, he, ha, hacc => by
    rw [polyPowGo]
    by_cases hE0 : e = 0
    · subst hE0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      have hDegAcc : (natToPoly acc).degree < charPoly.degree := by
        rw [charPoly_degree]
        exact natToPoly_degree_lt acc 256 hacc
      have hMod := (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr hDegAcc
      exact ⟨hacc, hMod.symm⟩
    · have hE0B : (e == 0) = false := beq_false_of_ne hE0
      simp only [hE0B, Bool.false_eq_true, ↓reduceIte]
      have hR1 : e >>> 1 = e / 2 := by rw [Nat.shiftRight_eq_div_pow]
      have hEHalfLt : e >>> 1 < 2 ^ fuel := by
        rw [hR1]
        exact Nat.div_lt_of_lt_mul
          (lt_of_lt_of_le he (by rw [Nat.pow_succ, Nat.mul_comm]))
      have hAnd1 : e &&& 1 = e % 2 := Nat.and_one_is_mod e
      have hAcc1Spec :
          let acc1 := if e &&& 1 == 1 then (if acc == 1 then a else polyMul acc a) else acc
          acc1 < 2 ^ 256 ∧
            natToPoly acc1 =
              modByMonic (natToPoly acc * natToPoly a ^ (e % 2)) charPoly := by
        by_cases hOdd : (e &&& 1 == 1) = true
        · have hEMod : e % 2 = 1 := by have := eq_of_beq hOdd; omega
          simp only [hOdd, ↓reduceIte, hEMod, pow_one]
          by_cases hAccOne : acc = 1
          · subst hAccOne
            simp only [beq_self_eq_true, ↓reduceIte, natToPoly_one, one_mul]
            have hDegA : (natToPoly a).degree < charPoly.degree := by
              rw [charPoly_degree]; exact natToPoly_degree_lt a 256 ha
            exact ⟨ha, ((Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr hDegA).symm⟩
          · simp only [beq_false_of_ne hAccOne, Bool.false_eq_true, ↓reduceIte]
            exact natToPoly_polyMul hacc ha
        · have hOddF : (e &&& 1 == 1) = false := Bool.eq_false_iff.mpr hOdd
          have hEMod : e % 2 = 0 := by
            have hModLt := Nat.mod_lt e (by decide : 0 < 2)
            have hNe : e % 2 ≠ 1 := fun h => hOdd (by rw [hAnd1, h]; rfl)
            omega
          simp only [hOddF, Bool.false_eq_true, ↓reduceIte, hEMod, pow_zero, mul_one]
          have hDegAcc : (natToPoly acc).degree < charPoly.degree := by
            rw [charPoly_degree]; exact natToPoly_degree_lt acc 256 hacc
          exact ⟨hacc, ((Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr hDegAcc).symm⟩
      dsimp only at hAcc1Spec ⊢
      obtain ⟨hAcc1Lt, hAcc1Poly⟩ := hAcc1Spec
      by_cases hE1Zero : e >>> 1 = 0
      · simp only [hE1Zero, beq_self_eq_true, ↓reduceIte]
        have hEqMod : e % 2 = e := by omega
        rw [hEqMod] at hAcc1Poly
        exact ⟨hAcc1Lt, hAcc1Poly⟩
      · simp only [beq_false_of_ne hE1Zero, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨haSqLt, haSqPoly⟩ := natToPoly_polyMul ha ha
        obtain ⟨hResLt, hResPoly⟩ := natToPoly_polyPowGo fuel (polyMul a a) (e >>> 1) _
          hEHalfLt haSqLt hAcc1Lt
        refine ⟨hResLt, hResPoly.trans ?_⟩
        rw [hAcc1Poly, haSqPoly, modByMonic_mul_left, ← modByMonic_mul_right,
          poly_pow_modByMonic_idem, modByMonic_mul_right]
        have heEq : e = e % 2 + 2 * (e >>> 1) := by omega
        have hExpEq : (natToPoly acc * natToPoly a ^ (e % 2)) *
            (natToPoly a * natToPoly a) ^ (e >>> 1) = natToPoly acc * natToPoly a ^ e := by
          conv_rhs => rw [heEq, pow_add, pow_mul, sq]
          rw [mul_assoc]
        rw [hExpEq]

private theorem natToPoly_polyPow (a e : Nat) (he : e < 2 ^ 257) (ha : a < 2 ^ 256) :
    polyPow a e < 2 ^ 256 ∧ natToPoly (polyPow a e) = modByMonic (natToPoly a ^ e) charPoly := by
  have h := natToPoly_polyPowGo 257 a e 1 he ha one_lt_pow256
  rw [natToPoly_one, one_mul] at h
  exact h

private theorem natToPoly_polyPow2Pow :
    ∀ (k a : Nat), a < 2 ^ 256 →
      polyPow2Pow a k < 2 ^ 256 ∧
        natToPoly (polyPow2Pow a k) = modByMonic (natToPoly a ^ (2 ^ k)) charPoly
  | 0, a, ha => by
    simp only [polyPow2Pow, Nat.pow_zero, pow_one]
    have hDeg : (natToPoly a).degree < charPoly.degree := by
      rw [charPoly_degree]; exact natToPoly_degree_lt a 256 ha
    exact ⟨ha, ((Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr hDeg).symm⟩
  | k + 1, a, ha => by
    simp only [polyPow2Pow]
    obtain ⟨hSqLt, hSqPoly⟩ := natToPoly_polyMul ha ha
    obtain ⟨hResLt, hResPoly⟩ := natToPoly_polyPow2Pow k (polyMul a a) hSqLt
    refine ⟨hResLt, hResPoly.trans ?_⟩
    rw [hSqPoly, poly_pow_modByMonic_idem, ← sq, ← pow_mul, Nat.pow_succ, Nat.mul_comm]

private theorem natToPoly_polyPow2M1 :
    ∀ (r a : Nat), a < 2 ^ 256 →
      polyPow2M1 a r < 2 ^ 256 ∧
        natToPoly (polyPow2M1 a r) = modByMonic (natToPoly a ^ (2 ^ (2 ^ r) - 1)) charPoly
  | 0, a, ha => by
    simp only [polyPow2M1, Nat.pow_zero, Nat.pow_one]
    rw [show (2 : Nat) - 1 = 1 from rfl, pow_one]
    have hDeg : (natToPoly a).degree < charPoly.degree := by
      rw [charPoly_degree]; exact natToPoly_degree_lt a 256 ha
    exact ⟨ha, ((Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr hDeg).symm⟩
  | r + 1, a, ha => by
    simp only [polyPow2M1]
    obtain ⟨hxLt, hxPoly⟩ := natToPoly_polyPow2M1 r a ha
    obtain ⟨hpLt, hpPoly⟩ := natToPoly_polyPow2Pow (2 ^ r) (polyPow2M1 a r) hxLt
    obtain ⟨hmLt, hmPoly⟩ := natToPoly_polyMul hpLt hxLt
    refine ⟨hmLt, hmPoly.trans ?_⟩
    rw [hpPoly, hxPoly, modByMonic_mul_left, modByMonic_mul_right,
      ← modByMonic_mul_left, poly_pow_modByMonic_idem, modByMonic_mul_left, ← pow_mul, ← pow_add]
    have hPos : 1 ≤ 2 ^ (2 ^ r) := Nat.one_le_two_pow
    have hExp : (2 ^ (2 ^ r) - 1) * 2 ^ (2 ^ r) + (2 ^ (2 ^ r) - 1) =
        2 ^ (2 ^ (r + 1)) - 1 := by
      set M := 2 ^ (2 ^ r)
      have hM2 : 2 ^ (2 ^ (r + 1)) = M * M := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      rw [hM2]
      have hEq : (M - 1) * M + (M - 1) + 1 = M * M := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hPos, Nat.sub_mul, Nat.one_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left M hPos)]
      omega
    rw [hExp]

private def powModGo (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, a, e, acc =>
    if e == 0 then acc
    else
      let acc1 := if e &&& 1 == 1 then (acc * a) % p else acc
      powModGo p fuel ((a * a) % p) (e >>> 1) acc1

private def powMod (a e p : Nat) : Nat := powModGo p 75 (a % p) e (1 % p)

private theorem powModGo_spec (p : Nat) (hp : 1 < p) :
    ∀ fuel a e acc : Nat, e < 2 ^ fuel → acc < p →
      powModGo p fuel a e acc < p ∧
        ((powModGo p fuel a e acc : Nat) : ZMod p) = (acc : ZMod p) * (a : ZMod p) ^ e
  | 0, _, e, acc, he, hacc => by
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModGo, pow_zero, mul_one]
    exact ⟨hacc, trivial⟩
  | fuel + 1, a, e, acc, he, hacc => by
    rw [powModGo]
    by_cases hE0 : e = 0
    · subst hE0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      exact ⟨hacc, trivial⟩
    · have hE0B : (e == 0) = false := beq_false_of_ne hE0
      simp only [hE0B, Bool.false_eq_true, ↓reduceIte]
      have hR1 : e >>> 1 = e / 2 := by rw [Nat.shiftRight_eq_div_pow]
      have hEHalf : e >>> 1 < 2 ^ fuel := by
        rw [hR1]
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le he (by rw [Nat.pow_succ, Nat.mul_comm]))
      have hp0 : 0 < p := by omega
      have hAnd1 : e &&& 1 = e % 2 := Nat.and_one_is_mod e
      by_cases hOdd : (e &&& 1 == 1) = true
      · simp only [hOdd, ↓reduceIte]
        have hAcc1Lt : (acc * a) % p < p := Nat.mod_lt _ hp0
        obtain ⟨hRLt, hRCast⟩ :=
          powModGo_spec p hp fuel ((a * a) % p) (e >>> 1) ((acc * a) % p) hEHalf hAcc1Lt
        refine ⟨hRLt, hRCast.trans ?_⟩
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
        have hEMod : e % 2 = 1 := by have := eq_of_beq hOdd; omega
        have heEq : e = 2 * (e >>> 1) + 1 := by omega
        conv_rhs => rw [heEq, pow_add, pow_one, pow_mul, sq]
        rw [mul_assoc, mul_comm (a : ZMod p) _]
      · have hOddF : (e &&& 1 == 1) = false := Bool.eq_false_iff.mpr hOdd
        simp only [hOddF, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hRLt, hRCast⟩ := powModGo_spec p hp fuel ((a * a) % p) (e >>> 1) acc
          hEHalf hacc
        refine ⟨hRLt, hRCast.trans ?_⟩
        rw [ZMod.natCast_mod, Nat.cast_mul]
        have hEMod : e % 2 = 0 := by
          have hModLt := Nat.mod_lt e (by decide : 0 < 2)
          have hNe : e % 2 ≠ 1 := fun h => hOdd (by rw [hAnd1, h]; rfl)
          omega
        have heEq : e = 2 * (e >>> 1) := by omega
        conv_rhs => rw [heEq, pow_mul, sq]

private theorem prime_dvd_factor_prod (q : Nat) (hq : q.Prime) :
    ∀ factors : List (Nat × Nat), (∀ pq ∈ factors, pq.1.Prime) →
      q ∣ (factors.map fun pq => pq.1 ^ pq.2).prod →
      ∃ pq ∈ factors, q = pq.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | pq :: rest, hPrimes, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hHead | hTail
    · rcases (hPrimes pq List.mem_cons_self).eq_one_or_self_of_dvd q
          (hq.dvd_of_dvd_pow hHead) with h1 | hEq
      · exact absurd h1 hq.ne_one
      · exact ⟨pq, List.mem_cons_self, hEq⟩
    · obtain ⟨w, hw, hEq⟩ := prime_dvd_factor_prod q hq rest
        (fun x hx => hPrimes x (List.mem_cons_of_mem _ hx)) hTail
      exact ⟨w, List.mem_cons_of_mem _ hw, hEq⟩

private theorem prime_of_lucas (p a : Nat) (factors : List (Nat × Nat))
    (hp1 : 1 < p) (hBound : p - 1 < 2 ^ 75)
    (hProd : (factors.map fun pq => pq.1 ^ pq.2).prod = p - 1)
    (hPrimes : ∀ pq ∈ factors, pq.1.Prime)
    (hTop : powMod a (p - 1) p = 1)
    (hDivs : factors.all (fun pq => powMod a ((p - 1) / pq.1) p != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have hSpec := (powModGo_spec p hp1 75 (a % p) (p - 1) (1 % p) hBound
      (Nat.mod_lt _ (by omega))).2
    change ((powMod a (p - 1) p : Nat) : ZMod p) = _ at hSpec
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_one, one_mul, hTop, Nat.cast_one] at hSpec
    exact hSpec.symm
  · intro q hq hqDvd
    rw [← hProd] at hqDvd
    obtain ⟨pq, hpqMem, hqEq⟩ := prime_dvd_factor_prod q hq factors hPrimes hqDvd
    subst hqEq
    have hNeOne : powMod a ((p - 1) / pq.1) p ≠ 1 := by
      have hB := (List.all_eq_true.mp hDivs) pq hpqMem
      exact bne_iff_ne.mp hB
    have hSub : (p - 1) / pq.1 < 2 ^ 75 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hBound
    have hRL1 := powModGo_spec p hp1 75 (a % p) ((p - 1) / pq.1) (1 % p) hSub
      (Nat.mod_lt _ (by omega))
    change powMod a ((p - 1) / pq.1) p < p ∧
      ((powMod a ((p - 1) / pq.1) p : Nat) : ZMod p) =
        ((1 % p : Nat) : ZMod p) * ((a % p : Nat) : ZMod p) ^ ((p - 1) / pq.1) at hRL1
    have : Fact (1 < p) := ⟨hp1⟩
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_one, one_mul] at hRL1
    rw [← hRL1.2]
    intro hCastOne
    have hVal := congrArg ZMod.val hCastOne
    rw [ZMod.val_natCast, ZMod.val_one p, Nat.mod_eq_of_lt hRL1.1] at hVal
    exact hNeOne hVal
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_1783 : Nat.Prime 1783 := by
  refine prime_of_lucas 1783 10
    [(2, 1), (3, 4), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_11

private theorem prime_2203 : Nat.Prime 2203 := by
  refine prime_of_lucas 2203 5
    [(2, 1), (3, 1), (367, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_367

private theorem prime_12497 : Nat.Prime 12497 := by
  refine prime_of_lucas 12497 3
    [(2, 4), (11, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_11
  · rw [h2]; exact prime_71

private theorem prime_16657 : Nat.Prime 16657 := by
  refine prime_of_lucas 16657 5
    [(2, 4), (3, 1), (347, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_347

private theorem prime_17449 : Nat.Prime 17449 := by
  refine prime_of_lucas 17449 14
    [(2, 3), (3, 1), (727, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_727

private theorem prime_52673 : Nat.Prime 52673 := by
  refine prime_of_lucas 52673 3
    [(2, 6), (823, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_823

private theorem prime_65537 : Nat.Prime 65537 := by
  refine prime_of_lucas 65537 3
    [(2, 16)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rw [hpq]; exact prime_2

private theorem prime_166571 : Nat.Prime 166571 := by
  refine prime_of_lucas 166571 2
    [(2, 1), (5, 1), (16657, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_5
  · rw [h2]; exact prime_16657

private theorem prime_274177 : Nat.Prime 274177 := by
  refine prime_of_lucas 274177 5
    [(2, 8), (3, 2), (7, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_7
  · rw [h3]; exact prime_17

private theorem prime_1896229 : Nat.Prime 1896229 := by
  refine prime_of_lucas 1896229 2
    [(2, 2), (3, 2), (52673, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_52673

private theorem prime_2998279 : Nat.Prime 2998279 := by
  refine prime_of_lucas 2998279 3
    [(2, 1), (3, 2), (166571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_166571

private theorem prime_6700417 : Nat.Prime 6700417 := by
  refine prime_of_lucas 6700417 5
    [(2, 7), (3, 1), (17449, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_17449

private theorem prime_6939437 : Nat.Prime 6939437 := by
  refine prime_of_lucas 6939437 2
    [(2, 2), (7, 1), (139, 1), (1783, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_7
  · rw [h2]; exact prime_139
  · rw [h3]; exact prime_1783

private theorem prime_55515497 : Nat.Prime 55515497 := by
  refine prime_of_lucas 55515497 3
    [(2, 3), (6939437, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_6939437

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine prime_of_lucas 18533742247 6
    [(2, 1), (3, 3), (181, 1), (1896229, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_181
  · rw [h3]; exact prime_1896229

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine prime_of_lucas 733803839347 2
    [(2, 1), (3, 1), (2203, 1), (55515497, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_2203
  · rw [h3]; exact prime_55515497

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine prime_of_lucas 67280421310721 3
    [(2, 8), (5, 1), (47, 1), (373, 1), (2998279, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3 | h4
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_5
  · rw [h2]; exact prime_47
  · rw [h3]; exact prime_373
  · rw [h4]; exact prime_2998279

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine prime_of_lucas 116503103764643 2
    [(2, 1), (7, 1), (449, 1), (18533742247, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_7
  · rw [h2]; exact prime_449
  · rw [h3]; exact prime_18533742247

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine prime_of_lucas 59649589127497217 3
    [(2, 9), (116503103764643, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_116503103764643

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine prime_of_lucas 5704689200685129054721 21
    [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun pq hpq => ?_) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with h0 | h1 | h2 | h3 | h4
  · rw [h0]; exact prime_2
  · rw [h1]; exact prime_3
  · rw [h2]; exact prime_5
  · rw [h3]; exact prime_12497
  · rw [h4]; exact prime_733803839347

private theorem primeFactors256_all_prime :
    ∀ q ∈ primeFactors256, Nat.Prime q := by
  intro q hq
  simp only [primeFactors256, factorTree256, FactorTree.toList, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_5704689200685129054721
  · exact prime_59649589127497217
  · exact prime_67280421310721
  · exact prime_274177
  · exact prime_6700417
  · exact prime_641
  · exact prime_65537
  · exact prime_257
  · exact prime_17
  · exact prime_5
  · exact prime_3

private theorem nat_div_mul_assoc {a b q : Nat} (hq : q ∣ a) : (a * b) / q = (a / q) * b := by
  rcases hq with ⟨k, rfl⟩
  by_cases hq0 : q = 0
  · subst hq0; rw [Nat.div_zero, Nat.div_zero, Nat.zero_mul]
  · rw [mul_assoc, Nat.mul_div_right _ (Nat.pos_of_ne_zero hq0),
      Nat.mul_div_right _ (Nat.pos_of_ne_zero hq0)]

private theorem nat_mul_div_assoc {a b q : Nat} (hq : q ∣ b) : (a * b) / q = a * (b / q) := by
  rw [mul_comm, nat_div_mul_assoc hq, mul_comm]

private theorem factorTree_prod_pos :
    ∀ t : FactorTree, (∀ q ∈ t.toList, 0 < q) → 0 < t.prod
  | .leaf p, hPos => hPos p List.mem_cons_self
  | .node l r, hPos =>
    Nat.mul_pos
      (factorTree_prod_pos l fun q hq => hPos q (List.mem_append_left _ hq))
      (factorTree_prod_pos r fun q hq => hPos q (List.mem_append_right _ hq))
  | .fermat _ l r, hPos =>
    Nat.mul_pos
      (factorTree_prod_pos l fun q hq => hPos q (List.mem_append_left _ hq))
      (factorTree_prod_pos r fun q hq => hPos q (List.mem_append_right _ hq))

private theorem checkTree_combine_children {l r : FactorTree} {e : Nat}
    (hIHL : (∀ q ∈ l.toList, modByMonic (Polynomial.X ^ (e * r.prod * (l.prod / q))) charPoly ≠ 1) ∧
      (3 ∈ l.toList → modByMonic (Polynomial.X ^ (e * r.prod * l.prod)) charPoly = 1))
    (hIHR : (∀ q ∈ r.toList, modByMonic (Polynomial.X ^ (e * l.prod * (r.prod / q))) charPoly ≠ 1) ∧
      (3 ∈ r.toList → modByMonic (Polynomial.X ^ (e * l.prod * r.prod)) charPoly = 1)) :
    (∀ q ∈ l.toList ++ r.toList,
      modByMonic (Polynomial.X ^ (e * (l.prod * r.prod / q))) charPoly ≠ 1) ∧
    (3 ∈ l.toList ++ r.toList →
      modByMonic (Polynomial.X ^ (e * (l.prod * r.prod))) charPoly = 1) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hL | hR
    · have hDvd : q ∣ l.prod := by
        rw [factorTree_prod_eq_toList_prod l]; exact List.dvd_prod hL
      have hExp : e * (l.prod * r.prod / q) = e * r.prod * (l.prod / q) := by
        rw [nat_div_mul_assoc hDvd, Nat.mul_comm (l.prod / q) r.prod, ← Nat.mul_assoc]
      rw [hExp]; exact hIHL.1 q hL
    · have hDvd : q ∣ r.prod := by
        rw [factorTree_prod_eq_toList_prod r]; exact List.dvd_prod hR
      have hExp : e * (l.prod * r.prod / q) = e * l.prod * (r.prod / q) := by
        rw [nat_mul_div_assoc hDvd, ← Nat.mul_assoc]
      rw [hExp]; exact hIHR.1 q hR
  · intro h3
    rcases List.mem_append.mp h3 with h3L | h3R
    · have hExp : e * (l.prod * r.prod) = e * r.prod * l.prod := by
        rw [Nat.mul_comm l.prod r.prod, ← Nat.mul_assoc]
      rw [hExp]; exact hIHL.2 h3L
    · have hExp : e * (l.prod * r.prod) = e * l.prod * r.prod := (Nat.mul_assoc _ _ _).symm
      rw [hExp]; exact hIHR.2 h3R

private theorem checkTree_sound :
    ∀ (t : FactorTree) (g e : Nat),
      g < 2 ^ 256 → t.prod ≤ 2 ^ 256 - 1 → t.fermatValid = true → (∀ q ∈ t.toList, 0 < q) →
      natToPoly g = modByMonic (Polynomial.X ^ e) charPoly →
      checkTree g t = true →
      (∀ q ∈ t.toList, modByMonic (Polynomial.X ^ (e * (t.prod / q))) charPoly ≠ 1) ∧
      (3 ∈ t.toList → modByMonic (Polynomial.X ^ (e * t.prod)) charPoly = 1)
  | .leaf q0, g, e, hgLt, _, _, hPos, hg, hChk => by
    have hPair := Bool.and_eq_true_iff.mp hChk
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [FactorTree.toList, List.mem_singleton] at hq
      subst hq
      simp only [FactorTree.prod, Nat.div_self (hPos q List.mem_cons_self), mul_one]
      have hNe1 : g ≠ 1 := bne_iff_ne.mp hPair.1
      rw [← hg]
      intro hOne
      exact hNe1 (natToPoly_inj (hOne.trans natToPoly_one.symm))
    · intro h3
      simp only [FactorTree.toList, List.mem_singleton] at h3
      subst h3
      have hEq1 : polyPow g 3 = 1 := by
        have hOr := Bool.or_eq_true_iff.mp hPair.2
        rcases hOr with hNe3 | hPow1
        · exact absurd rfl (bne_iff_ne.mp hNe3)
        · exact eq_of_beq hPow1
      have hP3 := (natToPoly_polyPow g 3
        (lt_trans (by decide : 3 < 2 ^ 256) pow256_lt_pow257) hgLt).2
      rw [hEq1, natToPoly_one, hg, poly_pow_modByMonic_idem, ← pow_mul] at hP3
      exact hP3.symm
  | .node l r, g, e, hgLt, hProd, hVal, hPos, hg, hChk => by
    have hLR := Bool.and_eq_true_iff.mp hChk
    have hValLR := Bool.and_eq_true_iff.mp hVal
    have hLeftPos : ∀ x ∈ l.toList, 0 < x := fun x hx => hPos x (List.mem_append_left _ hx)
    have hRightPos : ∀ x ∈ r.toList, 0 < x := fun x hx => hPos x (List.mem_append_right _ hx)
    have hLeftProdLe : l.prod ≤ (FactorTree.node l r).prod :=
      Nat.le_mul_of_pos_right _ (factorTree_prod_pos r hRightPos)
    have hRightProdLe : r.prod ≤ (FactorTree.node l r).prod :=
      Nat.le_mul_of_pos_left _ (factorTree_prod_pos l hLeftPos)
    have h256Lt257 : 2 ^ 256 - 1 < 2 ^ 257 := lt_trans pow256_sub_one_lt pow256_lt_pow257
    obtain ⟨hgLLt, hgLPoly⟩ :=
      natToPoly_polyPow g r.prod (lt_of_le_of_lt (le_trans hRightProdLe hProd) h256Lt257) hgLt
    have hgLExact : natToPoly (polyPow g r.prod) =
        modByMonic (Polynomial.X ^ (e * r.prod)) charPoly := by
      rw [hgLPoly, hg, poly_pow_modByMonic_idem, ← pow_mul]
    have hIHL := checkTree_sound l (polyPow g r.prod) (e * r.prod)
      hgLLt (le_trans hLeftProdLe hProd) hValLR.1 hLeftPos hgLExact hLR.1
    obtain ⟨hgRLt, hgRPoly⟩ :=
      natToPoly_polyPow g l.prod (lt_of_le_of_lt (le_trans hLeftProdLe hProd) h256Lt257) hgLt
    have hgRExact : natToPoly (polyPow g l.prod) =
        modByMonic (Polynomial.X ^ (e * l.prod)) charPoly := by
      rw [hgRPoly, hg, poly_pow_modByMonic_idem, ← pow_mul]
    have hIHR := checkTree_sound r (polyPow g l.prod) (e * l.prod)
      hgRLt (le_trans hRightProdLe hProd) hValLR.2 hRightPos hgRExact hLR.2
    exact checkTree_combine_children hIHL hIHR
  | .fermat k l r, g, e, hgLt, hProd, hVal, hPos, hg, hChk => by
    have hLR := Bool.and_eq_true_iff.mp hChk
    simp only [FactorTree.fermatValid, Bool.and_eq_true, beq_iff_eq] at hVal
    obtain ⟨⟨⟨hlProd, hrProd⟩, hValL⟩, hValR⟩ := hVal
    have hLeftPos : ∀ x ∈ l.toList, 0 < x := fun x hx => hPos x (List.mem_append_left _ hx)
    have hRightPos : ∀ x ∈ r.toList, 0 < x := fun x hx => hPos x (List.mem_append_right _ hx)
    have hLeftProdLe : l.prod ≤ (FactorTree.fermat k l r).prod :=
      Nat.le_mul_of_pos_right _ (factorTree_prod_pos r hRightPos)
    have hRightProdLe : r.prod ≤ (FactorTree.fermat k l r).prod :=
      Nat.le_mul_of_pos_left _ (factorTree_prod_pos l hLeftPos)
    obtain ⟨hGmLt, hGmPoly⟩ := natToPoly_polyPow2M1 k g hgLt
    have hgLExact : natToPoly (polyPow2M1 g k) =
        modByMonic (Polynomial.X ^ (e * r.prod)) charPoly := by
      rw [hGmPoly, ← hrProd, hg, poly_pow_modByMonic_idem, ← pow_mul]
    have hIHL := checkTree_sound l (polyPow2M1 g k) (e * r.prod)
      hGmLt (le_trans hLeftProdLe hProd) hValL hLeftPos hgLExact hLR.1
    obtain ⟨hSqLt, hSqPoly⟩ := natToPoly_polyMul hgLt hgLt
    obtain ⟨hGpLt, hGpPoly⟩ := natToPoly_polyMul hGmLt hSqLt
    have hgRExact : natToPoly (polyMul (polyPow2M1 g k) (polyMul g g)) =
        modByMonic (Polynomial.X ^ (e * l.prod)) charPoly := by
      rw [hGpPoly, hGmPoly, hSqPoly, modByMonic_mul_left, modByMonic_mul_right,
        ← sq, ← pow_add]
      have hExpPlus : (2 ^ (2 ^ k) - 1) + 2 = l.prod := by
        have hPos2 : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
        rw [hlProd]; omega
      rw [hExpPlus, hg, poly_pow_modByMonic_idem, ← pow_mul]
    have hIHR := checkTree_sound r (polyMul (polyPow2M1 g k) (polyMul g g)) (e * l.prod)
      hGpLt (le_trans hRightProdLe hProd) hValR hRightPos hgRExact hLR.2
    exact checkTree_combine_children hIHL hIHR

private theorem factorTree256_sound :
    (∀ q ∈ primeFactors256,
      modByMonic (Polynomial.X ^ ((2 ^ 256 - 1) / q)) charPoly ≠ 1) ∧
    modByMonic (Polynomial.X ^ (2 ^ 256 - 1)) charPoly = 1 := by
  have hMod2 : natToPoly 2 = modByMonic (Polynomial.X ^ 1) charPoly := by
    rw [natToPoly_two, pow_one, (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr (by
      rw [charPoly_degree, Polynomial.degree_X]; decide)]
  have hAllPos : ∀ p ∈ factorTree256.toList, 0 < p :=
    fun p hp => (primeFactors256_all_prime p hp).pos
  have hChk := checkTree_sound factorTree256 2 1 two_lt_pow256
    (le_of_eq factorTree256_prod) factorTree256_valid hAllPos hMod2 tree_check
  refine ⟨?_, ?_⟩
  · intro q hq
    have h := hChk.1 q hq
    rw [factorTree256_prod, Nat.one_mul] at h
    exact h
  · have h3Mem : 3 ∈ factorTree256.toList := by decide
    have h := hChk.2 h3Mem
    rw [factorTree256_prod, Nat.one_mul] at h
    exact h

private theorem x_pow_period_mod :
    modByMonic (Polynomial.X ^ (2 ^ 256 - 1)) charPoly = 1 :=
  factorTree256_sound.2

private theorem pow_period_one : polyPow 2 (2 ^ 256 - 1) = 1 := by
  have hN257 : 2 ^ 256 - 1 < 2 ^ 257 := lt_trans pow256_sub_one_lt pow256_lt_pow257
  apply natToPoly_inj
  rw [(natToPoly_polyPow 2 (2 ^ 256 - 1) hN257 two_lt_pow256).2, natToPoly_two,
    x_pow_period_mod, natToPoly_one]

private theorem x_pow_prime_quot_ne_one {q : Nat} (hq : q.Prime) (hdvd : q ∣ 2 ^ 256 - 1) :
    modByMonic (Polynomial.X ^ ((2 ^ 256 - 1) / q)) charPoly ≠ 1 := by
  have hdvd' : q ∣ primeFactors256.prod := primeFactors256_prod.symm ▸ hdvd
  have hQMem : q ∈ primeFactors256 := by
    obtain ⟨pq, hpq, hqEq⟩ := prime_dvd_factor_prod q hq (primeFactors256.map (·, 1))
      (fun pq hpq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpq
        exact primeFactors256_all_prime p hp)
      (by
        rw [List.map_map]
        simpa only [Function.comp_def, Nat.pow_one, List.map_id'] using hdvd')
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpq
    exact hqEq ▸ hp
  exact factorTree256_sound.1 q hQMem

private theorem adjoinRoot_mk_modByMonic (f : Polynomial (ZMod 2)) :
    AdjoinRoot.mk charPoly (modByMonic f charPoly) = AdjoinRoot.mk charPoly f := by
  rw [← AdjoinRoot.modByMonicHom_mk charPoly_monic f]
  exact AdjoinRoot.mk_leftInverse charPoly_monic (AdjoinRoot.mk charPoly f)

private theorem root_orderOf :
    orderOf (AdjoinRoot.root charPoly) = 2 ^ 256 - 1 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · have h := congrArg (AdjoinRoot.mk charPoly) x_pow_period_mod
    rw [adjoinRoot_mk_modByMonic, map_pow, AdjoinRoot.mk_X, map_one] at h
    exact h
  · intro q hq hdvd hEq
    have hMod := congrArg (AdjoinRoot.modByMonicHom charPoly_monic) hEq
    have h1 : modByMonic (1 : Polynomial (ZMod 2)) charPoly = 1 :=
      (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr (by
        rw [charPoly_degree, Polynomial.degree_one]; decide)
    have hL : AdjoinRoot.modByMonicHom charPoly_monic
        (AdjoinRoot.root charPoly ^ ((2 ^ 256 - 1) / q)) =
        modByMonic (Polynomial.X ^ ((2 ^ 256 - 1) / q)) charPoly := by
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk]
    have hR : AdjoinRoot.modByMonicHom charPoly_monic (1 : AdjoinRoot charPoly) = 1 := by
      rw [← map_one (AdjoinRoot.mk charPoly), AdjoinRoot.modByMonicHom_mk, h1]
    rw [hL, hR] at hMod
    exact x_pow_prime_quot_ne_one hq hdvd hMod

private theorem x_pow_mod_eq_modEq {i j : Nat}
    (hEq : modByMonic (Polynomial.X ^ i) charPoly = modByMonic (Polynomial.X ^ j) charPoly) :
    i % (2 ^ 256 - 1) = j % (2 ^ 256 - 1) := by
  have hRoot : AdjoinRoot.root charPoly ^ i = AdjoinRoot.root charPoly ^ j := by
    have h := congrArg (AdjoinRoot.mk charPoly) hEq
    simp only [adjoinRoot_mk_modByMonic, map_pow, AdjoinRoot.mk_X] at h
    exact h
  have hFin : IsOfFinOrder (AdjoinRoot.root charPoly) :=
    orderOf_pos_iff.mp (root_orderOf ▸ pow256_sub_one_pos)
  have hMod := hFin.pow_inj_mod.mp hRoot
  rwa [root_orderOf] at hMod

private theorem poly_surj_x_pow {f : Nat} (hfPos : 0 < f) (hfLt : f < 2 ^ 256) :
    ∃ m < 2 ^ 256 - 1, natToPoly f = modByMonic (Polynomial.X ^ m) charPoly := by
  set N := 2 ^ 256 - 1
  have hN257 : N < 2 ^ 257 := lt_trans pow256_sub_one_lt pow256_lt_pow257
  let mapPow : Fin N → Fin N := fun m =>
    let v := polyPow 2 m.val
    ⟨v - 1, by
      have hvLt := (natToPoly_polyPow 2 m.val (lt_trans m.isLt hN257) two_lt_pow256).1
      omega⟩
  have hMapNe0 : ∀ m : Fin N, polyPow 2 m.val ≠ 0 := by
    intro m hz
    have h0 := (natToPoly_polyPow 2 m.val (lt_trans m.isLt hN257) two_lt_pow256).2
    rw [hz, natToPoly_zero, natToPoly_two] at h0
    have hPer : modByMonic (Polynomial.X ^ N) charPoly = 0 := by
      have hSplit : N = (N - m.val) + m.val := by omega
      rw [hSplit, pow_add, Polynomial.mul_modByMonic _ _ charPoly, ← h0, mul_zero,
        Polynomial.zero_modByMonic]
    rw [x_pow_period_mod] at hPer
    exact one_ne_zero hPer
  have hInj : Function.Injective mapPow := by
    intro a b hab
    have hVal : polyPow 2 a.val - 1 = polyPow 2 b.val - 1 := congrArg Fin.val hab
    have haNe := hMapNe0 a
    have hbNe := hMapNe0 b
    have hEqV : polyPow 2 a.val = polyPow 2 b.val := by omega
    have hPa := (natToPoly_polyPow 2 a.val (lt_trans a.isLt hN257) two_lt_pow256).2
    have hPb := (natToPoly_polyPow 2 b.val (lt_trans b.isLt hN257) two_lt_pow256).2
    rw [hEqV] at hPa
    have hModEq := hPa.symm.trans hPb
    rw [natToPoly_two] at hModEq
    have hMod : a.val % N = b.val % N := x_pow_mod_eq_modEq hModEq
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hMod
    exact Fin.ext hMod
  have hBij : Function.Bijective mapPow := (Fintype.bijective_iff_injective_and_card mapPow).mpr
    ⟨hInj, rfl⟩
  obtain ⟨m, hm⟩ := hBij.2 ⟨f - 1, by omega⟩
  have hV : polyPow 2 m.val = f := by
    have hVal : polyPow 2 m.val - 1 = f - 1 := congrArg Fin.val hm
    have hmNe := hMapNe0 m
    omega
  refine ⟨m.val, m.isLt, ?_⟩
  have hPm := (natToPoly_polyPow 2 m.val (lt_trans m.isLt hN257) two_lt_pow256).2
  rw [hV, natToPoly_two] at hPm
  exact hPm

private def packState (r : Rng.Xoshiro256) : Nat :=
  r.s0.toNat ||| (r.s1.toNat <<< 64) ||| (r.s2.toNat <<< 128) ||| (r.s3.toNat <<< 192)

private theorem ui64_testBit_ge {w : UInt64} {i : Nat} (hi : 64 ≤ i) :
    w.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) hi))

private theorem and_mask64_testBit (x k : Nat) :
    (x &&& mask64).testBit k = (decide (k < 64) && x.testBit k) := by
  simp only [mask64, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow, Bool.and_comm]

private theorem and_mask64_lt (x : Nat) : x &&& mask64 < 2 ^ 64 := by
  simp only [mask64, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem packState_testBit (r : Rng.Xoshiro256) (k : Nat) :
    (packState r).testBit k =
      if k < 64 then r.s0.toNat.testBit k
      else if k < 128 then r.s1.toNat.testBit (k - 64)
      else if k < 192 then r.s2.toNat.testBit (k - 128)
      else if k < 256 then r.s3.toNat.testBit (k - 192)
      else false := by
  unfold packState
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h0 : k < 64
  · simp only [h0, ↓reduceIte, decide_eq_false (show ¬ 64 ≤ k by omega),
      decide_eq_false (show ¬ 128 ≤ k by omega), decide_eq_false (show ¬ 192 ≤ k by omega),
      Bool.false_and, Bool.or_false]
  · by_cases h1 : k < 128
    · have hb0 := ui64_testBit_ge (w := r.s0) (by omega : 64 ≤ k)
      simp only [h0, h1, ↓reduceIte, hb0, decide_eq_true (show 64 ≤ k by omega),
        decide_eq_false (show ¬ 128 ≤ k by omega), decide_eq_false (show ¬ 192 ≤ k by omega),
        Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
    · by_cases h2 : k < 192
      · have hb0 := ui64_testBit_ge (w := r.s0) (by omega : 64 ≤ k)
        have hb1 := ui64_testBit_ge (w := r.s1) (by omega : 64 ≤ k - 64)
        simp only [h0, h1, h2, ↓reduceIte, hb0, hb1, decide_eq_true (show 128 ≤ k by omega),
          decide_eq_false (show ¬ 192 ≤ k by omega), Bool.true_and, Bool.false_and,
          Bool.and_false, Bool.false_or, Bool.or_false]
      · by_cases h3 : k < 256
        · have hb0 := ui64_testBit_ge (w := r.s0) (by omega : 64 ≤ k)
          have hb1 := ui64_testBit_ge (w := r.s1) (by omega : 64 ≤ k - 64)
          have hb2 := ui64_testBit_ge (w := r.s2) (by omega : 64 ≤ k - 128)
          simp only [h0, h1, h2, h3, ↓reduceIte, hb0, hb1, hb2,
            decide_eq_true (show 192 ≤ k by omega), Bool.true_and, Bool.and_false, Bool.false_or]
        · have hb0 := ui64_testBit_ge (w := r.s0) (by omega : 64 ≤ k)
          have hb1 := ui64_testBit_ge (w := r.s1) (by omega : 64 ≤ k - 64)
          have hb2 := ui64_testBit_ge (w := r.s2) (by omega : 64 ≤ k - 128)
          have hb3 := ui64_testBit_ge (w := r.s3) (by omega : 64 ≤ k - 192)
          simp only [h0, h1, h2, h3, ↓reduceIte, hb0, hb1, hb2, hb3, Bool.and_false, Bool.or_self]

private theorem packState_lt (r : Rng.Xoshiro256) : packState r < 2 ^ 256 := by
  apply lt_two_pow_of_testBit_eq_false
  intro k hk
  rw [packState_testBit]
  simp only [show ¬ k < 64 by omega, show ¬ k < 128 by omega,
    show ¬ k < 192 by omega, show ¬ k < 256 by omega, ↓reduceIte]

private theorem packState_lanes (r : Rng.Xoshiro256) :
    (packState r &&& mask64 = r.s0.toNat) ∧
    ((packState r >>> 64) &&& mask64 = r.s1.toNat) ∧
    ((packState r >>> 128) &&& mask64 = r.s2.toNat) ∧
    ((packState r >>> 192) &&& mask64 = r.s3.toNat) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [and_mask64_testBit, packState_testBit]
    by_cases hi : i < 64
    · simp only [hi, decide_true, Bool.true_and, ↓reduceIte]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (ui64_testBit_ge (w := r.s0) (by omega : 64 ≤ i)).symm
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [and_mask64_testBit, Nat.testBit_shiftRight, packState_testBit]
    by_cases hi : i < 64
    · have h0 : ¬ 64 + i < 64 := by omega
      have h1 : 64 + i < 128 := by omega
      simp only [hi, decide_true, Bool.true_and, h0, h1, ↓reduceIte, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (ui64_testBit_ge (w := r.s1) (by omega : 64 ≤ i)).symm
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [and_mask64_testBit, Nat.testBit_shiftRight, packState_testBit]
    by_cases hi : i < 64
    · have h0 : ¬ 128 + i < 64 := by omega
      have h1 : ¬ 128 + i < 128 := by omega
      have h2 : 128 + i < 192 := by omega
      simp only [hi, decide_true, Bool.true_and, h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (ui64_testBit_ge (w := r.s2) (by omega : 64 ≤ i)).symm
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [and_mask64_testBit, Nat.testBit_shiftRight, packState_testBit]
    by_cases hi : i < 64
    · have h0 : ¬ 192 + i < 64 := by omega
      have h1 : ¬ 192 + i < 128 := by omega
      have h2 : ¬ 192 + i < 192 := by omega
      have h3 : 192 + i < 256 := by omega
      simp only [hi, decide_true, Bool.true_and, h0, h1, h2, h3, ↓reduceIte,
        Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (ui64_testBit_ge (w := r.s3) (by omega : 64 ≤ i)).symm

private theorem packState_inj {r1 r2 : Rng.Xoshiro256} (h : packState r1 = packState r2) :
    r1 = r2 := by
  have l1 := packState_lanes r1
  have l2 := packState_lanes r2
  have hs0 : r1.s0 = r2.s0 := UInt64.toNat.inj (by rw [← l1.1, h, l2.1])
  have hs1 : r1.s1 = r2.s1 := UInt64.toNat.inj (by rw [← l1.2.1, h, l2.2.1])
  have hs2 : r1.s2 = r2.s2 := UInt64.toNat.inj (by rw [← l1.2.2.1, h, l2.2.2.1])
  have hs3 : r1.s3 = r2.s3 := UInt64.toNat.inj (by rw [← l1.2.2.2, h, l2.2.2.2])
  exact congr (congr (congr (congrArg Rng.Xoshiro256.mk hs0) hs1) hs2) hs3

private theorem ui64_shl17_toNat (a : UInt64) :
    (a <<< 17).toNat = (a.toNat <<< 17) &&& mask64 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [UInt64.toNat_shiftLeft, show (17 : UInt64).toNat % 64 = 17 by decide,
    and_mask64_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]

private theorem ui64_rotl45_toNat (a : UInt64) :
    (Rng.rotateLeft a 45).toNat = ((a.toNat <<< 45) &&& mask64) ||| (a.toNat >>> 19) := by
  unfold Rng.rotateLeft
  have h1 : ((45 : UInt64) &&& 63).toNat % 64 = 45 := by decide
  have h2 : ((64 - (45 : UInt64)) &&& 63).toNat % 64 = 19 := by decide
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, h1, h2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, and_mask64_testBit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]

private theorem packState_next (r : Rng.Xoshiro256) :
    packState r.next.2 = stepNat (packState r) := by
  have hl := packState_lanes r
  unfold Rng.Xoshiro256.next stepNat
  dsimp only
  rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
  dsimp only [packState]
  simp only [UInt64.toNat_xor, ui64_shl17_toNat, ui64_rotl45_toNat]

private theorem packState_advance (k : Nat) (r : Rng.Xoshiro256) :
    packState (Rng.advance k r) = iterStep k (packState r) := by
  induction k generalizing r with
  | zero => rfl
  | succ m ih =>
    change packState (Rng.advance m r.next.2) = iterStep m (stepNat (packState r))
    rw [ih r.next.2, packState_next]

private theorem stepNat_zero : stepNat 0 = 0 := by decide

private theorem pack4_lt {a0 a1 a2 a3 : Nat}
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (ha3 : a3 < 2 ^ 64) :
    (a0 ||| (a1 <<< 64) ||| (a2 <<< 128) ||| (a3 <<< 192)) < 2 ^ 256 := by
  apply lt_two_pow_of_testBit_eq_false
  intro k hk
  have hge : ∀ {x : Nat} (i : Nat), x < 2 ^ 64 → 64 ≤ i → x.testBit i = false :=
    fun {_} i hx hi =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft,
    decide_eq_true (show 64 ≤ k by omega), decide_eq_true (show 128 ≤ k by omega),
    decide_eq_true (show 192 ≤ k by omega), Bool.true_and,
    hge k ha0 (by omega), hge (k - 64) ha1 (by omega), hge (k - 128) ha2 (by omega),
    hge (k - 192) ha3 (by omega), Bool.or_self]

private theorem xor_land (a b m : Nat) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor, Nat.testBit_and, Bool.and_xor_distrib_right]

private theorem xor_shiftLeft (a b s : Nat) : (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases h : s ≤ k
  · simp only [decide_eq_true h, Bool.true_and]
  · simp only [decide_eq_false h, Bool.false_and, Bool.xor_self]

private theorem xor_shiftRight (a b s : Nat) : (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor, Nat.testBit_shiftRight]

private theorem rotl45_xor (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (((x ^^^ y) <<< 45) &&& mask64) ||| ((x ^^^ y) >>> 19) =
      ((((x <<< 45) &&& mask64) ||| (x >>> 19)) ^^^ (((y <<< 45) &&& mask64) ||| (y >>> 19))) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_xor, and_mask64_testBit, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi : i < 64
  · by_cases hi45 : i < 45
    · simp only [decide_eq_true hi, decide_eq_false (show ¬ 45 ≤ i by omega),
        Bool.true_and, Bool.false_and, Bool.false_or]
    · have hi19 : 64 ≤ 19 + i := by omega
      have hX0 := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi19))
      have hY0 := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi19))
      simp only [decide_eq_true hi, decide_eq_true (show 45 ≤ i by omega),
        Bool.true_and, hX0, hY0, Bool.xor_false, Bool.or_false]
  · have h64 : 64 ≤ 19 + i := by omega
    have hX0 := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h64))
    have hY0 := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) h64))
    simp only [decide_eq_false hi, Bool.false_and, hX0, hY0, Bool.xor_false, Bool.or_false]

private theorem rotl45_lt {x : Nat} (hx : x < 2 ^ 64) :
    (((x <<< 45) &&& mask64) ||| (x >>> 19)) < 2 ^ 64 := by
  apply lt_two_pow_of_testBit_eq_false
  intro k hk
  simp only [Nat.testBit_or, and_mask64_testBit, Nat.testBit_shiftRight]
  have hK : decide (k < 64) = false := decide_eq_false (by omega)
  have hx0 := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 19 + k)))
  simp only [hK, Bool.false_and, hx0, Bool.or_self]

private theorem stepNat_lt {v : Nat} : stepNat v < 2 ^ 256 := by
  have hLt := and_mask64_lt
  have h3a : ((v >>> 192 &&& mask64) ^^^ (v >>> 64 &&& mask64)) < 2 ^ 64 :=
    Nat.xor_lt_two_pow (hLt _) (hLt _)
  have h2a : ((v >>> 128 &&& mask64) ^^^ (v &&& mask64)) < 2 ^ 64 :=
    Nat.xor_lt_two_pow (hLt _) (hLt _)
  exact pack4_lt
    (Nat.xor_lt_two_pow (hLt _) h3a)
    (Nat.xor_lt_two_pow (hLt _) h2a)
    (Nat.xor_lt_two_pow h2a (hLt _))
    (rotl45_lt h3a)

private theorem pack4_xor {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (_ha3 : a3 < 2 ^ 64)
    (hb0 : b0 < 2 ^ 64) (hb1 : b1 < 2 ^ 64) (hb2 : b2 < 2 ^ 64) (_hb3 : b3 < 2 ^ 64) :
    ((a0 ^^^ b0) ||| ((a1 ^^^ b1) <<< 64) ||| ((a2 ^^^ b2) <<< 128) ||| ((a3 ^^^ b3) <<< 192)) =
      (a0 ||| (a1 <<< 64) ||| (a2 <<< 128) ||| (a3 <<< 192)) ^^^
        (b0 ||| (b1 <<< 64) ||| (b2 <<< 128) ||| (b3 <<< 192)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor]
  have hge : ∀ {x : Nat} (i : Nat), x < 2 ^ 64 → 64 ≤ i → x.testBit i = false :=
    fun {_} i hx hi =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  by_cases h64 : k < 64
  · simp only [decide_eq_false (show ¬ 64 ≤ k by omega),
      decide_eq_false (show ¬ 128 ≤ k by omega), decide_eq_false (show ¬ 192 ≤ k by omega),
      Bool.false_and, Bool.or_false]
  · by_cases h128 : k < 128
    · simp only [decide_eq_true (show 64 ≤ k by omega),
        decide_eq_false (show ¬ 128 ≤ k by omega), decide_eq_false (show ¬ 192 ≤ k by omega),
        Bool.true_and, Bool.false_and, hge k ha0 (by omega), hge k hb0 (by omega),
        Bool.xor_false, Bool.false_or, Bool.or_false]
    · by_cases h192 : k < 192
      · simp only [decide_eq_true (show 64 ≤ k by omega), decide_eq_true (show 128 ≤ k by omega),
          decide_eq_false (show ¬ 192 ≤ k by omega), Bool.true_and, Bool.false_and,
          hge k ha0 (by omega), hge k hb0 (by omega),
          hge (k - 64) ha1 (by omega), hge (k - 64) hb1 (by omega),
          Bool.xor_false, Bool.false_or, Bool.or_false]
      · simp only [decide_eq_true (show 64 ≤ k by omega), decide_eq_true (show 128 ≤ k by omega),
          decide_eq_true (show 192 ≤ k by omega), Bool.true_and,
          hge k ha0 (by omega), hge k hb0 (by omega),
          hge (k - 64) ha1 (by omega), hge (k - 64) hb1 (by omega),
          hge (k - 128) ha2 (by omega), hge (k - 128) hb2 (by omega),
          Bool.xor_false, Bool.false_or]

private theorem xor4_reassoc (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl

private theorem stepNat_xor (u v : Nat) : stepNat (u ^^^ v) = stepNat u ^^^ stepNat v := by
  unfold stepNat
  dsimp only
  rw [xor_shiftRight u v 64, xor_shiftRight u v 128, xor_shiftRight u v 192]
  simp only [xor_land]
  have hLt : ∀ x, x &&& mask64 < 2 ^ 64 := and_mask64_lt
  set u0 := u &&& mask64
  set u1 := (u >>> 64) &&& mask64
  set u2 := (u >>> 128) &&& mask64
  set u3 := (u >>> 192) &&& mask64
  set v0 := v &&& mask64
  set v1 := (v >>> 64) &&& mask64
  set v2 := (v >>> 128) &&& mask64
  set v3 := (v >>> 192) &&& mask64
  have hu0Lt := hLt u
  have hu1Lt := hLt (u >>> 64)
  have hu2Lt := hLt (u >>> 128)
  have hu3Lt := hLt (u >>> 192)
  have hv0Lt := hLt v
  have hv1Lt := hLt (v >>> 64)
  have hv2Lt := hLt (v >>> 128)
  have hv3Lt := hLt (v >>> 192)
  have hs2a : (u2 ^^^ v2) ^^^ (u0 ^^^ v0) = (u2 ^^^ u0) ^^^ (v2 ^^^ v0) := xor4_reassoc _ _ _ _
  have hs3a : (u3 ^^^ v3) ^^^ (u1 ^^^ v1) = (u3 ^^^ u1) ^^^ (v3 ^^^ v1) := xor4_reassoc _ _ _ _
  have hs1b : (u1 ^^^ v1) ^^^ ((u2 ^^^ u0) ^^^ (v2 ^^^ v0)) =
      (u1 ^^^ (u2 ^^^ u0)) ^^^ (v1 ^^^ (v2 ^^^ v0)) := xor4_reassoc _ _ _ _
  have hs0b : (u0 ^^^ v0) ^^^ ((u3 ^^^ u1) ^^^ (v3 ^^^ v1)) =
      (u0 ^^^ (u3 ^^^ u1)) ^^^ (v0 ^^^ (v3 ^^^ v1)) := xor4_reassoc _ _ _ _
  have hs2b : ((u2 ^^^ u0) ^^^ (v2 ^^^ v0)) ^^^
      (((u1 <<< 17) &&& mask64) ^^^ ((v1 <<< 17) &&& mask64)) =
      ((u2 ^^^ u0) ^^^ ((u1 <<< 17) &&& mask64)) ^^^
      ((v2 ^^^ v0) ^^^ ((v1 <<< 17) &&& mask64)) := xor4_reassoc _ _ _ _
  have hu3aLt : (u3 ^^^ u1) < 2 ^ 64 := Nat.xor_lt_two_pow hu3Lt hu1Lt
  have hv3aLt : (v3 ^^^ v1) < 2 ^ 64 := Nat.xor_lt_two_pow hv3Lt hv1Lt
  have hRot := rotl45_xor (u3 ^^^ u1) (v3 ^^^ v1) hu3aLt hv3aLt
  rw [xor_shiftLeft u1 v1 17, xor_land, hs2a, hs3a, hs1b, hs0b, hs2b, hRot]
  exact pack4_xor
    (Nat.xor_lt_two_pow hu0Lt hu3aLt)
    (Nat.xor_lt_two_pow hu1Lt (Nat.xor_lt_two_pow hu2Lt hu0Lt))
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hu2Lt hu0Lt) (hLt (u1 <<< 17)))
    (rotl45_lt hu3aLt)
    (Nat.xor_lt_two_pow hv0Lt hv3aLt)
    (Nat.xor_lt_two_pow hv1Lt (Nat.xor_lt_two_pow hv2Lt hv0Lt))
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv2Lt hv0Lt) (hLt (v1 <<< 17)))
    (rotl45_lt hv3aLt)

private theorem evalPolyGo_acc :
    ∀ n f cur acc : Nat, evalPolyGo n f cur acc = acc ^^^ evalPolyGo n f cur 0
  | 0, _, _, acc => (Nat.xor_zero acc).symm
  | n + 1, f, cur, acc => by
    unfold evalPolyGo
    dsimp only
    by_cases hOdd : (f &&& 1 == 1) = true
    · simp only [hOdd, ↓reduceIte, Nat.zero_xor]
      rw [evalPolyGo_acc n (f >>> 1) (stepNat cur) (acc ^^^ cur),
        evalPolyGo_acc n (f >>> 1) (stepNat cur) cur, Nat.xor_assoc]
    · have hEven : (f &&& 1 == 1) = false := Bool.eq_false_iff.mpr hOdd
      simp only [hEven, Bool.false_eq_true, ↓reduceIte]
      exact evalPolyGo_acc n (f >>> 1) (stepNat cur) acc

private theorem evalPolyGo_xor :
    ∀ n f g cur : Nat,
      evalPolyGo n (f ^^^ g) cur 0 = evalPolyGo n f cur 0 ^^^ evalPolyGo n g cur 0
  | 0, _, _, _ => (Nat.xor_self 0).symm
  | n + 1, f, g, cur => by
    unfold evalPolyGo
    dsimp only
    rw [xor_land, xor_shiftRight]
    have hfMod : (f &&& 1 = 0) ∨ (f &&& 1 = 1) := by
      have hm := Nat.mod_lt f (by decide : 0 < 2)
      rw [Nat.and_one_is_mod]
      omega
    have hgMod : (g &&& 1 = 0) ∨ (g &&& 1 = 1) := by
      have hm := Nat.mod_lt g (by decide : 0 < 2)
      rw [Nat.and_one_is_mod]
      omega
    rcases hfMod with hfB | hfB <;> rcases hgMod with hgB | hgB
    · simp only [hfB, hgB, Nat.xor_zero,
        show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact evalPolyGo_xor n (f >>> 1) (g >>> 1) (stepNat cur)
    · simp only [hfB, hgB, Nat.zero_xor, beq_self_eq_true,
        show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyGo_acc n (g >>> 1) (stepNat cur) cur,
        evalPolyGo_acc n ((f >>> 1) ^^^ (g >>> 1)) (stepNat cur) cur,
        evalPolyGo_xor n (f >>> 1) (g >>> 1) (stepNat cur)]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor]
      cases cur.testBit k <;>
        cases (evalPolyGo n (f >>> 1) (stepNat cur) 0).testBit k <;>
        cases (evalPolyGo n (g >>> 1) (stepNat cur) 0).testBit k <;> rfl
    · simp only [hfB, hgB, Nat.xor_zero, Nat.zero_xor, beq_self_eq_true,
        show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyGo_acc n (f >>> 1) (stepNat cur) cur,
        evalPolyGo_acc n ((f >>> 1) ^^^ (g >>> 1)) (stepNat cur) cur,
        evalPolyGo_xor n (f >>> 1) (g >>> 1) (stepNat cur), Nat.xor_assoc]
    · simp only [hfB, hgB, Nat.xor_self, show (0 == 1) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      rw [evalPolyGo_acc n (f >>> 1) (stepNat cur) cur,
        evalPolyGo_acc n (g >>> 1) (stepNat cur) cur,
        evalPolyGo_xor n (f >>> 1) (g >>> 1) (stepNat cur)]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor]
      cases cur.testBit k <;>
        cases (evalPolyGo n (f >>> 1) (stepNat cur) 0).testBit k <;>
        cases (evalPolyGo n (g >>> 1) (stepNat cur) 0).testBit k <;> rfl

private theorem evalPoly_xor (f g : Nat) : evalPoly (f ^^^ g) = evalPoly f ^^^ evalPoly g :=
  evalPolyGo_xor 256 f g 1

private theorem evalPolyGo_zero : ∀ n cur : Nat, evalPolyGo n 0 cur 0 = 0
  | 0, _ => rfl
  | n + 1, cur => by
    unfold evalPolyGo
    exact evalPolyGo_zero n (stepNat cur)

private theorem evalPoly_zero : evalPoly 0 = 0 := evalPolyGo_zero 256 1

private theorem evalPolyGo_lt :
    ∀ n f cur acc : Nat, cur < 2 ^ 256 → acc < 2 ^ 256 → evalPolyGo n f cur acc < 2 ^ 256
  | 0, _, _, acc, _, hacc => hacc
  | n + 1, f, cur, acc, hcur, hacc => by
    unfold evalPolyGo
    dsimp only
    split
    · exact evalPolyGo_lt n (f >>> 1) (stepNat cur) (acc ^^^ cur) stepNat_lt
        (Nat.xor_lt_two_pow hacc hcur)
    · exact evalPolyGo_lt n (f >>> 1) (stepNat cur) acc stepNat_lt hacc

private theorem evalPoly_lt (f : Nat) : evalPoly f < 2 ^ 256 :=
  evalPolyGo_lt 256 f 1 0 one_lt_pow256 pow256_pos

private theorem evalPolyGo_stepNat :
    ∀ n f c acc : Nat,
      stepNat (evalPolyGo n f c acc) = evalPolyGo n f (stepNat c) (stepNat acc)
  | 0, _, _, _ => rfl
  | n + 1, f, c, acc => by
    unfold evalPolyGo
    dsimp only
    split
    · rw [evalPolyGo_stepNat n (f >>> 1) (stepNat c) (acc ^^^ c), stepNat_xor]
    · exact evalPolyGo_stepNat n (f >>> 1) (stepNat c) acc

private theorem evalPolyGo_succ_of_lt :
    ∀ n f c acc : Nat, f < 2 ^ n →
      evalPolyGo (n + 1) f c acc = evalPolyGo n f c acc
  | 0, f, c, acc, hf => by
    have hf0 : f = 0 := by rw [Nat.pow_zero] at hf; omega
    subst hf0
    rfl
  | n + 1, f, c, acc, hf => by
    have hfHalf : f >>> 1 < 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm] at hf
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      exact Nat.div_lt_of_lt_mul hf
    unfold evalPolyGo
    dsimp only
    split
    · exact evalPolyGo_succ_of_lt n (f >>> 1) (stepNat c) (acc ^^^ c) hfHalf
    · exact evalPolyGo_succ_of_lt n (f >>> 1) (stepNat c) acc hfHalf

private theorem evalPoly_shl1_lt {g : Nat} (hg : g < 2 ^ 255) :
    evalPoly (g <<< 1) = stepNat (evalPoly g) := by
  unfold evalPoly
  have h1 : evalPolyGo 256 (g <<< 1) 1 0 = evalPolyGo 255 g (stepNat 1) 0 := by
    have hMod : (g <<< 1) &&& 1 = 0 := by
      rw [Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_mod_left]
    have hDiv : (g <<< 1) >>> 1 = g := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      exact Nat.mul_div_cancel g (by decide)
    conv_lhs =>
      unfold evalPolyGo
      simp only [hMod, hDiv, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have h2 : evalPolyGo 255 g (stepNat 1) 0 = evalPolyGo 256 g (stepNat 1) (stepNat 0) := by
    rw [stepNat_zero, evalPolyGo_succ_of_lt 255 g (stepNat 1) 0 hg]
  rw [h1, h2, ← evalPolyGo_stepNat]

private theorem iterStep_succ_right :
    ∀ k v : Nat, iterStep (k + 1) v = stepNat (iterStep k v)
  | 0, _ => rfl
  | k + 1, v => iterStep_succ_right k (stepNat v)

private theorem iterStep_zero : ∀ k : Nat, iterStep k 0 = 0
  | 0 => rfl
  | k + 1 => by rw [iterStep, stepNat_zero, iterStep_zero k]

private theorem iterStep_add : ∀ a b v : Nat, iterStep a (iterStep b v) = iterStep (a + b) v
  | 0, b, v => by rw [Nat.zero_add]; rfl
  | a + 1, b, v => by
    rw [iterStep_succ_right, iterStep_add a b v, ← iterStep_succ_right, Nat.succ_add]

private theorem evalPolyGo_one_shl :
    ∀ (k n c : Nat), k < n → evalPolyGo n (1 <<< k) c 0 = iterStep k c
  | 0, n + 1, c, _ => by
    have hMod : (1 <<< 0) &&& 1 = 1 := by decide
    have hDiv : (1 <<< 0) >>> 1 = 0 := by decide
    unfold evalPolyGo
    simp only [hMod, hDiv, beq_self_eq_true, ↓reduceIte, Nat.zero_xor]
    rw [evalPolyGo_acc, evalPolyGo_zero, Nat.xor_zero]
    rfl
  | k + 1, n + 1, c, hk => by
    have hMod : (1 <<< (k + 1)) &&& 1 = 0 := by
      rw [Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, Nat.mul_mod_left]
    have hDiv : (1 <<< (k + 1)) >>> 1 = 1 <<< k := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one,
        Nat.mul_div_cancel _ (by decide), Nat.shiftLeft_eq, Nat.one_mul]
    unfold evalPolyGo
    simp only [hMod, hDiv, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact evalPolyGo_one_shl k n (stepNat c) (by omega)

private theorem evalPoly_one : evalPoly 1 = 1 :=
  evalPolyGo_one_shl 0 256 1 (by decide)

private theorem stepNat_bit255 : stepNat (evalPoly (1 <<< 255)) = evalPoly pLow := by
  unfold evalPoly
  rw [evalPolyGo_one_shl 255 256 1 (by decide), ← iterStep_succ_right, ← charpoly_check]
  rfl

private theorem evalPoly_polyMul_two {f : Nat} (hf : f < 2 ^ 256) :
    evalPoly (polyMul f 2) = stepNat (evalPoly f) := by
  have hm := natToPoly_polyMul hf two_lt_pow256
  have hMulX :
      modByMonic (natToPoly f * natToPoly 2) charPoly =
        modByMonic (natToPoly f * Polynomial.X) charPoly := by
    rw [natToPoly_two]
  have hPow256 : (2 ^ 256 : Nat) = 2 * 2 ^ 255 := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases h255 : f < 2 ^ 255
  · have hDeg : (natToPoly f * Polynomial.X).degree < charPoly.degree := by
      rw [charPoly_degree]
      have hD1 : (natToPoly f).degree < (255 : WithBot ℕ) := natToPoly_degree_lt f 255 h255
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X]
      exact WithBot.add_lt_add_right WithBot.coe_ne_bot hD1
    have hShlPoly : natToPoly (f <<< 1) = natToPoly f * Polynomial.X := by
      rw [natToPoly_shiftLeft f 1, pow_one]
    have hModSelf : modByMonic (natToPoly f * Polynomial.X) charPoly = natToPoly (f <<< 1) := by
      rw [← hShlPoly]
      exact (Polynomial.modByMonic_eq_self_iff charPoly_monic).mpr (by rw [hShlPoly]; exact hDeg)
    have hPM : polyMul f 2 = f <<< 1 := natToPoly_inj (hm.2.trans (hMulX.trans hModSelf))
    rw [hPM]
    exact evalPoly_shl1_lt h255
  · have hfGe : 2 ^ 255 ≤ f := Nat.le_of_not_lt h255
    set fLo := f &&& mask255
    have hfLoLt : fLo < 2 ^ 255 := and_mask255_lt f
    have hfDiv : f / 2 ^ 255 = 1 :=
      Nat.div_eq_of_lt_le (Nat.one_mul (2 ^ 255) ▸ hfGe) (by rw [hPow256] at hf; exact hf)
    have hfDecomp : f = fLo ^^^ (1 <<< 255) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [fLo, mask255_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      by_cases hk : k < 255
      · simp only [decide_eq_true hk, Bool.true_and, decide_eq_false (show 255 ≠ k by omega),
          Bool.xor_false]
      · by_cases hk255 : k = 255
        · subst hk255
          have hb : f.testBit 255 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hfDiv]
            decide
          simp only [hb, Nat.lt_irrefl, decide_false, Bool.false_and, decide_true, Bool.false_xor]
        · have hfZero := Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ k)))
          simp only [decide_eq_false hk, Bool.false_and, decide_eq_false (show 255 ≠ k by omega),
            hfZero, Bool.xor_false]
    set res := (fLo <<< 1) ^^^ pLow
    have hfLo2Lt : fLo <<< 1 < 2 ^ 256 := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, hPow256]
      exact Nat.mul_lt_mul_of_pos_left hfLoLt (by decide)
    have hResLt : res < 2 ^ 256 := Nat.xor_lt_two_pow hfLo2Lt pLow_lt
    have hResPoly : natToPoly res = natToPoly fLo * Polynomial.X + natToPoly pLow := by
      have hShl : natToPoly (fLo <<< 1) = natToPoly fLo * Polynomial.X := by
        rw [natToPoly_shiftLeft fLo 1, pow_one]
      rw [natToPoly_xor, hShl]
    have hFXEq : natToPoly f * Polynomial.X = natToPoly res + charPoly := by
      have hF : natToPoly f = natToPoly fLo + Polynomial.X ^ 255 := by
        rw [hfDecomp, natToPoly_xor, natToPoly_shiftLeft, natToPoly_one, one_mul]
      have hZ := poly_add_self_zmod2 (natToPoly pLow)
      rw [hF, hResPoly, charPoly, add_mul, ← pow_succ, ← add_zero (_ + Polynomial.X ^ 256),
        ← hZ, ← add_assoc, add_right_comm (natToPoly fLo * Polynomial.X), add_assoc]
    have hModEq : modByMonic (natToPoly f * Polynomial.X) charPoly = natToPoly res := by
      rw [hFXEq, add_charPoly_modByMonic, Polynomial.modByMonic_eq_self_iff charPoly_monic,
        charPoly_degree]
      exact natToPoly_degree_lt res 256 hResLt
    have hPM : polyMul f 2 = res := natToPoly_inj (hm.2.trans (hMulX.trans hModEq))
    rw [hPM]
    dsimp only [res]
    rw [evalPoly_xor, evalPoly_shl1_lt hfLoLt, ← stepNat_bit255, ← stepNat_xor,
      ← evalPoly_xor, ← hfDecomp]

private theorem iterStep_evalPoly :
    ∀ k f : Nat, k < 2 ^ 256 → f < 2 ^ 256 →
      iterStep k (evalPoly f) = evalPoly (polyMul f (polyPow 2 k))
  | 0, f, _, hf => by
    have hPow0 : polyPow 2 0 = 1 := by decide
    have hm := natToPoly_polyMul hf one_lt_pow256
    have hMod1 : modByMonic (natToPoly f * natToPoly 1) charPoly = natToPoly f := by
      rw [natToPoly_one, mul_one, Polynomial.modByMonic_eq_self_iff charPoly_monic,
        charPoly_degree]
      exact natToPoly_degree_lt f 256 hf
    have hEq : polyMul f 1 = f := natToPoly_inj (hm.2.trans hMod1)
    rw [hPow0, hEq, iterStep]
  | k + 1, f, hk, hf => by
    have hkLt : k < 2 ^ 256 := Nat.lt_of_succ_lt hk
    have hk1Lt257 : k + 1 < 2 ^ 257 := lt_trans hk pow256_lt_pow257
    have hkLt257 : k < 2 ^ 257 := lt_trans hkLt pow256_lt_pow257
    have ih := iterStep_evalPoly k f hkLt hf
    rw [iterStep_succ_right, ih, ← evalPoly_polyMul_two (natToPoly_polyMul hf
      (natToPoly_polyPow 2 k hkLt257 two_lt_pow256).1).1]
    apply congrArg evalPoly
    apply natToPoly_inj
    have hPk := natToPoly_polyPow 2 k hkLt257 two_lt_pow256
    have hPk1 := natToPoly_polyPow 2 (k + 1) hk1Lt257 two_lt_pow256
    have hM1 := natToPoly_polyMul hf hPk.1
    have hM2 := natToPoly_polyMul hM1.1 two_lt_pow256
    have hM3 := natToPoly_polyMul hf hPk1.1
    rw [hM2.2, hM1.2, hM3.2, hPk.2, hPk1.2, natToPoly_two]
    rw [modByMonic_mul_right, modByMonic_mul_left, mul_assoc, ← pow_succ,
      modByMonic_mul_right]

private theorem polyMul_one_left {h : Nat} (hh : h < 2 ^ 256) : polyMul 1 h = h := by
  have hm := natToPoly_polyMul one_lt_pow256 hh
  have hMod : modByMonic (natToPoly 1 * natToPoly h) charPoly = natToPoly h := by
    rw [natToPoly_one, one_mul, Polynomial.modByMonic_eq_self_iff charPoly_monic, charPoly_degree]
    exact natToPoly_degree_lt h 256 hh
  exact natToPoly_inj (hm.2.trans hMod)

private theorem evalPoly_ne_zero {h : Nat} (hPos : 0 < h) (hLt : h < 2 ^ 256) :
    evalPoly h ≠ 0 := by
  intro hZero
  obtain ⟨m, hmLt, hmPoly⟩ := poly_surj_x_pow hPos hLt
  have hm256 : m < 2 ^ 256 := lt_trans hmLt pow256_sub_one_lt
  have hm257 : m < 2 ^ 257 := lt_trans hm256 pow256_lt_pow257
  have hPowM : polyPow 2 m = h := by
    apply natToPoly_inj
    rw [(natToPoly_polyPow 2 m hm257 two_lt_pow256).2, natToPoly_two, hmPoly]
  have hIterM : iterStep m 1 = 0 := by
    rw [← evalPoly_one, iterStep_evalPoly m 1 hm256 one_lt_pow256,
      hPowM, polyMul_one_left hLt, hZero]
  set N := 2 ^ 256 - 1
  have hN : N - m + m = N := by omega
  have hIterN : iterStep N 1 = 0 := by
    rw [← hN, ← iterStep_add, hIterM, iterStep_zero]
  have hIterN1 : iterStep N 1 = 1 := by
    rw [← evalPoly_one, iterStep_evalPoly N 1 pow256_sub_one_lt one_lt_pow256,
      pow_period_one, polyMul_one_left one_lt_pow256, evalPoly_one]
  omega

private theorem evalPoly_inj {f g : Nat} (hf : f < 2 ^ 256) (hg : g < 2 ^ 256)
    (h : evalPoly f = evalPoly g) : f = g := by
  have hXor0 : evalPoly (f ^^^ g) = 0 := by rw [evalPoly_xor, h, Nat.xor_self]
  have hXorLt : f ^^^ g < 2 ^ 256 := Nat.xor_lt_two_pow hf hg
  have hfg0 : f ^^^ g = 0 := by
    by_contra hNe
    exact evalPoly_ne_zero (Nat.pos_of_ne_zero hNe) hXorLt hXor0
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun x => x.testBit k) hfg0
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hk
  cases hfB : f.testBit k <;> cases hgB : g.testBit k
  · rfl
  · rw [hfB, hgB] at hk; cases hk
  · rw [hfB, hgB] at hk; cases hk
  · rfl

private theorem surj_of_inj_on_lt {M : Nat} (fn : Nat → Nat)
    (hLt : ∀ x, fn x < M)
    (hInj : ∀ a b, a < M → b < M → fn a = fn b → a = b)
    {v : Nat} (hv : v < M) : ∃ x < M, fn x = v := by
  let g : Fin M → Fin M := fun x => ⟨fn x.val, hLt x.val⟩
  have hgInj : Function.Injective g := by
    intro a b hab
    exact Fin.ext (hInj a.val b.val a.isLt b.isLt (congrArg Fin.val hab))
  have hgBij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgInj, rfl⟩
  obtain ⟨x, hx⟩ := hgBij.2 ⟨v, hv⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

private theorem evalPoly_surj {v : Nat} (hv : v < 2 ^ 256) :
    ∃ f < 2 ^ 256, evalPoly f = v :=
  surj_of_inj_on_lt evalPoly evalPoly_lt (fun _ _ hf hg h => evalPoly_inj hf hg h) hv

theorem xoshiro_period (r : Rng.Xoshiro256) : Rng.advance (2 ^ 256 - 1) r = r := by
  apply packState_inj
  rw [packState_advance]
  obtain ⟨f, hfLt, hEval⟩ := evalPoly_surj (packState_lt r)
  rw [← hEval, iterStep_evalPoly (2 ^ 256 - 1) f pow256_sub_one_lt hfLt, pow_period_one]
  have hm := natToPoly_polyMul hfLt one_lt_pow256
  have hMod : modByMonic (natToPoly f * natToPoly 1) charPoly = natToPoly f := by
    rw [natToPoly_one, mul_one, Polynomial.modByMonic_eq_self_iff charPoly_monic,
      charPoly_degree]
    exact natToPoly_degree_lt f 256 hfLt
  rw [natToPoly_inj (hm.2.trans hMod)]

private theorem evalPoly_pos_of_packState {r : Rng.Xoshiro256} {f : Nat}
    (hr : r ≠ Rng.Xoshiro256.zero) (hEval : evalPoly f = packState r) : 0 < f := by
  by_contra hLe
  have hz : f = 0 := by omega
  rw [hz, evalPoly_zero] at hEval
  have hZero : packState Rng.Xoshiro256.zero = 0 := by decide
  exact hr (packState_inj (hEval.symm.trans hZero.symm))

theorem xoshiro_orbit_inj (r : Rng.Xoshiro256) (hr : r ≠ Rng.Xoshiro256.zero)
    {i j : Nat} (hi : i < 2 ^ 256 - 1) (hj : j < 2 ^ 256 - 1)
    (hEq : Rng.advance i r = Rng.advance j r) : i = j := by
  obtain ⟨f, hfLt, hEval⟩ := evalPoly_surj (packState_lt r)
  have hfPos : 0 < f := evalPoly_pos_of_packState hr hEval
  obtain ⟨m, _hmLt, hmPoly⟩ := poly_surj_x_pow hfPos hfLt
  have hPack := congrArg packState hEq
  have hiLt : i < 2 ^ 256 := lt_trans hi pow256_sub_one_lt
  have hjLt : j < 2 ^ 256 := lt_trans hj pow256_sub_one_lt
  have hi257 : i < 2 ^ 257 := lt_trans hiLt pow256_lt_pow257
  have hj257 : j < 2 ^ 257 := lt_trans hjLt pow256_lt_pow257
  rw [packState_advance, packState_advance, ← hEval,
    iterStep_evalPoly i f hiLt hfLt, iterStep_evalPoly j f hjLt hfLt] at hPack
  have hPolyMul : polyMul f (polyPow 2 i) = polyMul f (polyPow 2 j) :=
    evalPoly_inj
      (natToPoly_polyMul hfLt (natToPoly_polyPow 2 i hi257 two_lt_pow256).1).1
      (natToPoly_polyMul hfLt (natToPoly_polyPow 2 j hj257 two_lt_pow256).1).1
      hPack
  have hMi := (natToPoly_polyMul hfLt (natToPoly_polyPow 2 i hi257 two_lt_pow256).1).2
  have hMj := (natToPoly_polyMul hfLt (natToPoly_polyPow 2 j hj257 two_lt_pow256).1).2
  have hPi := (natToPoly_polyPow 2 i hi257 two_lt_pow256).2
  have hPj := (natToPoly_polyPow 2 j hj257 two_lt_pow256).2
  rw [hPolyMul] at hMi
  have hModEq : modByMonic (natToPoly f * natToPoly (polyPow 2 i)) charPoly =
      modByMonic (natToPoly f * natToPoly (polyPow 2 j)) charPoly := hMi.symm.trans hMj
  rw [hPi, hPj, natToPoly_two, modByMonic_mul_right, modByMonic_mul_right, hmPoly,
    modByMonic_mul_left, modByMonic_mul_left, ← pow_add, ← pow_add] at hModEq
  have hModSame : (m + i) % (2 ^ 256 - 1) = (m + j) % (2 ^ 256 - 1) :=
    x_pow_mod_eq_modEq hModEq
  have hDiff : i % (2 ^ 256 - 1) = j % (2 ^ 256 - 1) := Nat.ModEq.add_left_cancel' m hModSame
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hDiff
  exact hDiff

theorem xoshiro_orbit_surj (r target : Rng.Xoshiro256) (hr : r ≠ Rng.Xoshiro256.zero)
    (ht : target ≠ Rng.Xoshiro256.zero) :
    ∃ d < 2 ^ 256 - 1, Rng.advance d r = target := by
  obtain ⟨fr, hfrLt, hfrEval⟩ := evalPoly_surj (packState_lt r)
  obtain ⟨ft, hftLt, hftEval⟩ := evalPoly_surj (packState_lt target)
  have hfrPos : 0 < fr := evalPoly_pos_of_packState hr hfrEval
  have hftPos : 0 < ft := evalPoly_pos_of_packState ht hftEval
  obtain ⟨mr, hmrLt, hmrPoly⟩ := poly_surj_x_pow hfrPos hfrLt
  obtain ⟨mt, hmtLt, hmtPoly⟩ := poly_surj_x_pow hftPos hftLt
  set N := 2 ^ 256 - 1
  let d := if mr ≤ mt then mt - mr else N + mt - mr
  have hdLt : d < N := by
    dsimp [d]
    split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le mt mr) hmtLt
    · rename_i hNot
      have hGt : mt < mr := Nat.lt_of_not_ge hNot
      omega
  refine ⟨d, hdLt, ?_⟩
  apply packState_inj
  have hd256 : d < 2 ^ 256 := lt_trans hdLt pow256_sub_one_lt
  have hd257 : d < 2 ^ 257 := lt_trans hd256 pow256_lt_pow257
  rw [packState_advance, ← hfrEval, ← hftEval, iterStep_evalPoly d fr hd256 hfrLt]
  apply congrArg evalPoly
  apply natToPoly_inj
  have hMd := (natToPoly_polyMul hfrLt (natToPoly_polyPow 2 d hd257 two_lt_pow256).1).2
  have hPd := (natToPoly_polyPow 2 d hd257 two_lt_pow256).2
  rw [hMd, hPd, natToPoly_two, modByMonic_mul_right, hmrPoly, modByMonic_mul_left, ← pow_add,
    hmtPoly]
  have hSum : mr + d = mt ∨ mr + d = N + mt := by
    dsimp [d]
    split
    · rename_i hle; exact Or.inl (Nat.add_sub_of_le hle)
    · rename_i hNot
      have hGt : mt < mr := Nat.lt_of_not_ge hNot
      have hLe : mr ≤ N + mt := Nat.le_trans (Nat.le_of_lt hmrLt) (Nat.le_add_right N mt)
      exact Or.inr (Nat.add_sub_of_le hLe)
  rcases hSum with hEq | hWrap
  · rw [hEq]
  · rw [hWrap, pow_add, ← modByMonic_mul_left, x_pow_period_mod, one_mul]

private theorem advance_add (a b : Nat) (r : Rng.Xoshiro256) :
    Rng.advance (a + b) r = Rng.advance a (Rng.advance b r) := by
  induction b generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    exact ih r.next.2

def checkCalmWith (finish : Rng.Xoshiro256 → Bool) : Nat → Rng.Xoshiro256 → Bool
  | 0, r => finish r
  | n + 1, r =>
    !((r.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) && checkCalmWith finish n r.next.2

def checkCalmRun (n : Nat) (r : Rng.Xoshiro256) : Bool :=
  checkCalmWith (fun _ => true) n r

private theorem checkCalmWith_add (finish : Rng.Xoshiro256 → Bool) (a b : Nat)
    (r : Rng.Xoshiro256) :
    checkCalmWith finish (a + b) r =
      (checkCalmRun a r && checkCalmWith finish b (Rng.advance a r)) := by
  induction a generalizing r with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add, checkCalmWith, checkCalmRun, checkCalmWith, Rng.advance, Bool.and_assoc,
      ih r.next.2]
    rfl

theorem checkCalmRun_add (a b : Nat) (r : Rng.Xoshiro256) :
    checkCalmRun (a + b) r = (checkCalmRun a r && checkCalmRun b (Rng.advance a r)) :=
  checkCalmWith_add (fun _ => true) a b r

def checkCalmAndEnd (n : Nat) (r target : Rng.Xoshiro256) : Bool :=
  checkCalmWith (· == target) n r

theorem checkCalmAndEnd_spec :
    ∀ (n : Nat) (r target : Rng.Xoshiro256), checkCalmAndEnd n r target = true →
      checkCalmRun n r = true ∧ Rng.advance n r = target := by
  intro n r target h
  have hSplit := checkCalmWith_add (· == target) n 0 r
  rw [Nat.add_zero, checkCalmWith] at hSplit
  rw [checkCalmAndEnd, hSplit, Bool.and_eq_true] at h
  exact ⟨h.1, eq_of_beq h.2⟩

theorem checkCalmRun_spec :
    ∀ (n : Nat) (r : Rng.Xoshiro256), checkCalmRun n r = true →
      ∀ i : Nat, i < n →
        decide (((Rng.advance i r).next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false := by
  intro n r hChk i hi
  have hSplit : n = i + ((n - i - 1) + 1) := by omega
  rw [hSplit, checkCalmRun_add, Bool.and_eq_true] at hChk
  have hHead := hChk.2
  simp only [checkCalmRun, checkCalmWith, Bool.and_eq_true, Bool.not_eq_true'] at hHead
  exact hHead.1

theorem explorer_cold_rng_nonzero (count : Word.Count) (seed : UInt64) :
    (Explorer.cold count seed).rng ≠ Rng.Xoshiro256.zero :=
  Rng.seed_nonzero _

private theorem declared_calm_iff {count : Word.Count} (rng : Rng.Xoshiro256) :
    decide ((rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false →
      (beginExploration count declaredRate rng).1 = none := by
  intro hFalse
  unfold beginExploration
  dsimp only
  rw [TemporalSupport.declared_branch, hFalse]
  rfl

private def remLeft {count : Word.Count} (r : Option (ExploratoryRun count)) : Nat :=
  match r with
  | none => 0
  | some run => run.remaining.val

private theorem remLeft_le {count : Word.Count} (r : Option (ExploratoryRun count)) :
    remLeft r ≤ 127 := by
  cases r with
  | none => exact Nat.zero_le 127
  | some run =>
    have hLt : run.remaining.val < 128 := run.remaining.isLt
    dsimp [remLeft]
    omega

private theorem leftToServe_remLeft_le {count : Word.Count} (r : Option (ExploratoryRun count)) :
    remLeft (leftToServe r) ≤ 127 :=
  remLeft_le (leftToServe r)

private theorem remLeft_eq_zero_iff {count : Word.Count} (r : Option (ExploratoryRun count)) :
    r.bind ExploratoryRun.serve = none ↔ remLeft r = 0 := by
  cases r with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some run =>
    change run.serve = none ↔ run.remaining.val = 0
    exact run.spent

private theorem beginExploration_rng {count : Word.Count} (rate : SwiftTd.ExploreRate)
    (rng : Rng.Xoshiro256) :
    match (beginExploration count rate rng).1 with
    | none => (beginExploration count rate rng).2 = Rng.advance 1 rng
    | some _ => (beginExploration count rate rng).2 = Rng.advance 3 rng := by
  unfold beginExploration
  simp only [uniformAction_def]
  by_cases h : (!(rng.nextF64.1.less (Conversion.widen rate.value))) = true
  · simp only [h, ↓reduceIte, Rng.nextF64_transition, Rng.advance]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte,
      Rng.nextBelow_transition, Rng.nextF64_transition, Rng.advance]

private theorem stepOver_transition {count : Word.Count} (hCount : count.word.toNat ≤ 9)
    (ex : Explorer count) (pol : PolicySnapshot count) (hEps : pol.epsilon = declaredRate)
    (hZero : ex.rng ≠ Rng.Xoshiro256.zero) :
    (ex.stepOver pol).2.rng ≠ Rng.Xoshiro256.zero ∧
      ((remLeft ex.run > 0 ∧
          (ex.stepOver pol).2.rng = ex.rng ∧
          remLeft (ex.stepOver pol).2.run < remLeft ex.run) ∨
        (ex.run.bind ExploratoryRun.serve = none ∧
          remLeft (ex.stepOver pol).2.run ≤ 127 ∧
          (∃ d, 1 ≤ d ∧ d ≤ 10 ∧ (ex.stepOver pol).2.rng = Rng.advance d ex.rng) ∧
          (decide (((ex.rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23)) = false →
            (ex.stepOver pol).2.run = none))) := by
  unfold Explorer.stepOver
  cases hSrv : ex.run.bind ExploratoryRun.serve with
  | some served =>
    have hPos : remLeft ex.run > 0 := by
      rcases ex with ⟨r, rng⟩
      cases r with
      | none => cases hSrv
      | some run =>
        change run.serve = some served at hSrv
        have hEx := (run.serve_exact served.2 served.1 hSrv).2.2
        dsimp [remLeft]; omega
    have hDrop : remLeft (some served.2) < remLeft ex.run := by
      rcases ex with ⟨r, rng⟩
      cases r with
      | none => cases hSrv
      | some run =>
        change run.serve = some served at hSrv
        have hEx := (run.serve_exact served.2 served.1 hSrv).2.2
        dsimp [remLeft]; omega
    exact ⟨hZero, Or.inl ⟨hPos, rfl, hDrop⟩⟩
  | none =>
    dsimp only
    rw [PolicySnapshot.drawPersistent_def]
    dsimp only
    have hRngMatch := beginExploration_rng (count := count) pol.epsilon ex.rng
    cases hB : (beginExploration count pol.epsilon ex.rng).1 with
    | some run =>
      rw [hB] at hRngMatch
      have hNz : (Explorer.mk (leftToServe (some run))
          (beginExploration count pol.epsilon ex.rng).2 : Explorer count).rng ≠
          Rng.Xoshiro256.zero := by
        change (beginExploration count pol.epsilon ex.rng).2 ≠ Rng.Xoshiro256.zero
        rw [hRngMatch]
        exact Rng.advance_nonzero 3 ex.rng hZero
      have hImp : decide (((ex.rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23)) = false →
          (Explorer.mk (leftToServe (some run))
            (beginExploration count pol.epsilon ex.rng).2 : Explorer count).run = none := by
        intro hFalse
        have hC := declared_calm_iff (count := count) ex.rng hFalse
        rw [← hEps] at hC
        rw [hB] at hC
        cases hC
      refine ⟨hNz, Or.inr ⟨rfl, leftToServe_remLeft_le _,
        ⟨3, by omega, by omega, hRngMatch⟩, hImp⟩⟩
    | none =>
      rw [hB] at hRngMatch
      have hG : (pol.greedy (beginExploration count pol.epsilon ex.rng).2).2 =
          Rng.advance (1 + count.word.toNat) ex.rng := by
        rw [PolicySnapshot.greedy_rng, hRngMatch, ← Rng.advance_add]
      have hNz : (Rng.advance (1 + count.word.toNat) ex.rng) ≠ Rng.Xoshiro256.zero :=
        Rng.advance_nonzero _ _ hZero
      dsimp only
      rw [hG]
      refine ⟨hNz, Or.inr ⟨rfl, leftToServe_remLeft_le none,
        ⟨1 + count.word.toNat, by omega, by omega, rfl⟩, fun _ => rfl⟩⟩

private theorem drain_to_idle {count : Word.Count} (hCount : count.word.toNat ≤ 9)
    (ex : Nat → Explorer count)
    (hStep : ∀ t, ∃ pol : PolicySnapshot count,
      pol.epsilon = declaredRate ∧ ex (t + 1) = ((ex t).stepOver pol).2) :
    ∀ (r t : Nat), remLeft (ex t).run = r → (ex t).rng ≠ Rng.Xoshiro256.zero →
      ∃ tIdle ≥ t,
        (ex tIdle).run.bind ExploratoryRun.serve = none ∧ (ex tIdle).rng = (ex t).rng
  | r, t, hR, hNz => by
    by_cases h0 : r = 0
    · refine ⟨t, le_refl t, (remLeft_eq_zero_iff (ex t).run).mpr (by omega), rfl⟩
    · obtain ⟨pol, hEps, hEq⟩ := hStep t
      have hTr := stepOver_transition hCount (ex t) pol hEps hNz
      rw [← hEq] at hTr
      rcases hTr.2 with ⟨_, hRng, hDrop⟩ | ⟨hSrv, _, _, _⟩
      · have hr' : remLeft (ex (t + 1)).run < r := by omega
        obtain ⟨tIdle, htGe, hIdleSrv, hIdleRng⟩ :=
          drain_to_idle hCount ex hStep (remLeft (ex (t + 1)).run) (t + 1) rfl hTr.1
        exact ⟨tIdle, by omega, hIdleSrv, hIdleRng.trans hRng⟩
      · have : remLeft (ex t).run = 0 := (remLeft_eq_zero_iff _).mp hSrv
        omega
  termination_by r => r

private theorem greedy_from_small_gen {count : Word.Count} (hCount : count.word.toNat ≤ 9)
    (r : Rng.Xoshiro256) (hr : r ≠ Rng.Xoshiro256.zero) (K : Nat)
    (hCalm : ∀ i : Fin (10 * K + 10),
      decide (((Rng.advance i.val r).next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false)
    (ex : Nat → Explorer count)
    (hStep : ∀ t, ∃ pol : PolicySnapshot count,
      pol.epsilon = declaredRate ∧ ex (t + 1) = ((ex t).stepOver pol).2)
    (t0 p0 : Nat) (hp0 : p0 < 10) (hSrv0 : (ex t0).run.bind ExploratoryRun.serve = none)
    (hRng0 : (ex t0).rng = Rng.advance p0 r) :
    ∀ j ≤ K, ∃ pj ≤ p0 + 10 * j,
      (ex (t0 + j)).run.bind ExploratoryRun.serve = none ∧
      (ex (t0 + j)).rng = Rng.advance pj r := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨p0, by omega, hSrv0, hRng0⟩
  | succ k ih =>
    intro hkLe
    obtain ⟨pk, hpkLe, hSrvK, hRngK⟩ := ih (by omega)
    have hpkBound : pk < 10 * K + 10 := by omega
    have hCalmK : decide (((ex (t0 + k)).rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) =
        false := by
      rw [hRngK]
      exact hCalm ⟨pk, hpkBound⟩
    have hNz : (ex (t0 + k)).rng ≠ Rng.Xoshiro256.zero := by
      rw [hRngK]; exact Rng.advance_nonzero pk r hr
    obtain ⟨pol, hEps, hEq⟩ := hStep (t0 + k)
    have hTr := stepOver_transition hCount (ex (t0 + k)) pol hEps hNz
    rw [← hEq] at hTr
    rcases hTr.2 with ⟨hPos, _, _⟩ | ⟨_, _, ⟨d, hd1, hd10, hdRng⟩, hImp⟩
    · have : remLeft (ex (t0 + k)).run = 0 := (remLeft_eq_zero_iff _).mp hSrvK
      omega
    · have hRunNone : (ex (t0 + k + 1)).run = none := hImp hCalmK
      have hSrvNext : (ex (t0 + k + 1)).run.bind ExploratoryRun.serve = none := by
        rw [hRunNone]; rfl
      refine ⟨pk + d, by omega, hSrvNext, ?_⟩
      rw [← Nat.add_assoc, hdRng, hRngK, ← advance_add, Nat.add_comm d pk]

private theorem drain_and_greedy_from_small_gen {count : Word.Count}
    (hCount : count.word.toNat ≤ 9) (r : Rng.Xoshiro256) (hr : r ≠ Rng.Xoshiro256.zero)
    (K : Nat)
    (hCalm : ∀ i : Fin (10 * K + 10),
      decide (((Rng.advance i.val r).next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false)
    (ex : Nat → Explorer count)
    (hStep : ∀ t, ∃ pol : PolicySnapshot count,
      pol.epsilon = declaredRate ∧ ex (t + 1) = ((ex t).stepOver pol).2)
    (t p : Nat) (hp : p < 10) (hRng : (ex t).rng = Rng.advance p r) :
    ∃ tStart ≥ t, ∀ j < K,
      (ex (tStart + j)).run.bind ExploratoryRun.serve = none ∧
      decide (((ex (tStart + j)).rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false := by
  have hNz : (ex t).rng ≠ Rng.Xoshiro256.zero := by
    rw [hRng]; exact Rng.advance_nonzero p r hr
  obtain ⟨tIdle, htGe, hSrvIdle, hRngIdle⟩ :=
    drain_to_idle hCount ex hStep (remLeft (ex t).run) t rfl hNz
  have hIdleExact : (ex tIdle).rng = Rng.advance p r := hRngIdle.trans hRng
  refine ⟨tIdle, htGe, fun j hj => ?_⟩
  obtain ⟨pj, hpjLe, hSrvJ, hRngJ⟩ := greedy_from_small_gen
    hCount r hr K hCalm ex hStep tIdle p hp hSrvIdle hIdleExact j (by omega)
  have hpjBound : pj < 10 * K + 10 := by omega
  refine ⟨hSrvJ, ?_⟩
  rw [hRngJ]
  exact hCalm ⟨pj, hpjBound⟩

private def rngPhi {count : Word.Count} (p : Fin (2 ^ 256 - 1)) (ex : Explorer count) : Nat :=
  128 * ((2 ^ 256 - 1) - 1 - p.val) + remLeft ex.run

private theorem phi_drop_step {R p d remNew : Nat} (hp : p < R) (hd : 1 ≤ d)
    (hWrap : p + d < R) (hRem : remNew ≤ 127) :
    128 * (R - 1 - (p + d)) + remNew < 128 * (R - 1 - p) + 0 := by omega

private theorem wrap_lt_10 {R p d : Nat} (hp : p < R) (hd : d ≤ 10) (hNot : ¬ p + d < R) :
    p + d - R < 10 := by omega

private theorem wrap_add_eq {R p d : Nat} (hNot : ¬ p + d < R) :
    p + d = (p + d - R) + R := by omega

private theorem greedy_from_pos_gen {count : Word.Count} (hCount : count.word.toNat ≤ 9)
    (r : Rng.Xoshiro256) (hr : r ≠ Rng.Xoshiro256.zero) (K : Nat)
    (hCalm : ∀ i : Fin (10 * K + 10),
      decide (((Rng.advance i.val r).next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false)
    (ex : Nat → Explorer count)
    (hStep : ∀ t, ∃ pol : PolicySnapshot count,
      pol.epsilon = declaredRate ∧ ex (t + 1) = ((ex t).stepOver pol).2) :
    ∀ (phi t : Nat) (p : Fin (2 ^ 256 - 1)),
      rngPhi p (ex t) ≤ phi → (ex t).rng = Rng.advance p.val r →
      ∃ tStart ≥ t, ∀ j < K,
        (ex (tStart + j)).run.bind ExploratoryRun.serve = none ∧
        decide (((ex (tStart + j)).rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false
  | phi, t, p, hPhi, hRng => by
    by_cases hp10 : p.val < 10
    · exact drain_and_greedy_from_small_gen hCount r hr K hCalm ex hStep t p.val hp10 hRng
    · have hNz : (ex t).rng ≠ Rng.Xoshiro256.zero := by
        rw [hRng]; exact Rng.advance_nonzero p.val r hr
      obtain ⟨pol, hEps, hEq⟩ := hStep t
      have hTr := stepOver_transition hCount (ex t) pol hEps hNz
      rw [← hEq] at hTr
      rcases hTr.2 with ⟨_, hRngEq, hDrop⟩ | ⟨hSrv, hRemLe, ⟨d, hd1, hd10, hAdv⟩, _⟩
      · have hPhiDrop : rngPhi p (ex (t + 1)) < phi := by
          dsimp only [rngPhi] at hPhi ⊢
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hDrop _) hPhi
        obtain ⟨tS, htSGe, htS⟩ :=
          greedy_from_pos_gen hCount r hr K hCalm ex hStep (rngPhi p (ex (t + 1))) (t + 1) p
            (le_refl _) (hRngEq.trans hRng)
        exact ⟨tS, by omega, htS⟩
      · have hRem0 : remLeft (ex t).run = 0 := (remLeft_eq_zero_iff _).mp hSrv
        have hRngNext : (ex (t + 1)).rng = Rng.advance (p.val + d) r := by
          rw [hAdv, hRng, ← advance_add, Nat.add_comm d p.val]
        by_cases hWrap : p.val + d < 2 ^ 256 - 1
        · let p' : Fin (2 ^ 256 - 1) := ⟨p.val + d, hWrap⟩
          have hPhiDrop : rngPhi p' (ex (t + 1)) < phi := by
            dsimp only [rngPhi, p'] at hPhi ⊢
            rw [hRem0] at hPhi
            exact Nat.lt_of_lt_of_le (phi_drop_step p.isLt hd1 hWrap hRemLe) hPhi
          obtain ⟨tS, htSGe, htS⟩ :=
            greedy_from_pos_gen hCount r hr K hCalm ex hStep (rngPhi p' (ex (t + 1)))
              (t + 1) p' (le_refl _) hRngNext
          exact ⟨tS, by omega, htS⟩
        · let w := p.val + d - (2 ^ 256 - 1)
          have hw10 : w < 10 := wrap_lt_10 p.isLt hd10 hWrap
          have hRngWrap : (ex (t + 1)).rng = Rng.advance w r := by
            rw [hRngNext, wrap_add_eq hWrap, advance_add, xoshiro_period]
          obtain ⟨tS, htSGe, htS⟩ :=
            drain_and_greedy_from_small_gen hCount r hr K hCalm ex hStep (t + 1) w hw10 hRngWrap
          exact ⟨tS, by omega, htS⟩
  termination_by phi => phi

theorem consecutive_greedy_of_calm {count : Word.Count} (hCount : count.word.toNat ≤ 9)
    (r : Rng.Xoshiro256) (hr : r ≠ Rng.Xoshiro256.zero) (K : Nat)
    (hCalm : ∀ i : Fin (10 * K + 10),
      decide (((Rng.advance i.val r).next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false)
    (ex : Nat → Explorer count) (hZero : (ex 0).rng ≠ Rng.Xoshiro256.zero)
    (hStep : ∀ t, ∃ pol : PolicySnapshot count,
      pol.epsilon = declaredRate ∧ ex (t + 1) = ((ex t).stepOver pol).2)
    (tMin : Nat) :
    ∃ tStart ≥ tMin, ∀ j < K,
      (ex (tStart + j)).run.bind ExploratoryRun.serve = none ∧
      decide (((ex (tStart + j)).rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) = false := by
  have hNzAll : ∀ k : Nat, (ex k).rng ≠ Rng.Xoshiro256.zero := by
    intro k
    induction k with
    | zero => exact hZero
    | succ m ih =>
      obtain ⟨pol, hEps, hEq⟩ := hStep m
      rw [hEq]
      exact (stepOver_transition hCount (ex m) pol hEps ih).1
  obtain ⟨p, hpLt, hAdv⟩ := xoshiro_orbit_surj r (ex tMin).rng hr (hNzAll tMin)
  let pFin : Fin (2 ^ 256 - 1) := ⟨p, hpLt⟩
  exact greedy_from_pos_gen hCount r hr K hCalm ex hStep (rngPhi pFin (ex tMin)) tMin pFin
    (le_refl _) hAdv.symm

theorem greedyFresh_action_mem {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {planning : PlanningSelection}
    (agent : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) (declared : profile.rate = .declared)
    (percept : Percept interface)
    (unserved : (explorerOf agent.control).run.bind ExploratoryRun.serve = none)
    (calm : decide (((explorerOf agent.control).rng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23) =
      false)
    (hNe : (agent.control.runtime.lifecycle.consumers.control.snapshot
      (agent.choose .learnThenAct percept).features declaredRate).candidates ≠ []) :
    let snap := agent.control.runtime.lifecycle.consumers.control.snapshot
      (agent.choose .learnThenAct percept).features declaredRate
    (agent.act percept).2.action ∈ snap.candidates := by
  intro snap
  obtain ⟨hAct, _⟩ := act_draws agent primitive declared percept
  have hCalmBegin :
      (beginExploration interface.actions snap.epsilon
        (explorerOf agent.control).rng).1 = none := by
    have hEps : snap.epsilon = declaredRate := by
      simp only [snap, Controller.snapshot_def]
    rw [hEps]
    exact declared_calm_iff _ calm
  rw [hAct, Explorer.stepOver_greedy _ _ unserved hCalmBegin, PolicySnapshot.greedy_action]
  cases hC : snap.candidates with
  | nil => exact absurd hC hNe
  | cons c cs => exact reservoir_nonempty c cs _ _

end AcornVerif.CurrentXoshiroPeriod
