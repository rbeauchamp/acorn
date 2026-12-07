module

public import AcornPrimitives.RealSwiftTd
public import AcornContracts.Wire.Session
public import AcornVerif.V2.RealSwiftTd
public import AcornContractsVerif.Targets.TrackBRung
import AcornVerif.PortableLnError
import AcornVerif.PortableExpError

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.RealSwiftTd
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentRounding AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung

def binaryProbeInterface : PolyInterface := ⟨⟨2, by decide⟩, 0, 0, 0⟩
def binaryProbeWireInterface : WireInterface :=
  ⟨binaryProbeInterface, by decide, by decide, by decide, by decide⟩
def binaryProbePercept (reward : Binary32) : PolyPercept binaryProbeInterface :=
  ⟨⟨[], by decide, #v[], #v[]⟩, ActionMask.all binaryProbeInterface.maxActions, reward, #v[]⟩
def otherFin2 (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩
theorem otherFin2_ne (a : Fin 2) : otherFin2 a ≠ a :=
  match a with
  | ⟨0, _⟩ => fun h => Nat.one_ne_zero (congrArg Fin.val h)
  | ⟨1, _⟩ => fun h => Nat.zero_ne_one (congrArg Fin.val h)
theorem otherFin2_other (a : Fin 2) : otherFin2 (otherFin2 a) = a :=
  match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
theorem fin2_eq_or_eq_other (a b : Fin 2) : b = a ∨ b = otherFin2 a :=
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => Or.inl rfl | ⟨0, _⟩, ⟨1, _⟩ => Or.inr rfl
  | ⟨1, _⟩, ⟨0, _⟩ => Or.inr rfl | ⟨1, _⟩, ⟨1, _⟩ => Or.inl rfl
theorem relabelPolyPercept_binaryProbe (σ : PolyObsRelabel binaryProbeInterface)
    (p : PolyPercept binaryProbeInterface) : relabelPolyPercept σ p = p := by
  rcases p with ⟨⟨toks, hToks, scals, mask⟩, avail, rew, sigs⟩
  have hNil : toks = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks)
  subst hNil
  simp only [relabelPolyPercept, relabelStructuredObs, relabelTokens, permuteList, List.map_nil]
  congr 1
  · congr 1 <;> exact Vector.ext fun _ hi => (Nat.not_lt_zero _ hi).elim
  · exact Vector.ext fun _ hi => (Nat.not_lt_zero _ hi).elim
def binaryProbeWorld (target : Fin 2) : PolyWorld binaryProbeInterface where
  State := ℕ × Bool
  step s a := if s.1 = 0 then (1, decide (a.val = target.val)) else (s.1 + 1, false)
  percept s :=
    if s.1 = 1 then binaryProbePercept (if s.2 then Binary32.one else Binary32.one.negate)
    else binaryProbePercept Binary32.zero
def binaryProbeClass : PolyWorldClass binaryProbeInterface :=
  ⟨Fin 2, binaryProbeWorld, fun _ => (0, false)⟩
theorem binaryProbeWorld_inj {i₁ i₂ : Fin 2}
    (hw : binaryProbeWorld i₁ = binaryProbeWorld i₂) : i₁ = i₂ := by
  have hEv : decide ((0 : Nat) = i₁.val) = decide ((0 : Nat) = i₂.val) :=
    congrArg Prod.snd (congrFun (congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.1) (0, false))
      ⟨0, Nat.zero_lt_two⟩)
  match i₁, i₂ with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact Bool.noConfusion hEv
  | ⟨1, _⟩, ⟨0, _⟩ => exact Bool.noConfusion hEv
theorem binaryProbeWorld_state_fst (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target)))
        agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    have ih := binaryProbeWorld_state_fst target π σ agent t
    change (if (PolyKernel.stateAt w agent (0, false) t).1 = 0
      then (1, decide ((π.invFun (PolyKernel.actionAt w agent (0, false) t)).val = target.val))
      else ((PolyKernel.stateAt w agent (0, false) t).1 + 1, false)).1 = t + 1
    rw [ih]; cases t <;> rfl
theorem binaryProbeWorld_raw_state_fst (target : Fin 2) (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt (binaryProbeWorld target) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    let w := binaryProbeWorld target; have ih := binaryProbeWorld_raw_state_fst target agent t
    change (if (PolyKernel.stateAt w agent (0, false) t).1 = 0
      then (1, decide ((PolyKernel.actionAt w agent (0, false) t).val = target.val))
      else ((PolyKernel.stateAt w agent (0, false) t).1 + 1, false)).1 = t + 1
    rw [ih]; cases t <;> rfl

private theorem qtr {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem qel {a b c : ℚ} (h1 : a = b) (h2 : b ≤ c) : a ≤ c := le_of_eq_of_le h1 h2
private theorem qle {a b c : ℚ} (h1 : a ≤ b) (h2 : b = c) : a ≤ c := le_of_le_of_eq h1 h2
private theorem qadd {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem qadd_l {a b c : ℚ} (h : a ≤ b) : a + c ≤ b + c := add_le_add h le_rfl
private theorem qadd_r {a b c : ℚ} (h : b ≤ c) : a + b ≤ a + c := add_le_add le_rfl h
private theorem qmul_l {a b c : ℚ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private theorem qmul_r {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem qmul {a b c d : ℚ} : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d := mul_le_mul
private theorem qmul_nn {a b : ℚ} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := mul_nonneg
private theorem qadd_nn {a b : ℚ} : 0 ≤ a → 0 ≤ b → 0 ≤ a + b := add_nonneg
private theorem q0le1 : (0 : ℚ) ≤ 1 := zero_le_one
private theorem q0lt2 : (0 : ℚ) < 2 := two_pos
private theorem q2ne0 : (2 : ℚ) ≠ 0 := two_ne_zero
private theorem qabs_nn (a : ℚ) : 0 ≤ |a| := abs_nonneg a
private theorem qabs_of_nn {a : ℚ} : 0 ≤ a → |a| = a := abs_of_nonneg
private theorem qabs_of_pos {a : ℚ} : 0 < a → |a| = a := abs_of_pos
private theorem qabs_mul (a b : ℚ) : |a * b| = |a| * |b| := abs_mul a b
private theorem qabs_add (a b : ℚ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem qabs_sub (a b : ℚ) : |a - b| ≤ |a| + |b| := abs_sub a b
private theorem qabs_le {a b : ℚ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
private theorem qabs_zero : |(0 : ℚ)| = 0 := abs_zero
private theorem qabs_one : |(1 : ℚ)| = 1 := abs_one
private theorem qabs_neg (a : ℚ) : |-a| = |a| := abs_neg a
private theorem qone_mul (a : ℚ) : 1 * a = a := one_mul a
private theorem qmul_one (a : ℚ) : a * 1 = a := mul_one a
private theorem qmul_zero (a : ℚ) : a * 0 = 0 := mul_zero a
private theorem qzero_add (a : ℚ) : 0 + a = a := zero_add a
private theorem qneg_one_mul (a : ℚ) : (-1) * a = -a := neg_one_mul a
private theorem qsub_le_sub_r {a b : ℚ} (h : a ≤ b) (c : ℚ) : a - c ≤ b - c := sub_le_sub_right h c
private theorem qle_of_lt {a b : ℚ} : a < b → a ≤ b := le_of_lt
private theorem qlt_of_le_lt {a b c : ℚ} : a ≤ b → b < c → a < c := lt_of_le_of_lt
private theorem qlt_of_lt_le {a b c : ℚ} : a < b → b ≤ c → a < c := lt_of_lt_of_le
private theorem q2_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos q0lt2 k
private theorem q2_nn (k : Int) : (0 : ℚ) ≤ (2 : ℚ) ^ k := (q2_pos k).le
private theorem rtr {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem rel {a b c : ℝ} (h1 : a = b) (h2 : b ≤ c) : a ≤ c := le_of_eq_of_le h1 h2
private theorem rle {a b c : ℝ} (h1 : a ≤ b) (h2 : b = c) : a ≤ c := le_of_le_of_eq h1 h2
private theorem radd {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem rmul_l {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private theorem rmul {a b c d : ℝ} : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d := mul_le_mul
private theorem r0lt2 : (0 : ℝ) < 2 := two_pos
private theorem rabs_nn (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private theorem rabs_of_pos {a : ℝ} : 0 < a → |a| = a := abs_of_pos
private theorem rabs_le {a b : ℝ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
private theorem rle_of_lt {a b : ℝ} : a < b → a ≤ b := le_of_lt
private theorem rc_1 : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
private theorem rc_neg (a : ℚ) : ((-a : ℚ) : ℝ) = -(a : ℝ) := Rat.cast_neg a
private theorem rc_add (a b : ℚ) : ((a + b : ℚ) : ℝ) = (a : ℝ) + (b : ℝ) := Rat.cast_add a b
private theorem rc_sub (a b : ℚ) : ((a - b : ℚ) : ℝ) = (a : ℝ) - (b : ℝ) := Rat.cast_sub a b
private theorem rc_mul (a b : ℚ) : ((a * b : ℚ) : ℝ) = (a : ℝ) * (b : ℝ) := Rat.cast_mul a b
private theorem rc_div (a b : ℚ) : ((a / b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_div a b
private theorem rc_int (n : Int) : ((n : ℚ) : ℝ) = (n : ℝ) := Rat.cast_intCast n
private theorem rc_le {a b : ℚ} : (a : ℝ) ≤ (b : ℝ) ↔ a ≤ b := Rat.cast_le
private theorem rc_pos {a : ℚ} : (0 : ℝ) < (a : ℝ) ↔ 0 < a := Rat.cast_pos
private theorem rc_lo_lin (lo : Int) :
    (((lo : ℚ) * (7 / 10) - 1 / 1000 : ℚ) : ℝ) = (lo : ℝ) * (7 / 10) - 1 / 1000 := by
  rw [rc_sub, rc_mul, rc_int, rc_div, rc_div, rc_1, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat]
private theorem rc_hi_lin (hi : Int) :
    (((hi : ℚ) * (69 / 100) + 1 / 1000 : ℚ) : ℝ) = (hi : ℝ) * (69 / 100) + 1 / 1000 := by
  rw [rc_add, rc_mul, rc_int, rc_div, rc_div, rc_1, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat]
private theorem int_23_sub150 (n : Int) : (23 : Int) + (n - 150) = n - 127 := by omega
private theorem int_24_sub150 (n : Int) : (24 : Int) + (n - 150) = n - 126 := by omega
private theorem bounded32_eq_of_val {r : Interval32} {a b : Bounded32 r} (h : a.value = b.value) :
    a = b := by cases a; cases b; cases h; rfl
private theorem vec_get_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt
private theorem vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt
private theorem vec_get_set_self {α : Type} {n : Nat} (v : Vector α n) (a : α) (i : Fin n) :
    (v.set i.val a i.isLt).get i = a := Vector.getElem_set_self i.isLt
private theorem vec_get_set_ne {α : Type} {n : Nat} (v : Vector α n) (a : α) (i j : Fin n)
    (h : j ≠ i) : (v.set i.val a i.isLt).get j = v.get j :=
  Vector.getElem_set_ne (hi := i.isLt) (hj := j.isLt) (fun he => h (Fin.ext he.symm))
private theorem vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (k : Nat) → α → k < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt
private theorem binary32_negOne_finite : Binary32.one.negate.Finite :=
  of_decide_eq_true rfl
private theorem binary32_negOne_numerical : numerical32 Binary32.one.negate = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
private theorem binary32_eq_of_numerical_nonzero (x y : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hEq : numerical32 x = numerical32 y)
    (hNe : numerical32 x ≠ 0) : x = y := by
  have hKey : x.key = y.key := le_antisymm
    ((numerical32_order x y hx hy).mp (le_of_eq hEq))
    ((numerical32_order y x hy hx).mp (le_of_eq hEq.symm))
  have hxMagNe : x.magnitude ≠ 0 := fun hMag0 => by
    have hK0 : x.key = 0 := by
      rw [Binary32.key_eq_negative, hMag0]; cases x.negative <;> rfl
    have hZKey : Binary32.zero.key = 0 := rfl
    have hGe := (numerical32_order .zero x binary32_zero_finite hx).mpr
      (le_of_eq (hZKey.trans hK0.symm))
    have hLe := (numerical32_order x .zero hx binary32_zero_finite).mpr
      (le_of_eq (hK0.trans hZKey.symm))
    exact hNe (le_antisymm (qle hLe binary32_zero_numerical) (qel binary32_zero_numerical.symm hGe))
  have hSM : x.negative = y.negative ∧ x.magnitude = y.magnitude := by
    rw [Binary32.key_eq_negative, Binary32.key_eq_negative] at hKey
    cases hNx : x.negative <;> cases hNy : y.negative <;> rw [hNx, hNy] at hKey
    · rw [ite_eq_right Bool.false_ne_true] at hKey; exact ⟨rfl, Int.ofNat.inj hKey⟩
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl] at hKey; exfalso; omega
    · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true] at hKey; exfalso; omega
    · rw [ite_eq_left rfl] at hKey; exact ⟨rfl, Int.ofNat.inj (Int.neg_inj.mp hKey)⟩
  have hMod : ∀ u : Binary32, u.bits.toNat % 2 ^ 31 = u.magnitude := fun u =>
    (Nat.and_two_pow_sub_one_eq_mod u.bits.toNat 31).symm
  have hDiv : ∀ u : Binary32, u.bits.toNat / 2 ^ 31 = if u.negative then 1 else 0 := fun u => by
    have hS := word32_sign_exact u.bits
    have hLt2 : u.bits.toNat / 2 ^ 31 < 2 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.bits.toNat_lt rfl)
    by_cases hZ : u.bits &&& 0x80000000 = 0
    · have hN := hS.symm.trans (congrArg UInt32.toNat hZ)
      have hNeg : u.negative = false := by dsimp only [Binary32.negative]; rw [hZ]; rfl
      rw [hNeg]
      exact (Nat.mul_eq_zero.mp hN).resolve_right (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 31))
    · have hN : (u.bits.toNat / 2 ^ 31) * 2 ^ 31 ≠ 0 :=
        fun h0 => hZ (UInt32.toNat.inj (hS.trans h0))
      have hNeg : u.negative = true := by dsimp only [Binary32.negative]; exact bne_iff_ne.mpr hZ
      rw [hNeg]
      have hNe0 : u.bits.toNat / 2 ^ 31 ≠ 0 := (Nat.mul_ne_zero_iff.mp hN).1
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hLt2) (Nat.pos_of_ne_zero hNe0)
  cases x with | mk xb => cases y with | mk yb =>
  refine congrArg Binary32.mk (UInt32.toNat.inj ?_)
  have hEqD : xb.toNat / 2 ^ 31 = yb.toNat / 2 ^ 31 := by rw [hDiv ⟨xb⟩, hDiv ⟨yb⟩, hSM.1]
  have hEqM : xb.toNat % 2 ^ 31 = yb.toNat % 2 ^ 31 := by rw [hMod ⟨xb⟩, hMod ⟨yb⟩, hSM.2]
  exact ((Nat.div_add_mod xb.toNat (2 ^ 31)).symm.trans
    (by rw [hEqD, hEqM])).trans (Nat.div_add_mod yb.toNat (2 ^ 31))
private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  qtr (qle (sub_le_iff_le_add.mp (qtr (abs_sub_abs_le_abs_sub x y) h)) (add_comm e |y|))
    (qadd_l hy)
private theorem q_add_le_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e :=
  qle (sub_le_iff_le_add.mp (abs_le.mp h).2) (add_comm e y)
private theorem q_sub_le_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)
private theorem r_abs_le_of_q {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ (c : ℝ) :=
  rel (Rat.cast_abs q).symm ((Rat.cast_le (K := ℝ)).mpr h)
private theorem q_nn (n : Nat) : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
private theorem q_pos (n : Nat) (h : Nat.ble 1 n = true := by rfl) : (0 : ℚ) < (n : ℚ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem q_div_pos (a b : Nat) (ha : Nat.ble 1 a = true := by rfl)
    (hb : Nat.ble 1 b = true := by rfl) : (0 : ℚ) < (a : ℚ) / (b : ℚ) :=
  div_pos (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true ha))
    (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem q_le_nat (a b : Nat) (h : Nat.ble a b = true := by rfl) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
private theorem q_div_le_div (a b c d : Nat) (hb : Nat.ble 1 b = true := by rfl)
    (hd : Nat.ble 1 d = true := by rfl) (h : Nat.ble (a * d) (c * b) = true := by rfl) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb))
    (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hd)), ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
private theorem q_div_le_nat (a b c : Nat) (hb : Nat.ble 1 b = true := by rfl)
    (h : Nat.ble a (c * b) = true := by rfl) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
private theorem q_nat_le_div (c a b : Nat) (hb : Nat.ble 1 b = true := by rfl)
    (h : Nat.ble (c * b) a = true := by rfl) : (c : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
private theorem q_nat_le_of_nat {d n : Nat} (h : d ≤ n) : (d : ℚ) ≤ (n : ℚ) :=
  Nat.cast_le.mpr h
private theorem q_inv2_150_nn : (0 : ℚ) ≤ 1 / 2 ^ 150 :=
  div_nonneg zero_le_one (pow_nonneg zero_le_two _)
private theorem q_1p_nn : (0 : ℚ) ≤ 1 + 1 / 16777216 :=
  add_nonneg zero_le_one (q_div_nn 1 16777216)
private theorem q_consts :
    ((1073741824 : ℚ) = (2 : ℚ) ^ (30 : Nat)) ∧
    ((2 : ℚ) ^ (-17 : Int) / 2 ≤ 1) ∧
    (2 * (2 : ℚ) ^ (-17 : Int) ≤ 1) ∧
    ((64 : ℚ) = (2 : ℚ) ^ (6 : Int)) ∧
    ((128 : ℚ) = (2 : ℚ) ^ (7 : Int)) ∧
    ((1 : ℚ) / 137438953472 + 1 / 16384 * (1 / 137438953472) ≤ 1 / 68719476736) ∧
    ((1 : ℚ) / 16384 * (1 / 4) + 1024 * (1 / 68719476736) +
      (1 / 16384 + 1 / 68719476736) ≤ 1 / 8192) ∧
    ((1 : ℚ) / 8192 + 1025 * (1 / 137438953472) ≤ 1) ∧
    ((1 : ℚ) / 8192 + 1025 * (1 / 137438953472) + 1 / 16777216 < 9 / 100) ∧
    ((1 + 1 / 16777216 : ℚ) * (1 / 16384) + 1 / 1073741824 ≤ 1 / 1000) ∧
    ((1 : ℚ) / 3 * (1 / 16384) + 1 / 16384 + 1025 * (1 / 68719476736) ≤ 1 / 2) ∧
    ((1 : ℚ) / 16777216 + 1025 * (1 / 68719476736) ≤ 1 / 1000000) ∧
    ((1 : ℚ) / 65536 ≤ (2 / 3) * (1 / 32768) - 1 / 1000000) ∧
    ((1024 : ℚ) * (1 / 1073741824) ≤ (1 / 3 - (1 + 1 / 16777216) * (1 / 4)) * (1 / 32768)) ∧
    ((0 : ℚ) ≤ 1 / 3 - (1 + 1 / 16777216) * (1 / 4)) ∧
    ((2 : ℚ) / 1000000 + (17 / 16777216 + 1 / 1073741824) < 1 / 200000) ∧
    ((1 : ℚ) / 512 / (1 / 32768) ≤ 64) ∧
    ((1025 : ℚ) * (1 / 1000 * 1 + 1 / 68719476736) ≤ 65536) ∧
    ((64 : ℚ) + 1 ≤ 128) ∧
    ((1 : ℚ) / 512 = (2 : ℚ) ^ (-9 : Int)) := by norm_num
private theorem q_ln_consts :
    ((-33 : ℚ) * (69 / 100) + 1 / 1000 ≤ -11) ∧
    ((-11 : ℚ) ≤ (-15 : ℚ) * (7 / 10) - 1 / 1000) ∧
    ((-14 : ℚ) * (69 / 100) + 1 / 1000 ≤ -9) ∧
    ((-9 : ℚ) ≤ (-4 : ℚ) * (7 / 10) - 1 / 1000) ∧
    ((-32 : ℚ) ≤ (-34 : ℚ) * (7 / 10)) ∧
    ((-32 : ℚ) ≤ (-15 : ℚ) * (7 / 10)) ∧
    ((-32 : ℚ) ≤ (-4 : ℚ) * (7 / 10)) ∧
    ((1 : ℚ) - 1 / 3 = 2 / 3) ∧
    ((1 : ℚ) + 1 / 137438953472 ≤ 2) ∧
    ((16 : ℚ) + 2 / 1000000 ≤ 17) ∧
    ((1 : ℚ) / 2 + 1 / 16777216 ≤ 1) := by norm_num
private theorem q_inv2_150_le : (1 : ℚ) / 2 ^ 150 ≤ 1 / 1073741824 :=
  one_div_le_one_div_of_le (q_pos 1073741824)
    (qel q_consts.1 (pow_le_pow_right₀ one_le_two (Nat.le_of_ble_eq_true rfl)))
private theorem r_narrow_lim_4 :
    (4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
  have h1 : (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int) := by
    have hLt : (2 : ℝ) ^ (-24 : Int) < (2 : ℝ) ^ (0 : Int) :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (of_decide_eq_true rfl)
    rw [zpow_zero] at hLt
    exact lt_sub_iff_add_lt.mpr (lt_of_lt_of_eq (add_lt_add_right hLt 1) one_add_one_eq_two)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (127 : Int) :=
    rel (show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (of_decide_eq_true rfl))
  exact lt_of_le_of_lt h4 (lt_of_eq_of_lt (one_mul _).symm
    (mul_lt_mul_of_pos_right h1 (zpow_pos zero_lt_two _)))
private theorem r_consts :
    (((1 / 16777216 : ℚ) : ℝ) = (1 / 8388608 : ℝ) / 2) ∧
    ((69 : ℝ) / 100 ≤ (6931471805 : ℝ) / 10000000000) ∧
    ((6931471806 : ℝ) / 10000000000 ≤ 7 / 10) ∧
    ((1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ((2 : ℝ) ^ (-18 : Int)) ≤ 1 / 1000) ∧
    ((1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (1 / 8388608 : ℝ) ≤ 1 / 1000000) ∧
    ((48 : ℝ) / 1000000 ≤ (49 / 1000000 : ℝ) * (999 / 1000)) ∧
    ((51 / 1000000 : ℝ) * (1000 / 999) ≤ 52 / 1000000) ∧
    ((0 : ℝ) < 999 / 1000) ∧ ((999 : ℝ) / 1000 = -((1 : ℝ) / 1000) + 1) ∧
    (((999 : ℝ) / 1000)⁻¹ = 1000 / 999) ∧
    ((48 : ℝ) / 1000000 - 1 / 1000000 = 47 / 1000000) ∧
    ((52 : ℝ) / 1000000 + 1 / 1000000 = 53 / 1000000) ∧
    (((2 : ℝ) ^ (5 : Int)) = 32) ∧
    ((0 : ℝ) ≤ 69 / 100) ∧ ((0 : ℝ) ≤ 32) ∧ ((0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int)) ∧
    ((0 : ℝ) < 49 / 1000000) ∧ ((0 : ℝ) ≤ 51 / 1000000) ∧
    ((1 : ℝ) / 8388608 = (2 : ℝ) ^ (-23 : Int)) := by norm_num
private theorem ulp_bin32_pow0 : ulp Format.binary32 ((2 : ℝ) ^ (0 : Int)) = 1 / 8388608 :=
  (ulp_zpow Format.binary32 0).trans
    ((congrArg ((2 : ℝ) ^ ·) (rfl : Format.binary32.targetExponent (0 + 1) = -23)).trans
      r_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)
private theorem ulp_bin32_pow5 :
    ulp Format.binary32 ((2 : ℝ) ^ (5 : Int)) = (2 : ℝ) ^ (-18 : Int) :=
  (ulp_zpow Format.binary32 5).trans
    (congrArg ((2 : ℝ) ^ ·) (rfl : Format.binary32.targetExponent (5 + 1) = -18))
private theorem r_div_of_q {a b : Nat} {x : ℚ} (h : (a : ℚ) / (b : ℚ) ≤ x) :
    (a : ℝ) / (b : ℝ) ≤ (x : ℝ) :=
  rel ((Rat.cast_div (a : ℚ) (b : ℚ)).trans (congrArg₂ (· / ·)
    (Rat.cast_natCast (α := ℝ) a) (Rat.cast_natCast (α := ℝ) b))).symm
    ((Rat.cast_le (K := ℝ)).mpr h)
private theorem r_le_div_of_q {a b : Nat} {x : ℚ} (h : x ≤ (a : ℚ) / (b : ℚ)) :
    (x : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  rle ((Rat.cast_le (K := ℝ)).mpr h)
    ((Rat.cast_div (a : ℚ) (b : ℚ)).trans (congrArg₂ (· / ·)
      (Rat.cast_natCast (α := ℝ) a) (Rat.cast_natCast (α := ℝ) b)))
private theorem q_div_of_r {a b : Nat} {x : ℚ} (h : (a : ℝ) / (b : ℝ) ≤ (x : ℝ)) :
    (a : ℚ) / (b : ℚ) ≤ x :=
  (Rat.cast_le (K := ℝ)).mp (rel ((Rat.cast_div (a : ℚ) (b : ℚ)).trans (congrArg₂ (· / ·)
    (Rat.cast_natCast (α := ℝ) a) (Rat.cast_natCast (α := ℝ) b))) h)
private theorem q_le_div_of_r {a b : Nat} {x : ℚ} (h : (x : ℝ) ≤ (a : ℝ) / (b : ℝ)) :
    x ≤ (a : ℚ) / (b : ℚ) :=
  (Rat.cast_le (K := ℝ)).mp (rle h ((Rat.cast_div (a : ℚ) (b : ℚ)).trans (congrArg₂ (· / ·)
    (Rat.cast_natCast (α := ℝ) a) (Rat.cast_natCast (α := ℝ) b))).symm)
private theorem op32_finite_of_dyadic (opM : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (left right res : Binary32) (hl : left.Finite) (hr : right.Finite) (exactVal : ℚ)
    (hBound : |exactVal| ≤ 64)
    (hOp : ModelNormalized Format.binary32 (opM (decoded32 left) (decoded32 right)) ∧
      |unpackedValue (opM (decoded32 left) (decoded32 right)) - exactVal| ≤ 1)
    (hDecEq : decoded32 res = unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack))) :
    res.Finite := by
  have hFits : ModelFits Format.binary32 (opM (decoded32 left) (decoded32 right)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 7
      (of_decide_eq_true rfl)
      (qle (qtr (q_abs_le_of_sub hOp.2 hBound)
        q_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) q_consts.2.2.2.2.1)
  have hDec : unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack)) =
      opM (decoded32 left) (decoded32 right) := by
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite res).mp (by
    rw [hDecEq, hDec]; exact model_normalized_finite _ _ hOp.1)
private theorem b32_decoded_norm (x : Binary32) (hx : x.Finite) :
    ModelNormalized Format.binary32 (decoded32 x) :=
  (model_unpack_format Format.binary32 (Nat.le_of_ble_eq_true rfl) x.bits.toBitVec
    ((model_decoded32_finite x).mpr hx)).1
private theorem binary32_mul_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 64) : (x.mul y).Finite :=
  let hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6 (qle hB q_consts.2.2.2.1)
  op32_finite_of_dyadic (UnpackedFloat.mul Format.binary32) x y (x.mul y) hx hy _ hB
    ⟨hOp.1, qtr hOp.2 q_consts.2.1⟩ rfl
private theorem binary32_add_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x + numerical32 y| ≤ 64) : (x.add y).Finite :=
  let hOp := model_add_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6 (qle hB q_consts.2.2.2.1)
  op32_finite_of_dyadic (UnpackedFloat.add Format.binary32) x y (x.add y) hx hy _ hB
    ⟨hOp.1, qtr hOp.2 q_consts.2.1⟩ rfl
private theorem binary32_sub_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) : (x.sub y).Finite :=
  let hOp := model_sub_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6 (qle hB q_consts.2.2.2.1)
  op32_finite_of_dyadic (UnpackedFloat.sub Format.binary32) x y (x.sub y) hx hy _ hB
    ⟨hOp.1, qtr hOp.2 q_consts.2.1⟩ rfl
private theorem binary32_div_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 64) : (x.div y).Finite :=
  let hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 6 (qle hB q_consts.2.2.2.1)
  op32_finite_of_dyadic (UnpackedFloat.div Format.binary32) x y (x.div y) hx hy _ hB
    ⟨hOp.1, qtr hOp.2 q_consts.2.2.1⟩ rfl
private theorem binary32_mul_zero_right (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := binary32_mul_finite_of_abs_le x y hx hy
    (qel (by rw [hy0, mul_zero, abs_zero]) (q_nn 64))
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
private theorem binary32_mul_zero_left (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := binary32_mul_finite_of_abs_le x y hx hy
    (qel (by rw [hx0, zero_mul, abs_zero]) (q_nn 64))
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
theorem binary32_add_zero_right (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) (hxB : |numerical32 x| ≤ 64) :
    (x.add y).Finite ∧ numerical32 (x.add y) = numerical32 x := by
  have hF := binary32_add_finite_of_abs_le x y hx hy (qel (by rw [hy0, add_zero]) hxB)
  have hR := binary32_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩
private theorem binary32_add_zero_left (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hyB : |numerical32 y| ≤ 64) :
    (x.add y).Finite ∧ numerical32 (x.add y) = numerical32 y := by
  have hF := binary32_add_finite_of_abs_le x y hx hy (qel (by rw [hx0, zero_add]) hyB)
  have hR := binary32_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact32 y hy] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩
private theorem binary32_sub_zero_right (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) (hxB : |numerical32 x| ≤ 64) :
    (x.sub y).Finite ∧ numerical32 (x.sub y) = numerical32 x := by
  have hF := binary32_sub_finite_of_abs_le x y hx hy (qel (by rw [hy0, sub_zero]) hxB)
  have hR := binary32_sub_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, sub_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩
private theorem binary32_mul_sign_exact (s x : Binary32) (hs : s.Finite) (hx : x.Finite)
    (hsVal : numerical32 s = 1 ∨ numerical32 s = -1) (hxB : |numerical32 x| ≤ 64) :
    (s.mul x).Finite ∧ numerical32 (s.mul x) = numerical32 s * numerical32 x := by
  have hF := binary32_mul_finite_of_abs_le s x hs hx
    (hsVal.elim (fun h1 => qel (by rw [h1, one_mul]) hxB)
      (fun h1 => qel (by rw [h1, neg_one_mul, abs_neg]) hxB))
  have hR := binary32_mul_roundNearestEven s x hs hx hF
  rcases hsVal with h1 | h1 <;> rw [h1] at hR ⊢
  · rw [Rat.cast_one, one_mul, roundNearestEven_exact32 x hx] at hR
    exact ⟨hF, (Rat.cast_inj.mp hR).trans (one_mul _).symm⟩
  · rw [Rat.cast_neg, Rat.cast_one, neg_one_mul, roundNearestEven_neg,
      roundNearestEven_exact32 x hx, ← Rat.cast_neg] at hR
    exact ⟨hF, (Rat.cast_inj.mp hR).trans (neg_one_mul _).symm⟩
private theorem binary32_mul_one_right (x : Binary32) (hx : x.Finite) (hxB : |numerical32 x| ≤ 64) :
    (x.mul .one).Finite ∧ numerical32 (x.mul .one) = numerical32 x := by
  have hF := binary32_mul_finite_of_abs_le x .one hx binary32_one_finite
    (qel (by rw [binary32_one_numerical, mul_one]) hxB)
  have hR := binary32_mul_roundNearestEven x .one hx binary32_one_finite hF
  rw [binary32_one_numerical, Rat.cast_one, mul_one, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩
private theorem binary64_mul_zero_left (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (qel (by rw [hx0, zero_mul, abs_zero]) (q_nn 16777216))).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
private theorem binary64_mul_zero_right (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (qel (by rw [hy0, mul_zero, abs_zero]) (q_nn 16777216))).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
private theorem binary64_add_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  have hF := (binary64_add_finite_error x y hx hy
    (qel (by rw [hx0, hy0, add_zero, abs_zero]) (q_nn 16777216))).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, add_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
private theorem narrow_zero_of_numerical (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_lt y hy (lt_of_eq_of_lt
    (by rw [hy0, Rat.cast_zero, abs_zero]) (lt_trans (by norm_num : (0 : ℝ) < 4) r_narrow_lim_4))
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
private theorem narrow_error_unit (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 1) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 16777216 := by
  have hBR : |(numerical64 y : ℝ)| ≤ (1 : ℝ) := rle (r_abs_le_of_q hB) Rat.cast_one
  have hF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hy
      (lt_of_le_of_lt hBR (lt_trans (by norm_num : (1 : ℝ) < 4) r_narrow_lim_4))
  have hU := ulp_mono Format.binary32 (abs_nonneg _) (rle hBR (zpow_zero (2 : ℝ)).symm)
  rw [ulp_abs, ulp_bin32_pow0] at hU
  have hErrR : |((numerical32 (Conversion.narrow y) : ℚ) : ℝ) - (numerical64 y : ℝ)| ≤
      ((1 / 16777216 : ℚ) : ℝ) := by
    rw [narrow_roundNearestEven y hy hF, r_consts.1]
    exact rtr (roundNearestEven_half_ulp Format.binary32 _)
      (div_le_div_of_nonneg_right hU zero_le_two)
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hErrR
  exact ⟨hF, (Rat.cast_le (K := ℝ)).mp hErrR⟩
private theorem dotReduce32_zero_widen {dim : Nat} (lhs rhs : Fin dim → Binary32)
    (hL : ∀ i : Fin dim, (lhs i).Finite ∧ numerical32 (lhs i) = 0)
    (hR : ∀ i : Fin dim, (rhs i).Finite) :
    ((dotReduce32Costed fun i =>
      (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))).val).Finite
    ∧ numerical32 (dotReduce32Costed fun i =>
        (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))).val = 0 := by
  let term : Fin dim → Binary64 :=
    fun i => (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))
  have hZero : ∀ i : Fin dim, (term i).Finite ∧ numerical64 (term i) = 0 := fun i =>
    binary64_mul_zero_left _ _ (Conversion.widen_finite _ (hL i).1)
      (Conversion.widen_finite _ (hR i)) ((numerical_widen_exact _ (hL i).1).trans (hL i).2)
  have hFold : ∀ (xs : List (Fin dim)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      (xs.foldl (fun a idx => a.add (term idx)) acc).Finite ∧
        numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) = 0 := by
    intro xs; induction xs with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons x rest ih =>
      intro acc hF h0
      have hS := binary64_add_zero_zero acc (term x) hF (hZero x).1 h0 (hZero x).2
      exact ih _ hS.1 hS.2
  have h64 := hFold (List.finRange dim) (Binary64.ofUInt64 0) binary64_zero_finite
    binary64_zero_numerical
  simp only [dotReduce32Costed, dotReduce64Costed, CostedWith.bind_val, CostedWith.finRange_val,
    CostedWith.foldl_val, CostedWith.op_val]
  exact narrow_zero_of_numerical _ h64.1 h64.2
private theorem tdError_exact_of_zero_boot_vOld (r gamma boot vOld : Binary32)
    (hr : r.Finite) (hrB : |numerical32 r| ≤ 4) (hBootF : boot.Finite)
    (hBoot0 : numerical32 boot = 0) (hvOldF : vOld.Finite) (hvOld0 : numerical32 vOld = 0) :
    (tdError r gamma boot vOld).Finite ∧
      numerical32 (tdError r gamma boot vOld) = numerical32 r := by
  dsimp only [tdError]
  have hGF := (Acorn.Poly.unitInterval.saturate_contains gamma).1
  let gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hMul := binary64_mul_zero_right _ _ (Conversion.widen_finite _ hGF)
    (Conversion.widen_finite _ hBootF) ((numerical_widen_exact _ hBootF).trans hBoot0)
  have hWrF := Conversion.widen_finite r hr
  have hAddF := (binary64_add_finite_error _ gn hWrF hMul.1
    (qel (by rw [numerical_widen_exact r hr, hMul.2, add_zero]) (qtr hrB (q_le_nat 4 16777216)))).1
  have hAddR := binary64_add_roundNearestEven _ gn hWrF hMul.1 hAddF
  rw [hMul.2, Rat.cast_zero, add_zero, roundNearestEven_exact64 _ hWrF] at hAddR
  have hAddN : numerical64 ((Conversion.widen r).add gn) = numerical32 r :=
    (Rat.cast_inj.mp hAddR).trans (numerical_widen_exact r hr)
  have hWvF := Conversion.widen_finite vOld hvOldF
  let diff64 := ((Conversion.widen r).add gn).sub (Conversion.widen vOld)
  have hSubF := (binary64_sub_finite_error _ _ hAddF hWvF
    (qel (by rw [hAddN, numerical_widen_exact vOld hvOldF, hvOld0, sub_zero])
      (qtr hrB (q_le_nat 4 16777216)))).1
  have hSubR := binary64_sub_roundNearestEven _ _ hAddF hWvF hSubF
  rw [numerical_widen_exact vOld hvOldF, hvOld0, Rat.cast_zero, sub_zero,
    roundNearestEven_exact64 _ hAddF] at hSubR
  have hSubN : numerical64 diff64 = numerical32 r := (Rat.cast_inj.mp hSubR).trans hAddN
  have hNarF : (Conversion.narrow diff64).Finite := narrow_finite_of_abs_lt diff64 hSubF
    (lt_of_le_of_lt (rel (congrArg (fun q : ℚ => |(q : ℝ)|) hSubN)
      (rle (r_abs_le_of_q hrB) (Rat.cast_ofNat (α := ℝ) 4))) r_narrow_lim_4)
  have hNarR := narrow_roundNearestEven diff64 hSubF hNarF
  rw [hSubN, roundNearestEven_exact32 r hr] at hNarR
  exact ⟨hNarF, Rat.cast_inj.mp hNarR⟩
private theorem symmetric32_contains_of_abs_le (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    domain.range.Contains x := by
  have hUpperNN := qtr (abs_nonneg _) hLe
  have hMagEq : domain.range.lower.magnitude = domain.range.upper.magnitude := by
    rw [domain.symmetric]; dsimp only [Binary32.magnitude, Binary32.negate]
    have hMask : (domain.range.upper.bits ^^^ 0x80000000) &&& 0x7fffffff =
        domain.range.upper.bits &&& 0x7fffffff := by
      apply UInt32.toNat.inj
      change ((domain.range.upper.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) =
        (domain.range.upper.bits.toNat &&& (2 ^ 31 - 1))
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    rw [hMask]
  have hMagLe := (numerical32_magnitude_order x domain.range.upper hx domain.range.upperFinite).mp
    (qle hLe (abs_of_nonneg hUpperNN).symm)
  have hZeroLo : domain.range.lower.key ≤ 0 := domain.zeroLegal.2.1
  have hZeroHi : 0 ≤ domain.range.upper.key := domain.zeroLegal.2.2
  refine ⟨hx, ?_, ?_⟩
  · rw [Binary32.key_eq_negative domain.range.lower] at hZeroLo ⊢
    rw [Binary32.key_eq_negative x, hMagEq]
    cases hL : domain.range.lower.negative <;> cases hX : x.negative <;>
      simp only [hL, Bool.false_eq_true, ↓reduceIte] at hZeroLo ⊢ <;> omega
  · rw [Binary32.key_eq_negative domain.range.upper] at hZeroHi ⊢
    rw [Binary32.key_eq_negative x]
    cases hU : domain.range.upper.negative <;> cases hX : x.negative <;>
      simp only [hU, Bool.false_eq_true, ↓reduceIte] at hZeroHi ⊢ <;> omega
private theorem projectSymmetric_eq_of_abs_le (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    (Bounded32.projectSymmetric domain x).value = x :=
  domain.symmetric_project_identity x (symmetric32_contains_of_abs_le domain x hx hLe)
private theorem projSym_zero_eq (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hx0 : numerical32 x = 0) (hu : 0 ≤ numerical32 domain.range.upper) :
    (Bounded32.projectSymmetric domain x).value = x :=
  projectSymmetric_eq_of_abs_le domain x hx (qel (by rw [hx0, abs_zero]) hu)
private theorem nw32_pow2_bounds (w : UInt32) (eLo eHi : Int)
    (hLo : Nat.ble 1 (w.toNat / 2 ^ 23) = true := by rfl)
    (hHi : Nat.ble (w.toNat / 2 ^ 23) 254 = true := by rfl)
    (heLo : (((w.toNat / 2 ^ 23 : Nat) : Int) - 127 == eLo) = true := by rfl)
    (heHi : (((w.toNat / 2 ^ 23 : Nat) : Int) - 126 == eHi) = true := by rfl) :
    (⟨w⟩ : Binary32).Finite ∧
      (2 : ℚ) ^ eLo ≤ numerical32 ⟨w⟩ ∧ numerical32 ⟨w⟩ ≤ (2 : ℚ) ^ eHi := by
  have h := normal_pos_word32_numerical w (Nat.le_of_ble_eq_true hLo) (Nat.le_of_ble_eq_true hHi)
  have hPos : (0 : ℚ) ≤ (2 : ℚ) ^ (((w.toNat / 2 ^ 23 : Nat) : Int) - 150) := q2_nn _
  have hModLt : w.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos 23)
  have hMLo : (2 : ℚ) ^ (23 : Int) ≤ ((2 ^ 23 + w.toNat % 2 ^ 23 : Nat) : ℚ) :=
    qel ((zpow_natCast (2 : ℚ) 23).trans
      ((Nat.cast_pow 2 23).trans (congrArg (· ^ 23) (Nat.cast_ofNat (R := ℚ)))).symm)
      (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hMHi : ((2 ^ 23 + w.toNat % 2 ^ 23 : Nat) : ℚ) ≤ (2 : ℚ) ^ (24 : Int) :=
    qle (Nat.cast_le.mpr (Nat.le_of_lt (Nat.add_lt_add_left hModLt (2 ^ 23))))
      (((Nat.cast_pow 2 24).trans (congrArg (· ^ 24) (Nat.cast_ofNat (R := ℚ)))).trans
        (zpow_natCast (2 : ℚ) 24).symm)
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2, ← beq_iff_eq.mp heLo]
    have h1 := qmul_r hMLo hPos
    rw [← zpow_add₀ q2ne0] at h1
    exact qel (congrArg ((2 : ℚ) ^ ·) (int_23_sub150 _).symm) h1
  · rw [h.2, ← beq_iff_eq.mp heHi]
    have h2 := qmul_r hMHi hPos
    rw [← zpow_add₀ q2ne0] at h2
    exact qle h2 (congrArg ((2 : ℚ) ^ ·) (int_24_sub150 _))
private theorem nw32_div_eq (w : UInt32) (m k : Nat)
    (hLo : Nat.ble 1 (w.toNat / 2 ^ 23) = true := by rfl)
    (hHi : Nat.ble (w.toNat / 2 ^ 23) 254 = true := by rfl)
    (hm : (2 ^ 23 + w.toNat % 2 ^ 23 == m) = true := by rfl)
    (hk : (((w.toNat / 2 ^ 23 : Nat) : Int) - 150 == -(k : Int)) = true := by rfl) :
    (⟨w⟩ : Binary32).Finite ∧ numerical32 ⟨w⟩ = (m : ℚ) / ((2 ^ k : Nat) : ℚ) := by
  have h := normal_pos_word32_numerical w (Nat.le_of_ble_eq_true hLo) (Nat.le_of_ble_eq_true hHi)
  refine ⟨h.1, ?_⟩
  rw [h.2, beq_iff_eq.mp hm, beq_iff_eq.mp hk, zpow_neg, zpow_natCast, div_eq_mul_inv,
    Nat.cast_pow, Nat.cast_ofNat]
private theorem r_zpow_cast (n : Int) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n :=
  (Rat.cast_zpow (2 : ℚ) n).trans (congrArg (· ^ n) (Rat.cast_ofNat (α := ℝ) 2))
private theorem ln_bounds_of_pow2 (x : Binary32) (hx : x.Finite) (lo hi : Int)
    (hLo : (2 : ℚ) ^ lo ≤ numerical32 x) (hHi : numerical32 x ≤ (2 : ℚ) ^ hi)
    (hLoHi : decide (lo ≤ hi) = true := by rfl) (hHi0 : decide (hi ≤ 0) = true := by rfl)
    (hLoB : (-32 : ℚ) ≤ (lo : ℚ) * (7 / 10)) :
    (Portable.ln x).Finite ∧
      |(numerical32 (Portable.ln x) : ℝ) - Real.log (numerical32 x : ℝ)| ≤ 1 / 1000 ∧
      (lo : ℚ) * (7 / 10) - 1 / 1000 ≤ numerical32 (Portable.ln x) ∧
      numerical32 (Portable.ln x) ≤ (hi : ℚ) * (69 / 100) + 1 / 1000 := by
  have hxPos : 0 < numerical32 x := qlt_of_lt_le (q2_pos lo) hLo
  have hLn := PortableLnError.ln_error x hx hxPos
  have hLoR : (2 : ℝ) ^ lo ≤ (numerical32 x : ℝ) := rel (r_zpow_cast lo).symm (rc_le.mpr hLo)
  have hHiR : (numerical32 x : ℝ) ≤ (2 : ℝ) ^ hi := rle (rc_le.mpr hHi) (r_zpow_cast hi)
  have hLogLo : (lo : ℝ) * Real.log 2 ≤ Real.log (numerical32 x : ℝ) :=
    rel (Real.log_zpow 2 lo).symm (Real.log_le_log (zpow_pos r0lt2 lo) hLoR)
  have hLogHi : Real.log (numerical32 x : ℝ) ≤ (hi : ℝ) * Real.log 2 :=
    rle (Real.log_le_log (rc_pos.mpr hxPos) hHiR) (Real.log_zpow 2 hi)
  have hL2 := PortableExpError.log2_bounds
  have hRC := r_consts; have hRCt := hRC.2.2.2.2.2.2.2.2.2.2.2.2
  have hL2Lo : (69 : ℝ) / 100 ≤ Real.log 2 := rtr hRC.2.1 (rle_of_lt hL2.1)
  have hL2Hi : Real.log 2 ≤ 7 / 10 := rtr (rle_of_lt hL2.2) hRC.2.2.1
  have hHiR0 : (hi : ℝ) ≤ 0 := Int.cast_nonpos.mpr (of_decide_eq_true hHi0)
  have hLoR0 : (lo : ℝ) ≤ 0 :=
    Int.cast_nonpos.mpr (le_trans (of_decide_eq_true hLoHi) (of_decide_eq_true hHi0))
  have hLogGe : (lo : ℝ) * (7 / 10) ≤ Real.log (numerical32 x : ℝ) :=
    rtr (mul_le_mul_of_nonpos_left hL2Hi hLoR0) hLogLo
  have hLogLe : Real.log (numerical32 x : ℝ) ≤ (hi : ℝ) * (69 / 100) :=
    rtr hLogHi (mul_le_mul_of_nonpos_left hL2Lo hHiR0)
  have hLoBR : (-32 : ℝ) ≤ (lo : ℝ) * (7 / 10) := by
    have hC := rc_le.mpr hLoB
    rw [rc_neg, Rat.cast_ofNat, rc_mul, rc_int, rc_div, Rat.cast_ofNat, Rat.cast_ofNat] at hC
    exact hC
  have hLogNonpos : Real.log (numerical32 x : ℝ) ≤ 0 :=
    rtr hLogLe (mul_nonpos_of_nonpos_of_nonneg hHiR0 hRCt.2.1)
  have hLogAbs : |Real.log (numerical32 x : ℝ)| ≤ (2 : ℝ) ^ (5 : Int) :=
    rle (rabs_le.mpr ⟨rtr hLoBR hLogGe, rtr hLogNonpos hRCt.2.2.1⟩) hRCt.1.symm
  have hUlp : ulp Format.binary32 (Real.log (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-18 : Int) :=
    rel (ulp_abs Format.binary32 _).symm
      (rle (ulp_mono Format.binary32 (rabs_nn _) hLogAbs) ulp_bin32_pow5)
  have hErr : |(numerical32 (Portable.ln x) : ℝ) - Real.log (numerical32 x : ℝ)| ≤ 1 / 1000 :=
    rtr hLn.2.1 (rtr (rmul_l hUlp hRCt.2.2.2.1) hRC.2.2.2.1)
  have hErrB := rabs_le.mp hErr
  have hOutLoR : (lo : ℝ) * (7 / 10) - 1 / 1000 ≤ (numerical32 (Portable.ln x) : ℝ) :=
    sub_le_iff_le_add.mpr (rtr hLogGe (neg_le_sub_iff_le_add.mp hErrB.1))
  have hOutHiR : (numerical32 (Portable.ln x) : ℝ) ≤ (hi : ℝ) * (69 / 100) + 1 / 1000 :=
    rtr (rle (sub_le_iff_le_add.mp hErrB.2) (add_comm _ _)) (radd hLogLe le_rfl)
  exact ⟨hLn.1, hErr, rc_le.mp (rel (rc_lo_lin lo) hOutLoR),
    rc_le.mp (rle hOutHiR (rc_hi_lin hi).symm)⟩
private theorem defaultMetaStep_val_eq :
    defaultControlConfig.metaStep.value = ⟨0x3a83126f⟩ := of_decide_eq_true rfl
private theorem defaultEta_div_self :
    Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div defaultControlConfig.eta) =
      Binary32.one := of_decide_eq_true rfl
private theorem defaultControl_analytic :
    defaultControlConfig.betaInitial.value = Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩ ∧
    (-11 : ℚ) ≤ numerical32 defaultControlConfig.betaInitial.value ∧
    numerical32 defaultControlConfig.betaInitial.value ≤ -9 ∧
    defaultControlConfig.betaInitialAlpha.Finite ∧
    (1 : ℚ) / 32768 ≤ numerical32 defaultControlConfig.betaInitialAlpha ∧
    numerical32 defaultControlConfig.betaInitialAlpha ≤ 1 / 16384 := by
  have hLN := q_ln_consts; have hRC := r_consts
  have hMinW := nw32_pow2_bounds Acorn.Constants.etaMin1e10Bits (-34) (-33)
  have hAlW := nw32_pow2_bounds Acorn.Constants.alphaInit5e5Bits (-15) (-14)
  have hEtaW := nw32_pow2_bounds Acorn.Constants.eta01Bits (-4) (-3)
  have hAlDiv := nw32_div_eq Acorn.Constants.alphaInit5e5Bits 13743895 38
  have hLnMin := ln_bounds_of_pow2 _ hMinW.1 (-34) (-33) hMinW.2.1 hMinW.2.2 rfl rfl
    hLN.2.2.2.2.1
  have hLnAl := ln_bounds_of_pow2 _ hAlW.1 (-15) (-14) hAlW.2.1 hAlW.2.2 rfl rfl
    hLN.2.2.2.2.2.1
  have hLnEta := ln_bounds_of_pow2 _ hEtaW.1 (-4) (-3) hEtaW.2.1 hEtaW.2.2 rfl rfl
    hLN.2.2.2.2.2.2.1
  have hAlLo : (-11 : ℚ) ≤ numerical32 (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩) :=
    qtr hLN.2.1 hLnAl.2.2.1
  have hAlHi : numerical32 (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩) ≤ -9 :=
    qtr hLnAl.2.2.2 hLN.2.2.1
  have hLoEq : defaultControlConfig.betaRange.lower =
      Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩ := by dsimp only [defaultControlConfig]
  have hHiEq : defaultControlConfig.betaRange.upper =
      Portable.ln ⟨Acorn.Constants.eta01Bits⟩ := by dsimp only [defaultControlConfig]
  have hCont : defaultControlConfig.betaRange.Contains
      (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩) :=
    ⟨hLnAl.1,
      (by rw [hLoEq]
          exact (numerical32_order _ _ hLnMin.1 hLnAl.1).mp (qtr (qtr hLnMin.2.2.2 hLN.1) hAlLo)),
      (by rw [hHiEq]
          exact (numerical32_order _ _ hLnAl.1 hLnEta.1).mp
            (qtr hAlHi (qtr hLN.2.2.2.1 hLnEta.2.2.1)))⟩
  have hInitEq : defaultControlConfig.betaInitial.value =
      defaultControlConfig.betaRange.saturate
        (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩) := by
    dsimp only [defaultControlConfig, Bounded32.project]
  have hBetaEq : defaultControlConfig.betaInitial.value =
      Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩ :=
    hInitEq.trans (defaultControlConfig.betaRange.saturate_identity _ hCont)
  have hBetaLo : (-11 : ℚ) ≤ numerical32 defaultControlConfig.betaInitial.value :=
    qle hAlLo (congrArg numerical32 hBetaEq).symm
  have hBetaHi : numerical32 defaultControlConfig.betaInitial.value ≤ -9 :=
    qel (congrArg numerical32 hBetaEq) hAlHi
  have hBetaKey : defaultControlConfig.betaInitial.value.key ≤ 0x42b17217 :=
    le_trans
      ((numerical32_order _ .zero defaultControlConfig.betaInitial.legal.1 binary32_zero_finite).mp
        (qle (qtr hBetaHi (neg_nonpos.mpr (q_nn 9))) binary32_zero_numerical.symm))
      (of_decide_eq_true rfl)
  have hExp := PortableExpError.exp_error defaultControlConfig.betaInitial.value
    defaultControlConfig.betaInitial.legal.1 hBetaKey
  rw [← defaultControlConfig.betaInitialAlpha_eq] at hExp
  have hAl49R : (49 : ℝ) / 1000000 ≤ (numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ : ℝ) :=
    r_div_of_q (qle (q_div_le_div 49 1000000 13743895 (2 ^ 38)) hAlDiv.2.symm)
  have hAl51R : (numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ : ℝ) ≤ 51 / 1000000 :=
    r_le_div_of_q (qel hAlDiv.2 (q_div_le_div 13743895 (2 ^ 38) 51 1000000))
  have hRCm := hRC.2.2.2.2.2.2.2
  have hRCt := hRCm.2.2.2.2.2.2.2.2
  have hAlPosR : (0 : ℝ) < (numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ : ℝ) :=
    lt_of_lt_of_le hRCt.2.1 hAl49R
  have hLnErr := hLnAl.2.1
  rw [← hBetaEq] at hLnErr
  have hLnErrB := rabs_le.mp hLnErr
  have hBetaGeLog : Real.log (numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ : ℝ) +
      (-(1 / 1000 : ℝ)) ≤ (numerical32 defaultControlConfig.betaInitial.value : ℝ) :=
    rel (sub_eq_add_neg _ _).symm (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hLnErrB.1))
  have hBetaLeLog : (numerical32 defaultControlConfig.betaInitial.value : ℝ) ≤
      Real.log (numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ : ℝ) + (1 / 1000 : ℝ) :=
    rle (sub_le_iff_le_add.mp hLnErrB.2) (add_comm _ _)
  have hExpNegGe : (999 : ℝ) / 1000 ≤ Real.exp (-(1 / 1000 : ℝ)) :=
    rel hRCm.2.1 (Real.add_one_le_exp (-(1 / 1000 : ℝ)))
  have hExpPosLe : Real.exp (1 / 1000 : ℝ) ≤ 1000 / 999 := by
    have hInv := inv_anti₀ hRCm.1 hExpNegGe
    rw [← Real.exp_neg, neg_neg, hRCm.2.2.1] at hInv; exact hInv
  have hExpRealLo : (48 : ℝ) / 1000000 ≤
      Real.exp (numerical32 defaultControlConfig.betaInitial.value : ℝ) := by
    have h1 := Real.exp_le_exp.mpr hBetaGeLog
    rw [Real.exp_add, Real.exp_log hAlPosR] at h1
    exact rtr hRC.2.2.2.2.2.1
      (rtr (rmul hAl49R hExpNegGe (rle_of_lt hRCm.1) (rle_of_lt hAlPosR)) h1)
  have hExpRealHi : Real.exp (numerical32 defaultControlConfig.betaInitial.value : ℝ) ≤
      52 / 1000000 := by
    have h2 := Real.exp_le_exp.mpr hBetaLeLog
    rw [Real.exp_add, Real.exp_log hAlPosR] at h2
    exact rtr h2 (rtr (rmul hAl51R hExpPosLe (rle_of_lt (Real.exp_pos _)) hRCt.2.2.1)
      hRC.2.2.2.2.2.2.1)
  have hExpAbs1 : |Real.exp (numerical32 defaultControlConfig.betaInitial.value : ℝ)| ≤
      (2 : ℝ) ^ (0 : Int) :=
    rel (rabs_of_pos (Real.exp_pos _))
      (rtr hExpRealHi (rle (rle (rc_le.mpr (q_div_le_nat 52 1000000 1)) rc_1)
        (zpow_zero (2 : ℝ)).symm |>
        fun h => rel ((rc_div (52 : ℚ) (1000000 : ℚ)).trans
          (congrArg₂ (· / ·) (Rat.cast_ofNat 52) (Rat.cast_ofNat 1000000))).symm h))
  have hExpUlp : ulp Format.binary32
      (Real.exp (numerical32 defaultControlConfig.betaInitial.value : ℝ)) ≤ 1 / 8388608 :=
    rel (ulp_abs Format.binary32 _).symm
      (rle (ulp_mono Format.binary32 (rabs_nn _) hExpAbs1) ulp_bin32_pow0)
  have hExpErr : |(numerical32 defaultControlConfig.betaInitialAlpha : ℝ) -
      Real.exp (numerical32 defaultControlConfig.betaInitial.value : ℝ)| ≤ 1 / 1000000 :=
    rtr hExp.2.1 (rtr (rmul_l hExpUlp hRCt.1) hRC.2.2.2.2.1)
  have hExpErrB := rabs_le.mp hExpErr
  have hAl47 : (47 : ℚ) / 1000000 ≤ numerical32 defaultControlConfig.betaInitialAlpha :=
    q_div_of_r (rel hRCm.2.2.2.1.symm
      (sub_le_iff_le_add.mpr (rtr hExpRealLo (neg_le_sub_iff_le_add.mp hExpErrB.1))))
  have hAl53 : numerical32 defaultControlConfig.betaInitialAlpha ≤ 53 / 1000000 :=
    q_le_div_of_r (rle (rtr (rle (sub_le_iff_le_add.mp hExpErrB.2) (add_comm _ _))
      (radd hExpRealHi le_rfl)) hRCm.2.2.2.2.1)
  exact ⟨hBetaEq, hBetaLo, hBetaHi, hExp.1,
    qtr (q_div_le_div 1 32768 47 1000000) hAl47, qtr hAl53 (q_div_le_div 53 1000000 1 16384)⟩
private theorem defaultAlpha_bounds :
    defaultControlConfig.betaInitialAlpha.Finite ∧
      (1 : ℚ) / 32768 ≤ numerical32 defaultControlConfig.betaInitialAlpha ∧
      numerical32 defaultControlConfig.betaInitialAlpha ≤ 1 / 16384 :=
  ⟨defaultControl_analytic.2.2.2.1, defaultControl_analytic.2.2.2.2.1,
    defaultControl_analytic.2.2.2.2.2⟩
private theorem defaultMetaDivAlpha_finite :
    (if Binary32.zero.less defaultControlConfig.betaInitialAlpha then
      defaultControlConfig.metaStep.value.div defaultControlConfig.betaInitialAlpha
    else .zero).Finite := by
  split
  · have hA := defaultAlpha_bounds
    have hMW := nw32_pow2_bounds 0x3a83126f (-10) (-9)
    have hMF : defaultControlConfig.metaStep.value.Finite := by
      rw [defaultMetaStep_val_eq]; exact hMW.1
    have hM0 : 0 ≤ numerical32 defaultControlConfig.metaStep.value := by
      rw [defaultMetaStep_val_eq]; exact qtr (le_of_lt (zpow_pos zero_lt_two _)) hMW.2.1
    have hMHi : numerical32 defaultControlConfig.metaStep.value ≤ 1 / 512 :=
      qel (congrArg numerical32 defaultMetaStep_val_eq)
        (qle hMW.2.2 q_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)
    have hAPos : 0 < numerical32 defaultControlConfig.betaInitialAlpha :=
      lt_of_lt_of_le (q_div_pos 1 32768) hA.2.1
    exact binary32_div_finite_of_abs_le _ _ hMF hA.1 (ne_of_gt hAPos)
      (qel (abs_of_nonneg (div_nonneg hM0 (le_of_lt hAPos)))
        (qtr (div_le_div₀ (qtr hM0 hMHi) hMHi (q_div_pos 1 32768) hA.2.1)
          q_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  · exact binary32_zero_finite
private theorem tieWindow_bounds :
    tieWindow.Finite ∧ 0 < numerical32 tieWindow ∧ numerical32 tieWindow ≤ 2 / 1000000 :=
  let h := nw32_div_eq Acorn.Constants.tie1e6Bits 8796093 43
  ⟨h.1, lt_of_lt_of_eq (q_div_pos 8796093 (2 ^ 43)) h.2.symm,
    qel h.2 (q_div_le_div 8796093 (2 ^ 43) 2 1000000)⟩
private theorem defaultEta_bounds :
    defaultControlConfig.eta.Finite ∧
      (9 : ℚ) / 100 ≤ numerical32 defaultControlConfig.eta ∧
      numerical32 defaultControlConfig.eta ≤ 11 / 100 :=
  let h := nw32_div_eq Acorn.Constants.eta01Bits 13421773 27
  ⟨h.1, qle (q_div_le_div 9 100 13421773 (2 ^ 27)) h.2.symm,
    qel h.2 (q_div_le_div 13421773 (2 ^ 27) 11 100)⟩
private theorem horizon100_upper_numerical : numerical32 horizon100Bound.range.upper = 100 :=
  let h := nw32_div_eq 0x42c80000 13107200 17
  h.2.trans (le_antisymm (q_div_le_nat 13107200 (2 ^ 17) 100) (q_nat_le_div 100 13107200 (2 ^ 17)))
private theorem trace1024_upper_numerical : numerical32 trace1024Bound.range.upper = 1024 :=
  let h := nw32_div_eq 0x44800000 8388608 13
  h.2.trans (le_antisymm (q_div_le_nat 8388608 (2 ^ 13) 1024) (q_nat_le_div 1024 8388608 (2 ^ 13)))
private theorem value1024_upper_numerical : numerical32 value1024Bound.range.upper = 1024 :=
  trace1024_upper_numerical
private theorem defaultBetaInit_nonzero :
    numerical32 defaultControlConfig.betaInitial.value ≠ 0 :=
  ne_of_lt (lt_of_le_of_lt defaultControl_analytic.2.2.1 (neg_lt_zero.mpr (q_pos 9)))
private theorem defaultBetaInit_abs_le :
    |numerical32 defaultControlConfig.betaInitial.value| ≤ 32 :=
  abs_le.mpr ⟨qtr (neg_le_neg (q_le_nat 11 32)) defaultControl_analytic.2.1,
    qtr defaultControl_analytic.2.2.1 (qtr (neg_nonpos.mpr (q_nn 9)) (q_nn 32))⟩
def BiasBoundedFeatures (d : Nat) (B : ℚ) (phi : Vector Binary32 (d + 1)) : Prop :=
  (∀ j : Fin d, (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).Finite ∧
    |numerical32 (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)| ≤ B) ∧
  phi.get ⟨d, Nat.lt_succ_self d⟩ = Binary32.one
theorem BiasBoundedFeatures.allFinite {d : Nat} {B : ℚ} {phi : Vector Binary32 (d + 1)}
    (h : BiasBoundedFeatures d B phi) (i : Fin (d + 1)) : (phi.get i).Finite := by
  by_cases hi : i.val < d
  · exact (h.1 ⟨i.val, hi⟩).1
  · have hEq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (Nat.le_antisymm
      (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
    rw [hEq, h.2]; exact binary32_one_finite
theorem BiasBoundedFeatures.abs_le_one {d : Nat} {B : ℚ} {phi : Vector Binary32 (d + 1)}
    (h : BiasBoundedFeatures d B phi) (hB1 : B ≤ 1) (i : Fin (d + 1)) :
    |numerical32 (phi.get i)| ≤ 1 := by
  by_cases hi : i.val < d
  · exact qtr (h.1 ⟨i.val, hi⟩).2 hB1
  · have hEq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (Nat.le_antisymm
      (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
    rw [hEq, h.2, binary32_one_numerical, abs_one]
private theorem list_sum_finRange_succ {d : Nat} (f : Fin (d + 1) → ℚ) :
    ((List.finRange (d + 1)).map f).sum =
      ((List.finRange d).map fun j : Fin d => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).sum +
        f ⟨d, Nat.lt_succ_self d⟩ := by
  rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton]; rfl
private theorem list_sum_le_of_le {α : Type} (f : α → ℚ) (M : ℚ) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ M) → (xs.map f).sum ≤ (xs.length : ℚ) * M
  | [], _ => le_of_eq (zero_mul M).symm
  | x :: rest, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm ((rest.length : ℚ) * M)]
    exact qadd (h x List.mem_cons_self)
      (list_sum_le_of_le f M rest fun y hy => h y (List.mem_cons_of_mem _ hy))
private theorem list_sum_abs_le {α : Type} (f : α → ℚ) (M : ℚ) :
    ∀ (xs : List α), (∀ x ∈ xs, |f x| ≤ M) → |(xs.map f).sum| ≤ (xs.length : ℚ) * M
  | [], _ => qel (abs_zero (α := ℚ)) (le_of_eq (zero_mul M).symm)
  | x :: rest, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm ((rest.length : ℚ) * M)]
    exact qtr (abs_add_le (f x) _)
      (qadd (h x List.mem_cons_self)
        (list_sum_abs_le f M rest fun y hy => h y (List.mem_cons_of_mem _ hy)))
private theorem b32_one_mag0 : (Binary32.one).magnitudeEq 0 = false := rfl
private theorem b32_one_eq_one : b32NumericallyEqual .one .one = true := rfl
private theorem b32_one_not_zero_or_nan :
    (b32IsZero Binary32.one || !decide Binary32.one.Finite) = false := of_decide_eq_true rfl
private theorem firstLoopSlot_initial_zeroDelta (delta vDelta decay : Binary32)
    (hDeltaF : delta.Finite) (hDelta0 : numerical32 delta = 0)
    (hvDeltaF : vDelta.Finite) (hvDelta0 : numerical32 vDelta = 0) (hDecayF : decay.Finite) :
    let res := firstLoopSlot defaultControlConfig delta vDelta decay .one
      (Slot.initial defaultControlConfig)
    numerical32 res.weight.value = 0 ∧ res.beta = defaultControlConfig.betaInitial ∧
    res.alpha = defaultControlConfig.betaInitialAlpha ∧ numerical32 res.z.value = 0 ∧
    numerical32 res.zDelta.value = 0 ∧ numerical32 res.deltaWeight.value = 0 := by
  dsimp only [firstLoopSlot, Slot.initial]
  simp only [b32_one_mag0, b32_one_eq_one, Bool.false_eq_true, ↓reduceIte]
  have hDZ := binary32_mul_zero_right delta .zero hDeltaF binary32_zero_finite
    binary32_zero_numerical
  have hZV := binary32_mul_zero_left .zero vDelta binary32_zero_finite hvDeltaF
    binary32_zero_numerical
  set dw := (delta.mul .zero).sub (Binary32.zero.mul vDelta)
  have hDw := binary32_sub_zero_right _ _ hDZ.1 hZV.1 hZV.2
    (qel (by rw [hDZ.2, abs_zero]) (q_nn 64))
  have hDw0 : numerical32 dw = 0 := hDw.2.trans hDZ.2
  set rawW := Binary32.zero.add dw
  have hRawW := binary32_add_zero_left .zero dw binary32_zero_finite hDw.1
    binary32_zero_numerical (qel (by rw [hDw0, abs_zero]) (q_nn 64))
  have hRawW0 : numerical32 rawW = 0 := hRawW.2.trans hDw0
  have hNextWVal := projSym_zero_eq defaultControlConfig.weightBound rawW hRawW.1 hRawW0
    (by change 0 ≤ numerical32 horizon100Bound.range.upper; rw [horizon100_upper_numerical]
        exact q_nn 100)
  have hNotClip : b32NumericallyEqual
      (Bounded32.projectSymmetric defaultControlConfig.weightBound rawW).value rawW = true := by
    rw [hNextWVal]; dsimp only [b32NumericallyEqual]
    rw [Binary32.finite_not_nan rawW hRawW.1]
    simp only [beq_self_eq_true, Bool.true_or, Bool.not_false, Bool.and_self]
  simp only [hNotClip, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hME := binary32_sub_zero_right delta vDelta hDeltaF hvDeltaF hvDelta0
    (qel (by rw [hDelta0, abs_zero]) (q_nn 64))
  have hSrM := binary32_mul_zero_right _ (delta.sub vDelta)
    defaultMetaDivAlpha_finite hME.1 (hME.2.trans hDelta0)
  have hSrMP := binary32_mul_zero_right _ .zero hSrM.1 binary32_zero_finite binary32_zero_numerical
  have hStepB := binary32_add_zero_right defaultControlConfig.betaInitial.value _
    defaultControlConfig.betaInitial.legal.1 hSrMP.1 hSrMP.2
    (qtr defaultBetaInit_abs_le (q_le_nat 32 64))
  have hStepBEq := binary32_eq_of_numerical_nonzero _ _ hStepB.1
    defaultControlConfig.betaInitial.legal.1 hStepB.2
    (by rw [hStepB.2]; exact defaultBetaInit_nonzero)
  have hNextBeta : Bounded32.project defaultControlConfig.betaRange
      (defaultControlConfig.betaInitial.value.add
        (((if Binary32.zero.less defaultControlConfig.betaInitialAlpha then
            defaultControlConfig.metaStep.value.div defaultControlConfig.betaInitialAlpha
          else .zero).mul (delta.sub vDelta)).mul .zero)) =
      defaultControlConfig.betaInitial :=
    bounded32_eq_of_val ((congrArg defaultControlConfig.betaRange.saturate hStepBEq).trans
      (defaultControlConfig.betaRange.saturate_identity _ defaultControlConfig.betaInitial.legal))
  have hNextAlpha : alphaAfter defaultControlConfig.betaInitial
      defaultControlConfig.betaInitialAlpha defaultControlConfig.betaInitial =
      defaultControlConfig.betaInitialAlpha := by
    dsimp only [alphaAfter]; simp only [↓reduceIte]
  have hZMul := binary32_mul_zero_left .zero decay binary32_zero_finite hDecayF
    binary32_zero_numerical
  have hTrNN : 0 ≤ numerical32 defaultControlConfig.traceBound.range.upper := by
    change 0 ≤ numerical32 trace1024Bound.range.upper; rw [trace1024_upper_numerical]
    exact q_nn 1024
  have hZVal := projSym_zero_eq defaultControlConfig.traceBound _ hZMul.1 hZMul.2 hTrNN
  have hDwVal := projSym_zero_eq defaultControlConfig.traceBound dw hDw.1 hDw0 hTrNN
  exact ⟨(congrArg numerical32 hNextWVal).trans hRawW0, hNextBeta,
    by rw [hNextBeta, hNextAlpha], (congrArg numerical32 hZVal).trans hZMul.2,
    binary32_zero_numerical, (congrArg numerical32 hDwVal).trans hDw0⟩
private theorem b64_mul_nonneg (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hF : (x.mul y).Finite) (hNN : 0 ≤ numerical64 x * numerical64 y) :
    0 ≤ numerical64 (x.mul y) :=
  (Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary64
    (rle ((Rat.cast_nonneg (K := ℝ)).mpr hNN) (Rat.cast_mul _ _)))
    (binary64_mul_roundNearestEven x y hx hy hF).symm)
private theorem b64_add_nonneg (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hF : (x.add y).Finite) (hNN : 0 ≤ numerical64 x + numerical64 y) :
    0 ≤ numerical64 (x.add y) :=
  (Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary64
    (rle ((Rat.cast_nonneg (K := ℝ)).mpr hNN) (Rat.cast_add _ _)))
    (binary64_add_roundNearestEven x y hx hy hF).symm)
private theorem narrow_nonneg (y : Binary64) (hy : y.Finite) (hF : (Conversion.narrow y).Finite)
    (hNN : 0 ≤ numerical64 y) : 0 ≤ numerical32 (Conversion.narrow y) :=
  (Rat.cast_nonneg (K := ℝ)).mp (rle (roundNearestEven_nonneg Format.binary32
    ((Rat.cast_nonneg (K := ℝ)).mpr hNN)) (narrow_roundNearestEven y hy hF).symm)
private theorem list_sum_nonneg_of_nonneg {α : Type} (f : α → ℚ) (h : ∀ x, 0 ≤ f x) :
    ∀ xs : List α, 0 ≤ (xs.map f).sum
  | [] => le_refl 0
  | z :: zs => add_nonneg (h z) (list_sum_nonneg_of_nonneg f h zs)
private theorem foldl_room_rearr (a b s n e : ℚ) :
    (a + b + e) + (s + n * e) = a + (b + s) + (n + 1) * e := by
  rw [add_mul, one_mul, add_comm (n * e) e, ← add_assoc (a + b + e),
    add_right_comm (a + b) e s, add_assoc a b s, add_assoc (a + (b + s)) e, add_comm e (n * e),
    add_comm (n * e) e]
private theorem foldl_add64_nonneg_le {α : Type} (term : α → Binary64)
    (hT : ∀ x, (term x).Finite ∧ 0 ≤ numerical64 (term x)) :
    ∀ (xs : List α) (acc : Binary64), acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc + (xs.map fun i => numerical64 (term i)).sum +
        (xs.length : ℚ) * (1 / 137438953472) ≤ 1 →
      (xs.foldl (fun a idx => a.add (term idx)) acc).Finite ∧
      0 ≤ numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) ∧
      numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) ≤
        numerical64 acc + (xs.map fun i => numerical64 (term i)).sum +
          (xs.length : ℚ) * (1 / 137438953472)
  | [], acc, hF, h0, _ =>
    ⟨hF, h0, le_of_eq (by rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, List.length_nil,
      Nat.cast_zero, zero_mul, add_zero])⟩
  | x :: rest, acc, hF, h0, hRoom => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hRoom ⊢
    have hRestNN := list_sum_nonneg_of_nonneg (fun i => numerical64 (term i))
      (fun z => (hT z).2) rest
    have hErrNN : (0 : ℚ) ≤ (rest.length : ℚ) * (1 / 137438953472) :=
      mul_nonneg (Nat.cast_nonneg _) (q_div_nn 1 137438953472)
    have hx := hT x
    have hSumNN : 0 ≤ numerical64 acc + numerical64 (term x) := add_nonneg h0 hx.2
    have hRearr := foldl_room_rearr (numerical64 acc) (numerical64 (term x))
      (rest.map fun i => numerical64 (term i)).sum (rest.length : ℚ) (1 / 137438953472)
    have hSumLe1 : numerical64 acc + numerical64 (term x) ≤ 1 :=
      qtr (qle (le_add_of_le_of_nonneg (le_add_of_nonneg_right (q_div_nn 1 137438953472))
        (add_nonneg hRestNN hErrNN)) hRearr) hRoom
    have hS := binary64_add_finite_error acc (term x) hF hx.1
      (qel (abs_of_nonneg hSumNN) (qtr hSumLe1 (q_le_nat 1 16777216)))
    have hStepAdd : numerical64 (acc.add (term x)) + (rest.map fun i => numerical64 (term i)).sum +
        (rest.length : ℚ) * (1 / 137438953472) ≤
        numerical64 acc + (numerical64 (term x) + (rest.map fun i => numerical64 (term i)).sum) +
          ((rest.length : ℚ) + 1) * (1 / 137438953472) :=
      qel (add_assoc _ _ _) (qle (qadd_l (q_add_le_of_abs hS.2)) hRearr)
    have hSub := foldl_add64_nonneg_le term hT rest (acc.add (term x)) hS.1
      (b64_add_nonneg acc (term x) hF hx.1 hS.1 hSumNN) (qtr hStepAdd hRoom)
    exact ⟨hSub.1, hSub.2.1, qtr hSub.2.2 hStepAdd⟩
private theorem rateSum_term_bound (al x : Binary32)
    (hAlEq : al = defaultControlConfig.betaInitialAlpha)
    (hxF : x.Finite) (hx1 : |numerical32 x| ≤ 1) :
    let t := (Conversion.widen al).mul ((Conversion.widen x).mul (Conversion.widen x))
    t.Finite ∧ 0 ≤ numerical64 t ∧
      numerical64 t ≤ numerical32 defaultControlConfig.betaInitialAlpha * (numerical32 x) ^ 2 +
        1 / 68719476736 := by
  have hAlphaB := defaultAlpha_bounds
  have hAlNN : 0 ≤ numerical32 defaultControlConfig.betaInitialAlpha :=
    qtr (q_div_nn 1 32768) hAlphaB.2.1
  have hWF := Conversion.widen_finite _ hxF
  have hWN := numerical_widen_exact _ hxF
  have hXSq1 : |numerical32 x| * |numerical32 x| ≤ 1 :=
    qle (qmul hx1 hx1 (qabs_nn _) q0le1) (qmul_one 1)
  let sq64 := (Conversion.widen x).mul (Conversion.widen x)
  have hSq := binary64_mul_finite_error _ _ hWF hWF
    (qel (by rw [hWN, qabs_mul]) (qtr hXSq1 (q_le_nat 1 16777216)))
  have hSqNN := b64_mul_nonneg _ _ hWF hWF hSq.1 (mul_self_nonneg _)
  have hSqLe : numerical64 sq64 ≤ (numerical32 x) ^ 2 + 1 / 137438953472 :=
    q_add_le_of_abs (qel (by rw [hWN, ← sq]) hSq.2)
  have hAlFin : al.Finite := by rw [hAlEq]; exact hAlphaB.1
  have hAlF := Conversion.widen_finite _ hAlFin
  have hAlV : numerical64 (Conversion.widen al) =
      numerical32 defaultControlConfig.betaInitialAlpha :=
    (numerical_widen_exact _ hAlFin).trans (congrArg numerical32 hAlEq)
  have hXSqLe1 : (numerical32 x) ^ 2 ≤ 1 := qel ((sq_abs _).symm.trans (sq _)) hXSq1
  have hSq2 : numerical64 sq64 ≤ 2 :=
    qtr hSqLe (qtr (qadd_l hXSqLe1) q_ln_consts.2.2.2.2.2.2.2.2.1)
  have hProd := binary64_mul_finite_error _ sq64 hAlF hSq.1
    (qel (by rw [hAlV, qabs_mul, qabs_of_nn hAlNN, qabs_of_nn hSqNN])
      (qtr (qmul hAlphaB.2.2 hSq2 hSqNN (q_div_nn 1 16384))
        (qtr (mul_le_of_le_one_left (q_nn 2) (q_div_le_nat 1 16384 1)) (q_le_nat 2 16777216))))
  have hProdNN := b64_mul_nonneg _ sq64 hAlF hSq.1 hProd.1
    (qle (qmul_nn hAlNN hSqNN) (congrArg (· * numerical64 sq64) hAlV.symm))
  have hELe := q_add_le_of_abs (qel (by rw [hAlV]) hProd.2)
  have hM1 := qle (qmul_l hSqLe hAlNN) (mul_add _ _ _)
  have hErrSum : numerical32 defaultControlConfig.betaInitialAlpha * (1 / 137438953472) +
      1 / 137438953472 ≤ 1 / 68719476736 :=
    qel (add_comm _ _) (qtr (qadd_r (qmul_r hAlphaB.2.2 (q_div_nn 1 137438953472)))
      q_consts.2.2.2.2.2.1)
  exact ⟨hProd.1, hProdNN, qtr hELe (qtr (qle (qadd_l hM1) (add_assoc _ _ _)) (qadd_r hErrSum))⟩
private theorem rateSum_small_no_overshoot {d : Nat} {B : ℚ}
    (hd : d ≤ 1024) (_hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hDB : (d : ℚ) * B ^ 2 ≤ 1 / 4)
    (head : RealSwiftTdState defaultControlConfig (d + 1)) (phi : Vector Binary32 (d + 1))
    (hAlpha : ∀ i : Fin (d + 1), (head.slots.get i).alpha = defaultControlConfig.betaInitialAlpha)
    (hPhi : BiasBoundedFeatures d B phi) :
    let tau := (head.rateSumCosted phi).val
    tau.Finite ∧ tau.less .zero = false ∧ defaultControlConfig.eta.less tau = false := by
  have hAlphaB := defaultAlpha_bounds; have hEtaB := defaultEta_bounds
  have hQCt := q_consts.2.2.2.2.2.2
  have hAlNN : 0 ≤ numerical32 defaultControlConfig.betaInitialAlpha :=
    qtr (q_div_nn 1 32768) hAlphaB.2.1
  let term : Fin (d + 1) → Binary64 := fun i =>
    (Conversion.widen (head.slots.get i).alpha).mul
      ((Conversion.widen (phi.get i)).mul (Conversion.widen (phi.get i)))
  have hTermProp : ∀ i : Fin (d + 1), (term i).Finite ∧ 0 ≤ numerical64 (term i) ∧
      numerical64 (term i) ≤
        numerical32 defaultControlConfig.betaInitialAlpha * (numerical32 (phi.get i)) ^ 2 +
          1 / 68719476736 := fun i =>
    rateSum_term_bound _ _ (hAlpha i) (hPhi.allFinite i) (hPhi.abs_le_one hB1 i)
  have hSumLe : ((List.finRange (d + 1)).map fun i => numerical64 (term i)).sum ≤ 1 / 8192 := by
    rw [list_sum_finRange_succ]
    have hLat := list_sum_le_of_le
      (fun j : Fin d => numerical64 (term ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (numerical32 defaultControlConfig.betaInitialAlpha * B ^ 2 + 1 / 68719476736)
      (List.finRange d) (fun j _ => qtr (hTermProp ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).2.2
        (qadd_l (qmul_l (qel ((sq_abs _).symm.trans (sq _))
          (qle (qmul (hPhi.1 j).2 (hPhi.1 j).2 (qabs_nn _) _hB0) (sq B).symm)) hAlNN)))
    rw [List.length_finRange, mul_add, ← mul_assoc,
      mul_comm (d : ℚ) (numerical32 defaultControlConfig.betaInitialAlpha), mul_assoc] at hLat
    have hBias := (hTermProp ⟨d, Nat.lt_succ_self d⟩).2.2
    rw [hPhi.2, binary32_one_numerical, one_pow, qmul_one] at hBias
    exact qtr (qadd (qtr hLat (qadd
      (qtr (qmul_l hDB hAlNN) (qmul_r hAlphaB.2.2 (q_div_nn 1 4)))
      (qmul_r (q_nat_le_of_nat hd) (q_div_nn 1 68719476736))))
      (qtr hBias (qadd_l hAlphaB.2.2))) hQCt.1
  have hErr1 : ((d + 1 : Nat) : ℚ) * (1 / 137438953472) ≤ 1025 * (1 / 137438953472) :=
    qmul_r (q_nat_le_of_nat (Nat.add_le_add_right hd 1)) (q_div_nn 1 137438953472)
  let fold64 := (List.finRange (d + 1)).foldl (fun a idx => a.add (term idx)) (Binary64.ofUInt64 0)
  have hRes64 := foldl_add64_nonneg_le term (fun i => ⟨(hTermProp i).1, (hTermProp i).2.1⟩)
    (List.finRange (d + 1)) (Binary64.ofUInt64 0) binary64_zero_finite
    (le_of_eq binary64_zero_numerical.symm)
    (qel (by rw [binary64_zero_numerical, qzero_add, List.length_finRange])
      (qtr (qadd hSumLe hErr1) hQCt.2.1))
  rw [binary64_zero_numerical, qzero_add, List.length_finRange] at hRes64
  have hTauEq : (head.rateSumCosted phi).val = Conversion.narrow fold64 := by
    simp only [RealSwiftTdState.rateSumCosted, dotReduce32Costed, dotReduce64Costed, term, fold64,
      CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]
  rw [hTauEq]
  have hFoldHi : numerical64 fold64 ≤ 1 / 8192 + 1025 * (1 / 137438953472) :=
    qtr hRes64.2.2 (qadd hSumLe hErr1)
  have hNar := narrow_error_unit fold64 hRes64.1
    (qel (qabs_of_nn hRes64.2.1) (qtr hFoldHi hQCt.2.1))
  have hTauNN := narrow_nonneg fold64 hRes64.1 hNar.1 hRes64.2.1
  have hTauLt : numerical32 (Conversion.narrow fold64) < numerical32 defaultControlConfig.eta :=
    qlt_of_le_lt (qtr (q_add_le_of_abs hNar.2) (qadd_l hFoldHi))
      (qlt_of_lt_le hQCt.2.2.1 hEtaB.2.1)
  refine ⟨hNar.1, ?_, ?_⟩
  · rw [numerical32_less _ .zero hNar.1 binary32_zero_finite, binary32_zero_numerical]
    exact decide_eq_false (not_lt.mpr hTauNN)
  · rw [numerical32_less defaultControlConfig.eta _ hEtaB.1 hNar.1]
    exact decide_eq_false (not_lt.mpr (qle_of_lt hTauLt))
def Step0Inv (d : Nat) (B : ℚ) (a0 : Fin 2)
    (s1 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions) : Prop :=
  numerical32 s1.vOld.value = 0 ∧ numerical32 s1.vDelta.value = 0 ∧
  (∀ i : Fin (d + 1),
    numerical32 ((s1.heads.get (otherFin2 a0)).slots.get i).weight.value = 0 ∧
    numerical32 ((s1.heads.get (otherFin2 a0)).slots.get i).z.value = 0) ∧
  (∀ i : Fin (d + 1), numerical32 ((s1.heads.get a0).slots.get i).weight.value = 0) ∧
  (∀ j : Fin d,
    |numerical32 ((s1.heads.get a0).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).z.value| ≤
      (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B + 1 / 2 ^ 150) ∧
  numerical32 ((s1.heads.get a0).slots.get ⟨d, Nat.lt_succ_self d⟩).z.value =
    numerical32 defaultControlConfig.betaInitialAlpha
private theorem predictAll_zero_of_zero_weights {d : Nat}
    (st : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions)
    (phi : Vector Binary32 (d + 1)) (hPhi : ∀ i : Fin (d + 1), (phi.get i).Finite)
    (hW : ∀ a i, numerical32 ((st.heads.get a).slots.get i).weight.value = 0) (a : Fin 2) :
    ((st.predictAllCosted phi).val.get a).Finite ∧
      numerical32 ((st.predictAllCosted phi).val.get a) = 0 := by
  have hG : (st.predictAllCosted phi).val.get a = (st.heads.get a).predict phi := by
    dsimp only [RealSwiftSarsaState.predictAllCosted, RealSwiftTdState.predict]
    rw [CostedWith.mapVector_val]; exact vec_get_map _ _ a
  rw [hG]; dsimp only [RealSwiftTdState.predict, RealSwiftTdState.predictCosted]
  exact dotReduce32_zero_widen (fun i => ((st.heads.get a).slots.get i).weight.value)
    (fun i => phi.get i) (fun i => ⟨((st.heads.get a).slots.get i).weight.legal.1, hW a i⟩) hPhi
private theorem secondLoopCosted_slot_weight {cfg : RealSwiftTdConfig} {dim : Nat}
    (st : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) (idx : Fin dim) :
    ((st.secondLoopCosted features).val.1.slots.get idx).weight = (st.slots.get idx).weight := by
  dsimp only [RealSwiftTdState.secondLoopCosted]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
  rw [vec_get_mapFinIdx]; dsimp only [secondLoopSlot]; split <;> rfl
private theorem step0_secondLoop_z_bound {B : ℚ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (sl : Slot defaultControlConfig) (x : Binary32)
    (hAlE : sl.alpha = defaultControlConfig.betaInitialAlpha)
    (hZ0 : numerical32 sl.z.value = 0) (hxF : x.Finite) (hxB : |numerical32 x| ≤ B)
    (hOneAl : Binary32.one.mul defaultControlConfig.betaInitialAlpha =
      defaultControlConfig.betaInitialAlpha) :
    |numerical32
        (secondLoopSlot defaultControlConfig false Binary32.one Binary32.one sl x).z.value| ≤
      (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B +
        1 / 2 ^ 150 := by
  have hAlphaB := defaultAlpha_bounds
  have hAlNN : 0 ≤ numerical32 defaultControlConfig.betaInitialAlpha :=
    qtr (q_div_nn 1 32768) hAlphaB.2.1
  have hAB : numerical32 defaultControlConfig.betaInitialAlpha * B ≤ 1 / 16384 :=
    qle (qmul hAlphaB.2.2 hB1 hB0 (q_div_nn 1 16384)) (qmul_one _)
  have hTr1024 : (64 : ℚ) ≤ numerical32 defaultControlConfig.traceBound.range.upper := by
    change 64 ≤ numerical32 trace1024Bound.range.upper; rw [trace1024_upper_numerical]
    exact q_le_nat 64 1024
  dsimp only [secondLoopSlot]
  by_cases hZ : (b32IsZero x || !decide x.Finite) = true
  · rw [ite_eq_left hZ, hZ0, qabs_zero]
    exact qadd_nn (qmul_nn (qmul_nn q_1p_nn hAlNN) hB0) q_inv2_150_nn
  · rw [ite_eq_right hZ]; dsimp only; rw [hAlE, hOneAl]
    have hPA : |numerical32 defaultControlConfig.betaInitialAlpha * numerical32 x| ≤
        numerical32 defaultControlConfig.betaInitialAlpha * B :=
      qel ((qabs_mul _ _).trans (congrArg (· * |numerical32 x|) (qabs_of_nn hAlNN)))
        (qmul_l hxB hAlNN)
    have hZF := binary32_mul_finite_of_abs_le _ _ hAlphaB.1 hxF
      (qtr hPA (qtr hAB (q_div_le_nat 1 16384 64)))
    have hZAbs : |numerical32 (defaultControlConfig.betaInitialAlpha.mul x)| ≤
        (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B +
          1 / 2 ^ 150 := by
      have h1 := q_abs_le_of_sub (binary32_mul_relative _ _ hAlphaB.1 hxF hZF) le_rfl
      rw [← add_assoc, div_eq_mul_inv, mul_comm _ (16777216 : ℚ)⁻¹, ← one_div,
        add_comm _ (1 / 16777216 * _), ← add_one_mul, add_comm (1 / 16777216 : ℚ)] at h1
      rw [mul_assoc (1 + 1 / 16777216) (numerical32 defaultControlConfig.betaInitialAlpha) B]
      exact qtr h1 (qadd_l (qmul_l hPA q_1p_nn))
    have hZLe : |numerical32 (defaultControlConfig.betaInitialAlpha.mul x)| ≤ 64 := by
      have hZA := hZAbs
      rw [mul_assoc (1 + 1 / 16777216) (numerical32 defaultControlConfig.betaInitialAlpha) B] at hZA
      exact qtr (qtr hZA (qtr (qadd (qmul_l hAB q_1p_nn) q_inv2_150_le)
        q_consts.2.2.2.2.2.2.2.2.2.1)) (q_div_le_nat 1 1000 64)
    have hM1 := binary32_mul_one_right _ hZF hZLe
    have hAdd := binary32_add_zero_left sl.z.value _ sl.z.legal.1 hM1.1 hZ0
      (qel (congrArg (fun q : ℚ => |q|) hM1.2) hZLe)
    rw [projectSymmetric_eq_of_abs_le defaultControlConfig.traceBound _ hAdd.1
      (qel (congrArg (fun q : ℚ => |q|) (hAdd.2.trans hM1.2)) (qtr hZLe hTr1024)), hAdd.2, hM1.2]
    exact hZAbs
theorem realSwiftSarsa_step0_holds {d : Nat} {B : ℚ}
    (hd : d ≤ 1024) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hDB : (d : ℚ) * B ^ 2 ≤ 1 / 4)
    (phi0 : Vector Binary32 (d + 1)) (hPhi0 : BiasBoundedFeatures d B phi0)
    (mask : ActionMask binaryProbeInterface.maxActions) (a0 : Fin 2)
    (gamma targetProb behaviorProb : Binary32) :
    Step0Inv d B a0
      ((RealSwiftSarsaState.initial defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions).step
        ⟨phi0, mask, a0, Binary32.zero, gamma, targetProb, behaviorProb⟩).1 := by
  let s0 := RealSwiftSarsaState.initial defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions
  have hAlphaB := defaultAlpha_bounds
  have hInitSlot : ∀ (a : Fin 2) (i : Fin (d + 1)),
      (s0.heads.get a).slots.get i = Slot.initial defaultControlConfig := fun a i => by
    change ((Vector.replicate 2 (RealSwiftTdState.initial defaultControlConfig (d + 1))).get
      a).slots.get i = _; rw [vec_get_replicate]; exact vec_get_replicate _ i
  let vals := (s0.predictAllCosted phi0).val
  have hVals : ∀ a : Fin 2, (vals.get a).Finite ∧ numerical32 (vals.get a) = 0 :=
    predictAll_zero_of_zero_weights s0 phi0 hPhi0.allFinite
      (fun a i => by rw [hInitSlot a i]; exact binary32_zero_numerical)
  have hBoot := maskedExpectedValue_finite_bounded vals mask defaultSarsaConfig.targetEpsilon 0
    (fun a => ⟨(hVals a).1, qel (by rw [(hVals a).2, qabs_zero]) le_rfl⟩)
  let delta := tdError Binary32.zero gamma
    (maskedExpectedValue vals mask defaultSarsaConfig.targetEpsilon) Binary32.zero
  have hDelta := tdError_exact_of_zero_boot_vOld Binary32.zero gamma _ Binary32.zero
    binary32_zero_finite (qel (by rw [binary32_zero_numerical, qabs_zero]) (q_nn 4))
    hBoot.1 (abs_nonpos_iff.mp hBoot.2) binary32_zero_finite binary32_zero_numerical
  have hDelta0 : numerical32 delta = 0 := hDelta.2.trans binary32_zero_numerical
  let decay := (Acorn.Poly.unitInterval.saturate gamma).mul
    (traceCoeff defaultSarsaConfig.traceMode defaultControlConfig.lambda.value
      targetProb behaviorProb)
  have hDecayF : decay.Finite :=
    (mul32_unit_exact _ _ (Acorn.Poly.unitInterval.saturate_contains gamma)
      (traceCoeff_contains _ _ _ _)).1.1
  let credited := s0.heads.map fun head => (head.firstLoopCosted delta .zero decay .one).val
  have hCredSlot : ∀ (a : Fin 2) (i : Fin (d + 1)),
      let sl := (credited.get a).slots.get i
      numerical32 sl.weight.value = 0 ∧ sl.beta = defaultControlConfig.betaInitial ∧
      sl.alpha = defaultControlConfig.betaInitialAlpha ∧ numerical32 sl.z.value = 0 ∧
      numerical32 sl.zDelta.value = 0 ∧ numerical32 sl.deltaWeight.value = 0 := fun a i => by
    have hS : (credited.get a).slots.get i = firstLoopSlot defaultControlConfig delta .zero decay
        .one ((s0.heads.get a).slots.get i) := by
      rw [vec_get_map _ s0.heads a]; dsimp only [RealSwiftTdState.firstLoopCosted]
      simp only [CostedWith.bind_val, CostedWith.pure_val, CostedWith.mapVector_val,
        CostedWith.op_val]; exact vec_get_map _ _ i
    dsimp only; rw [hS, hInitSlot a i]
    exact firstLoopSlot_initial_zeroDelta delta .zero decay hDelta.1 hDelta0
      binary32_zero_finite binary32_zero_numerical hDecayF
  let ha0 : RealSwiftTdState defaultControlConfig (d + 1) := credited.get a0
  have hOver := rateSum_small_no_overshoot hd hB0 hB1 hDB ha0 phi0
    (fun i => (hCredSlot a0 i).2.2.1) hPhi0
  have hTDot :
      (ha0.traceDotCosted phi0).val.Finite ∧ numerical32 (ha0.traceDotCosted phi0).val = 0 :=
    dotReduce32_zero_widen (fun i => (ha0.slots.get i).z.value) (fun i => phi0.get i)
      (fun i => ⟨(ha0.slots.get i).z.legal.1, (hCredSlot a0 i).2.2.2.1⟩) hPhi0.allFinite
  have hVDot :
      (ha0.vDeltaDotCosted phi0).val.Finite ∧ numerical32 (ha0.vDeltaDotCosted phi0).val = 0 :=
    dotReduce32_zero_widen (fun i => (ha0.slots.get i).deltaWeight.value) (fun i => phi0.get i)
      (fun i => ⟨(ha0.slots.get i).deltaWeight.legal.1, (hCredSlot a0 i).2.2.2.2.2⟩) hPhi0.allFinite
  have hValNN : 0 ≤ numerical32 defaultControlConfig.valueBound.range.upper := by
    change 0 ≤ numerical32 value1024Bound.range.upper; rw [value1024_upper_numerical]
    exact q_nn 1024
  have hSatT : defaultControlConfig.valueBound.range.saturate (ha0.traceDotCosted phi0).val =
      (ha0.traceDotCosted phi0).val :=
    defaultControlConfig.valueBound.range.saturate_identity _
      (symmetric32_contains_of_abs_le defaultControlConfig.valueBound _ hTDot.1
        (qel (by rw [hTDot.2, qabs_zero]) hValNN))
  have hOneSubT : Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
      (ha0.traceDotCosted phi0).val) = Binary32.one := by
    rw [hSatT]
    have hSub := binary32_sub_zero_right .one _ binary32_one_finite hTDot.1 hTDot.2
      (by rw [binary32_one_numerical, qabs_one]; exact q_le_nat 1 64)
    exact binary32_eq_of_numerical_nonzero _ .one hSub.1 binary32_one_finite hSub.2
      (by rw [hSub.2, binary32_one_numerical]; exact one_ne_zero)
  have hSecSlot : ∀ i : Fin (d + 1),
      ((ha0.secondLoopCosted phi0).val.1.slots.get i) =
        secondLoopSlot defaultControlConfig false Binary32.one Binary32.one
          (ha0.slots.get i) (phi0.get i) := fun i => by
    dsimp only [RealSwiftTdState.secondLoopCosted]
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    have h1 := decide_eq_true hOver.1; have h2 := hOver.2.1; have h3 := hOver.2.2
    have hO : (!decide (ha0.rateSumCosted phi0).val.Finite ||
        (ha0.rateSumCosted phi0).val.less .zero ||
        defaultControlConfig.eta.less (ha0.rateSumCosted phi0).val) = false := by
      rw [h1, h2, h3]; rfl
    have hSc : (if !decide (ha0.rateSumCosted phi0).val.Finite ||
          (ha0.rateSumCosted phi0).val.less .zero then .zero
        else let d0 := if defaultControlConfig.eta.less (ha0.rateSumCosted phi0).val
            then (ha0.rateSumCosted phi0).val else defaultControlConfig.eta
          Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div d0)) = Binary32.one := by
      rw [h1, h2, h3, ite_eq_right (by decide), ite_eq_right Bool.false_ne_true]
      exact defaultEta_div_self
    rw [hO, hSc, hOneSubT]; exact vec_get_mapFinIdx _ _ i
  have hAlNN : 0 ≤ numerical32 defaultControlConfig.betaInitialAlpha :=
    qtr (q_div_nn 1 32768) hAlphaB.2.1
  have hAlB : |numerical32 defaultControlConfig.betaInitialAlpha| ≤ 64 :=
    qel (qabs_of_nn hAlNN) (qtr hAlphaB.2.2 (q_div_le_nat 1 16384 64))
  have hOneAl : Binary32.one.mul defaultControlConfig.betaInitialAlpha =
      defaultControlConfig.betaInitialAlpha := by
    have hS := binary32_mul_sign_exact .one defaultControlConfig.betaInitialAlpha
      binary32_one_finite hAlphaB.1 (Or.inl binary32_one_numerical) hAlB
    rw [binary32_one_numerical, qone_mul] at hS
    exact binary32_eq_of_numerical_nonzero _ _ hS.1 hAlphaB.1 hS.2
      (by rw [hS.2]; exact ne_of_gt (qlt_of_lt_le (q_div_pos 1 32768) hAlphaB.2.1))
  have hStepEq : (s0.step ⟨phi0, mask, a0, Binary32.zero, gamma, targetProb, behaviorProb⟩).1 =
      { s0 with
        heads := credited.set a0.val (ha0.secondLoopCosted phi0).val.1 a0.isLt
        vOld := Bounded32.projectSymmetric defaultControlConfig.valueBound (vals.get a0)
        vDelta := Bounded32.projectSymmetric defaultControlConfig.valueBound
          (ha0.secondLoopCosted phi0).val.2 } := by
    simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted, sarsaBootstrapCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]; rfl
  change Step0Inv d B a0
    (s0.step ⟨phi0, mask, a0, Binary32.zero, gamma, targetProb, behaviorProb⟩).1
  rw [hStepEq]
  have hGetO := vec_get_set_ne credited (ha0.secondLoopCosted phi0).val.1 a0 (otherFin2 a0)
    (otherFin2_ne a0)
  have hGetA := vec_get_set_self credited (ha0.secondLoopCosted phi0).val.1 a0
  have hTr1024 : (64 : ℚ) ≤ numerical32 defaultControlConfig.traceBound.range.upper := by
    change 64 ≤ numerical32 trace1024Bound.range.upper; rw [trace1024_upper_numerical]
    exact q_le_nat 64 1024
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    exact (congrArg numerical32 (projSym_zero_eq defaultControlConfig.valueBound _
      (hVals a0).1 (hVals a0).2 hValNN)).trans (hVals a0).2
  · dsimp only
    have hS2 : (ha0.secondLoopCosted phi0).val.2 = (ha0.vDeltaDotCosted phi0).val := by
      simp only [RealSwiftTdState.secondLoopCosted, CostedWith.bind_val, CostedWith.op_val]
    rw [hS2]
    exact (congrArg numerical32 (projSym_zero_eq defaultControlConfig.valueBound _
      hVDot.1 hVDot.2 hValNN)).trans hVDot.2
  · intro i; dsimp only; rw [hGetO]
    exact ⟨(hCredSlot (otherFin2 a0) i).1, (hCredSlot (otherFin2 a0) i).2.2.2.1⟩
  · intro i; dsimp only; rw [hGetA]
    change numerical32 ((ha0.secondLoopCosted phi0).val.1.slots.get i).weight.value = 0
    rw [secondLoopCosted_slot_weight ha0 phi0 i]; exact (hCredSlot a0 i).1
  · intro j; let idx : Fin (d + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    dsimp only; rw [hGetA]
    change |numerical32 ((ha0.secondLoopCosted phi0).val.1.slots.get idx).z.value| ≤ _
    rw [hSecSlot idx]
    have hPJ := hPhi0.1 j; have hSl := hCredSlot a0 idx
    exact step0_secondLoop_z_bound hB0 hB1 _ _ hSl.2.2.1 hSl.2.2.2.1 hPJ.1 hPJ.2 hOneAl
  · let idx : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    dsimp only; rw [hGetA]
    change numerical32 ((ha0.secondLoopCosted phi0).val.1.slots.get idx).z.value = _
    rw [hSecSlot idx, hPhi0.2]; have hSl := hCredSlot a0 idx
    dsimp only [secondLoopSlot]; rw [ite_eq_right (by rw [b32_one_not_zero_or_nan]; decide)]
    dsimp only
    have hAlE : (ha0.slots.get idx).alpha = defaultControlConfig.betaInitialAlpha := hSl.2.2.1
    rw [hAlE, hOneAl]
    have hM1 := binary32_mul_one_right defaultControlConfig.betaInitialAlpha hAlphaB.1 hAlB
    have hM2 := binary32_mul_one_right _ hM1.1 (qel (congrArg (fun x : ℚ => |x|) hM1.2) hAlB)
    have hAdd := binary32_add_zero_left (ha0.slots.get idx).z.value _
      (ha0.slots.get idx).z.legal.1 hM2.1 hSl.2.2.2.1
      (qel (congrArg (fun x : ℚ => |x|) (hM2.2.trans hM1.2)) hAlB)
    rw [projectSymmetric_eq_of_abs_le defaultControlConfig.traceBound _ hAdd.1
      (qel (congrArg (fun x : ℚ => |x|) (hAdd.2.trans (hM2.2.trans hM1.2))) (qtr hAlB hTr1024)),
      hAdd.2, hM2.2, hM1.2]
def Step1Inv (d : Nat) (B : ℚ) (a0 : Fin 2) (hit : Bool)
    (s2 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions) : Prop :=
  (∀ i : Fin (d + 1), numerical32 ((s2.heads.get (otherFin2 a0)).slots.get i).weight.value = 0) ∧
  (∀ j : Fin d,
    |numerical32 ((s2.heads.get a0).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value| ≤
      (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B + 1 / 2 ^ 150) ∧
  numerical32 ((s2.heads.get a0).slots.get ⟨d, Nat.lt_succ_self d⟩).weight.value =
    (if hit then (1 : ℚ) else -1) * numerical32 defaultControlConfig.betaInitialAlpha
private theorem firstLoopSlot_weight_of_zeroWeight (delta vDelta decay : Binary32)
    (slot : Slot defaultControlConfig) (hDeltaF : delta.Finite)
    (hDeltaSign : numerical32 delta = 1 ∨ numerical32 delta = -1)
    (hvDeltaF : vDelta.Finite) (hvDelta0 : numerical32 vDelta = 0)
    (hW0 : numerical32 slot.weight.value = 0) (hZLe : |numerical32 slot.z.value| ≤ 1) :
    numerical32 (firstLoopSlot defaultControlConfig delta vDelta decay .one slot).weight.value =
      numerical32 delta * numerical32 slot.z.value := by
  dsimp only [firstLoopSlot]
  simp only [b32_one_mag0, b32_one_eq_one, Bool.false_eq_true, ↓reduceIte]
  have hDZ := binary32_mul_sign_exact delta slot.z.value hDeltaF slot.z.legal.1 hDeltaSign
    (qtr hZLe (q_le_nat 1 64))
  have hZV := binary32_mul_zero_right slot.zDelta.value vDelta slot.zDelta.legal.1 hvDeltaF hvDelta0
  have hProdLe : |numerical32 delta * numerical32 slot.z.value| ≤ 1 :=
    hDeltaSign.elim (fun h => qel (by rw [h, one_mul]) hZLe)
      (fun h => qel (by rw [h, neg_one_mul, abs_neg]) hZLe)
  have hDw := binary32_sub_zero_right _ _ hDZ.1 hZV.1 hZV.2
    (qel (congrArg (fun x : ℚ => |x|) hDZ.2) (qtr hProdLe (q_le_nat 1 64)))
  have hRawW := binary32_add_zero_left slot.weight.value _ slot.weight.legal.1 hDw.1 hW0
    (qel (congrArg (fun x : ℚ => |x|) (hDw.2.trans hDZ.2)) (qtr hProdLe (q_le_nat 1 64)))
  rw [projectSymmetric_eq_of_abs_le defaultControlConfig.weightBound _ hRawW.1
    (by rw [hRawW.2, hDw.2, hDZ.2]; change _ ≤ numerical32 horizon100Bound.range.upper
        rw [horizon100_upper_numerical]; exact qtr hProdLe (q_le_nat 1 100)),
    hRawW.2, hDw.2, hDZ.2]
theorem realSwiftSarsa_step1_holds {d : Nat} {B : ℚ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (a0 : Fin 2) (hit : Bool)
    (s1 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions)
    (hS1 : Step0Inv d B a0 s1)
    (phi1 : Vector Binary32 (d + 1)) (hPhi1 : ∀ i : Fin (d + 1), (phi1.get i).Finite)
    (mask : ActionMask binaryProbeInterface.maxActions) (a1 : Fin 2)
    (gamma targetProb behaviorProb : Binary32) :
    Step1Inv d B a0 hit
      (s1.step ⟨phi1, mask, a1, if hit then Binary32.one else Binary32.one.negate,
        gamma, targetProb, behaviorProb⟩).1 := by
  have hAlphaB := defaultAlpha_bounds
  let r1 : Binary32 := if hit then Binary32.one else Binary32.one.negate
  have hr1F : r1.Finite := by
    cases hit <;> [exact binary32_negOne_finite; exact binary32_one_finite]
  have hr1Val : numerical32 r1 = if hit then (1 : ℚ) else -1 := by
    cases hit <;> [exact binary32_negOne_numerical; exact binary32_one_numerical]
  have hr1Sign : numerical32 r1 = 1 ∨ numerical32 r1 = -1 := by
    rw [hr1Val]; cases hit <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hAllW0 : ∀ (a : Fin 2) (i : Fin (d + 1)),
      numerical32 ((s1.heads.get a).slots.get i).weight.value = 0 := fun a i =>
    (fin2_eq_or_eq_other a0 a).elim (fun h => by subst h; exact hS1.2.2.2.1 i)
      (fun h => by subst h; exact (hS1.2.2.1 i).1)
  let vals := (s1.predictAllCosted phi1).val
  have hVals := predictAll_zero_of_zero_weights s1 phi1 hPhi1 hAllW0
  have hBoot := maskedExpectedValue_finite_bounded vals mask defaultSarsaConfig.targetEpsilon 0
    (fun a => ⟨(hVals a).1, qel (by rw [(hVals a).2, qabs_zero]) le_rfl⟩)
  let delta := tdError r1 gamma
    (maskedExpectedValue vals mask defaultSarsaConfig.targetEpsilon) s1.vOld.value
  have hDelta := tdError_exact_of_zero_boot_vOld r1 gamma _ s1.vOld.value hr1F
    (hr1Sign.elim (fun h => by rw [h, qabs_one]; exact q_le_nat 1 4)
      (fun h => by rw [h, qabs_neg, qabs_one]; exact q_le_nat 1 4))
    hBoot.1 (abs_nonpos_iff.mp hBoot.2) s1.vOld.legal.1 hS1.1
  have hDeltaSign : numerical32 delta = 1 ∨ numerical32 delta = -1 := by
    change numerical32 (tdError r1 gamma _ s1.vOld.value) = 1 ∨ _; rw [hDelta.2]; exact hr1Sign
  let decay := (Acorn.Poly.unitInterval.saturate gamma).mul
    (traceCoeff defaultSarsaConfig.traceMode defaultControlConfig.lambda.value
      targetProb behaviorProb)
  let credited :=
    s1.heads.map fun head => (head.firstLoopCosted delta s1.vDelta.value decay .one).val
  have hStepHeads :
      (s1.step ⟨phi1, mask, a1, r1, gamma, targetProb, behaviorProb⟩).1.heads =
        credited.set a1.val ((credited.get a1).secondLoopCosted phi1).val.1 a1.isLt := by
    simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted, sarsaBootstrapCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]; rfl
  have hHeadW : ∀ (a : Fin 2) (i : Fin (d + 1)),
      (((s1.step ⟨phi1, mask, a1, r1, gamma, targetProb, behaviorProb⟩).1.heads.get a).slots.get
        i).weight = ((credited.get a).slots.get i).weight := fun a i => by
    rw [hStepHeads]
    by_cases ha : a = a1
    · subst ha; rw [vec_get_set_self credited _ a]; exact secondLoopCosted_slot_weight _ phi1 i
    · rw [vec_get_set_ne credited _ a1 a ha]
  have hCredW : ∀ (a : Fin 2) (i : Fin (d + 1)),
      |numerical32 ((s1.heads.get a).slots.get i).z.value| ≤ 1 →
      numerical32 ((credited.get a).slots.get i).weight.value =
        numerical32 r1 * numerical32 ((s1.heads.get a).slots.get i).z.value := fun a i hZLe => by
    have hS : (credited.get a).slots.get i = firstLoopSlot defaultControlConfig delta
        s1.vDelta.value decay .one ((s1.heads.get a).slots.get i) := by
      rw [vec_get_map _ s1.heads a]; dsimp only [RealSwiftTdState.firstLoopCosted]
      simp only [CostedWith.bind_val, CostedWith.pure_val, CostedWith.mapVector_val,
        CostedWith.op_val]; exact vec_get_map _ _ i
    rw [hS, firstLoopSlot_weight_of_zeroWeight delta s1.vDelta.value decay _ hDelta.1 hDeltaSign
      s1.vDelta.legal.1 hS1.2.1 (hAllW0 a i) hZLe, hDelta.2]
  refine ⟨?_, ?_, ?_⟩
  · intro i; rw [hHeadW (otherFin2 a0) i]; have hZ0 := (hS1.2.2.1 i).2
    rw [hCredW (otherFin2 a0) i (qel (by rw [hZ0, qabs_zero]) (q_nn 1)), hZ0, qmul_zero]
  · intro j; let idx : Fin (d + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rw [hHeadW a0 idx]; have hZB := hS1.2.2.2.2.1 j
    have hAB : numerical32 defaultControlConfig.betaInitialAlpha * B ≤ 1 / 16384 :=
      qle (qmul hAlphaB.2.2 hB1 hB0 (q_div_nn 1 16384)) (qmul_one _)
    have hZLe1 : |numerical32 ((s1.heads.get a0).slots.get idx).z.value| ≤ 1 := by
      have hZB' := hZB
      rw [mul_assoc (1 + 1 / 16777216) (numerical32 defaultControlConfig.betaInitialAlpha) B]
        at hZB'
      exact qtr (qtr hZB' (qtr (qadd (qmul_l hAB q_1p_nn) q_inv2_150_le)
        q_consts.2.2.2.2.2.2.2.2.2.1)) (q_div_le_nat 1 1000 1)
    rw [hCredW a0 idx hZLe1, qabs_mul,
      hr1Sign.elim (fun h => (congrArg (fun x : ℚ => |x|) h).trans qabs_one)
        (fun h => (congrArg (fun x : ℚ => |x|) h).trans ((qabs_neg 1).trans qabs_one)), qone_mul]
    exact hZB
  · let idx : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    rw [hHeadW a0 idx]; have hZBias := hS1.2.2.2.2.2
    have hZLe1 : |numerical32 ((s1.heads.get a0).slots.get idx).z.value| ≤ 1 :=
      qel ((congrArg (fun x : ℚ => |x|) hZBias).trans
        (qabs_of_nn (qtr (q_div_nn 1 32768) hAlphaB.2.1)))
        (qtr hAlphaB.2.2 (q_div_le_nat 1 16384 1))
    rw [hCredW a0 idx hZLe1, hZBias, hr1Val]
private theorem step2_lat_alg (n c a b e : ℚ) :
    n * ((c * a * b + e) * b) = c * a * (n * b ^ 2) + n * b * e := by
  rw [add_mul, mul_add, sq]
  exact congrArg₂ (· + ·)
    (by rw [mul_assoc (c * a), mul_comm n, mul_assoc (c * a), mul_comm (b * b) n])
    (by rw [← mul_assoc, mul_right_comm])
theorem realSwiftSarsa_step2_qBounds {d : Nat} {B : ℚ}
    (hd : d ≤ 1024) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hDB : (d : ℚ) * B ^ 2 ≤ 1 / 4)
    (a0 : Fin 2) (hit : Bool)
    (s2 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions)
    (hS2 : Step1Inv d B a0 hit s2)
    (phi2 : Vector Binary32 (d + 1)) (hPhi2 : BiasBoundedFeatures d B phi2) :
    let vals := (s2.predictAllCosted phi2).val
    (vals.get (otherFin2 a0)).Finite ∧ numerical32 (vals.get (otherFin2 a0)) = 0 ∧
    (vals.get a0).Finite ∧ |numerical32 (vals.get a0)| ≤ 1 ∧
    (1 : ℚ) / 65536 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals.get a0) := by
  have hAlphaB := defaultAlpha_bounds
  have hQCt := q_consts.2.2.2.2.2.2.2.2.2; have hLNt := q_ln_consts.2.2.2.2.2.2.2
  let vals := (s2.predictAllCosted phi2).val
  have hValGet : ∀ a : Fin 2, vals.get a = (s2.heads.get a).predict phi2 := fun a => by
    dsimp only [vals, RealSwiftSarsaState.predictAllCosted, RealSwiftTdState.predict]
    rw [CostedWith.mapVector_val]; exact vec_get_map _ _ a
  have hQOther : ((s2.heads.get (otherFin2 a0)).predict phi2).Finite ∧
      numerical32 ((s2.heads.get (otherFin2 a0)).predict phi2) = 0 := by
    dsimp only [RealSwiftTdState.predict, RealSwiftTdState.predictCosted]
    exact dotReduce32_zero_widen (fun i => ((s2.heads.get (otherFin2 a0)).slots.get i).weight.value)
      (fun i => phi2.get i)
      (fun i => ⟨((s2.heads.get (otherFin2 a0)).slots.get i).weight.legal.1, hS2.1 i⟩)
      hPhi2.allFinite
  let wVec := (s2.heads.get a0).slots.map fun sl => sl.weight.value
  have hWGet : ∀ i : Fin (d + 1), wVec.get i = ((s2.heads.get a0).slots.get i).weight.value :=
    fun i => vec_get_map _ _ i
  have hdQ : (d : ℚ) ≤ 1024 := q_nat_le_of_nat hd
  have hd1Q : ((d + 1 : Nat) : ℚ) ≤ 1025 := q_nat_le_of_nat (Nat.add_le_add_right hd 1)
  have hAN : 0 ≤ numerical32 defaultControlConfig.betaInitialAlpha :=
    qtr (q_div_nn 1 32768) hAlphaB.2.1
  have hAB : numerical32 defaultControlConfig.betaInitialAlpha * B ≤ 1 / 16384 :=
    qle (qmul hAlphaB.2.2 hB1 hB0 (q_div_nn 1 16384)) (qmul_one _)
  have hBiasAbs : |(if hit then (1 : ℚ) else -1) *
      numerical32 defaultControlConfig.betaInitialAlpha| ≤ 1 / 16384 := by
    cases hit
    · exact qel (by change |(-1 : ℚ) * _| = _; rw [qneg_one_mul, qabs_neg, qabs_of_nn hAN])
        hAlphaB.2.2
    · exact qel (by change |(1 : ℚ) * _| = _; rw [qone_mul, qabs_of_nn hAN]) hAlphaB.2.2
  have hDot64 := dotProduct64_finite_error wVec phi2 (1 / 1000) 1 (q_div_nn 1 1000) (q_nn 1)
    (fun i => by
      rw [hWGet i]; refine ⟨((s2.heads.get a0).slots.get i).weight.legal.1, ?_⟩
      by_cases hi : i.val < d
      · have hW := hS2.2.1 ⟨i.val, hi⟩
        rw [mul_assoc (1 + 1 / 16777216) (numerical32 defaultControlConfig.betaInitialAlpha) B]
          at hW
        exact qtr hW (qtr (qadd (qmul_l hAB q_1p_nn) q_inv2_150_le) hQCt.1)
      · have hEq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (Nat.le_antisymm
          (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
        rw [hEq, hS2.2.2]; exact qtr hBiasAbs (q_div_le_div 1 16384 1 1000))
    (fun i => ⟨hPhi2.allFinite i, hPhi2.abs_le_one hB1 i⟩)
    (qel (qmul_one _) (q_div_le_nat 1 1000 65536))
    (qtr (qmul_r hd1Q (qadd_nn (qmul_nn (q_div_nn 1 1000) (q_nn 1)) (q_div_nn 1 68719476736)))
      hQCt.2.2.2.2.2.2.2.2.1)
  let latSum := ((List.finRange d).map fun j : Fin d =>
    numerical32 (wVec.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
      numerical32 (phi2.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).sum
  let biasVal := (if hit then (1 : ℚ) else -1) * numerical32 defaultControlConfig.betaInitialAlpha
  have hSumSplit : ((List.finRange (d + 1)).map fun i =>
      numerical32 (wVec.get i) * numerical32 (phi2.get i)).sum = latSum + biasVal := by
    rw [list_sum_finRange_succ, hWGet ⟨d, Nat.lt_succ_self d⟩, hS2.2.2, hPhi2.2,
      binary32_one_numerical, qmul_one]
  have hLatBound : |latSum| ≤ (1 / 3) * numerical32 defaultControlConfig.betaInitialAlpha := by
    have hL := list_sum_abs_le
      (fun j : Fin d => numerical32 (wVec.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
        numerical32 (phi2.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (((1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B +
        1 / 2 ^ 150) * B)
      (List.finRange d) (fun j _ => by
        rw [qabs_mul, hWGet ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
        exact qmul (hS2.2.1 j) (hPhi2.1 j).2 (qabs_nn _)
          (qadd_nn (qmul_nn (qmul_nn q_1p_nn hAN) hB0) q_inv2_150_nn))
    rw [List.length_finRange, step2_lat_alg] at hL
    have h1 := qmul_l hDB (qmul_nn q_1p_nn hAN)
    have hDB1 : (d : ℚ) * B ≤ 1024 := qle (qmul hdQ hB1 hB0 (q_nn 1024)) (qmul_one _)
    have h2 : (d : ℚ) * B * (1 / 2 ^ 150) ≤ 1024 * (1 / 1073741824) :=
      qtr (qmul_r hDB1 q_inv2_150_nn) (qmul_l q_inv2_150_le (q_nn 1024))
    have hGap := qtr hQCt.2.2.2.2.1 (qmul_l hAlphaB.2.1 hQCt.2.2.2.2.2.1)
    rw [sub_mul, le_sub_iff_add_le, add_comm] at hGap
    have hL1 := qtr hL (qadd h1 h2)
    rw [mul_assoc (1 + 1 / 16777216), mul_comm (numerical32 defaultControlConfig.betaInitialAlpha),
      ← mul_assoc] at hL1
    exact qtr hL1 hGap
  have hQA0Eq : vals.get a0 = Conversion.narrow (dotProduct64 wVec phi2) := by
    rw [hValGet a0, RealSwiftTdState.predict_eq_dotProduct32, dotProduct32_def]
  have hDotErr : ((d + 1 : Nat) : ℚ) * (1 / 68719476736) ≤ 1025 * (1 / 68719476736) :=
    qmul_r hd1Q (q_div_nn 1 68719476736)
  have hDot64Abs : |numerical64 (dotProduct64 wVec phi2)| ≤ 1 / 2 := by
    have hErr := hDot64.2.1; rw [hSumSplit] at hErr
    have hSumAbs := qtr (qabs_add latSum biasVal) (qadd hLatBound hBiasAbs)
    exact qtr (q_abs_le_of_sub hErr hSumAbs)
      (qtr (qadd (qadd_l (qmul_l hAlphaB.2.2 (q_div_nn 1 3))) hDotErr) hQCt.2.1)
  have hNar := narrow_error_unit (dotProduct64 wVec phi2) hDot64.1
    (qtr hDot64Abs (q_div_le_nat 1 2 1))
  have hTotalErr : |numerical32 (vals.get a0) - (latSum + biasVal)| ≤ 1 / 1000000 := by
    have hSplit : numerical32 (vals.get a0) - (latSum + biasVal) =
        (numerical32 (Conversion.narrow (dotProduct64 wVec phi2)) -
          numerical64 (dotProduct64 wVec phi2)) +
        (numerical64 (dotProduct64 wVec phi2) - ((List.finRange (d + 1)).map fun i =>
          numerical32 (wVec.get i) * numerical32 (phi2.get i)).sum) := by
      rw [hQA0Eq, hSumSplit, sub_add_sub_cancel]
    exact qel (congrArg (fun x : ℚ => |x|) hSplit) (qtr (qabs_add _ _)
      (qtr (qadd hNar.2 (qtr hDot64.2.1 hDotErr)) hQCt.2.2.1))
  have hQA0Abs : |numerical32 (vals.get a0)| ≤ 1 :=
    qel (congrArg (fun x => |numerical32 x|) hQA0Eq)
      (qtr (q_abs_le_of_sub hNar.2 hDot64Abs) hLNt.2.2.2)
  refine ⟨by rw [hValGet]; exact hQOther.1, by rw [hValGet]; exact hQOther.2,
    by rw [hQA0Eq]; exact hNar.1, hQA0Abs, ?_⟩
  have hTwoThirds : (1 : ℚ) / 65536 ≤
      (2 / 3) * numerical32 defaultControlConfig.betaInitialAlpha - 1 / 1000000 :=
    qtr hQCt.2.2.2.1 (qsub_le_sub_r (qmul_l hAlphaB.2.1 (q_div_nn 2 3)) _)
  cases hit
  · have hE := (qabs_le.mp hTotalErr).2; have hL := (qabs_le.mp hLatBound).2
    dsimp only [biasVal] at hE; rw [ite_eq_right Bool.false_ne_true, qneg_one_mul] at hE
    rw [ite_eq_right Bool.false_ne_true, qneg_one_mul]
    have h2 : numerical32 defaultControlConfig.betaInitialAlpha - latSum - 1 / 1000000 ≤
        -(numerical32 (vals.get a0)) := by
      have hNeg := neg_le_neg (sub_le_iff_le_add.mp hE)
      rw [neg_add, neg_add, neg_neg, add_comm (-latSum), ← sub_eq_add_neg,
        add_comm (-(1 / 1000000 : ℚ)), ← sub_eq_add_neg] at hNeg
      exact hNeg
    have h3 : (2 / 3) * numerical32 defaultControlConfig.betaInitialAlpha ≤
        numerical32 defaultControlConfig.betaInitialAlpha - latSum := by
      rw [← hLNt.1, sub_mul, qone_mul]; exact sub_le_sub_left hL _
    exact qtr hTwoThirds (qtr (qsub_le_sub_r h3 _) h2)
  · have hL := (qabs_le.mp hLatBound).1
    have h1 := q_sub_le_of_abs hTotalErr
    dsimp only [biasVal] at h1; rw [ite_eq_left rfl, qone_mul] at h1
    rw [ite_eq_left rfl, qone_mul]
    have h3 : (2 / 3) * numerical32 defaultControlConfig.betaInitialAlpha ≤
        latSum + numerical32 defaultControlConfig.betaInitialAlpha := by
      rw [← hLNt.1, sub_mul, qone_mul, sub_eq_add_neg, add_comm]
      exact qadd_l hL
    exact qtr hTwoThirds (qtr (qsub_le_sub_r h3 _) h1)
private theorem reservoir_singleton {actions : Nat} (a pick : Fin actions) (rng : Rng.Xoshiro256) :
    (reservoir [a] 0 pick rng).1 = a := by
  simp only [reservoir, reservoirCosted, CostedWith.charge_val, CostedWith.op_val]
  have hEq0 : (rng.nextBelow (Word.Count.ofWord 1)).1.val = 0 :=
    UInt64.toNat.inj (Nat.eq_zero_of_le_zero
      (Nat.lt_succ_iff.mp (rng.nextBelow (Word.Count.ofWord 1)).1.property))
  change (if ((rng.nextBelow (Word.Count.ofWord 1)).1.val == 0) = true then a else pick) = a
  rw [hEq0]; rfl
theorem reservoir_rng_advance {actions : Nat} :
    ∀ (pool : List (Fin actions)) (seen : UInt64) (pick : Fin actions) (rng : Rng.Xoshiro256),
      (reservoir pool seen pick rng).2 = Rng.advance pool.length rng
  | [], _, _, _ => by
    simp only [reservoir, reservoirCosted, CostedWith.op_val, List.length_nil, Rng.advance]
  | a :: rest, seen, pick, rng => by
    simp only [reservoir, reservoirCosted, CostedWith.charge_val, List.length_cons, Rng.advance]
    change (reservoir rest _ _ _).2 = _
    rw [reservoir_rng_advance, Rng.nextBelow_transition]
private theorem pad_rng_advance {maxActions : Word.Count} :
    ∀ (spare : List Nat) (chosen : Fin maxActions.word.toNat × Rng.Xoshiro256),
      (spare.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen).2 =
        Rng.advance spare.length chosen.2
  | [], _ => rfl
  | _ :: rest, chosen =>
    (pad_rng_advance rest _).trans
      (congrArg (Rng.advance rest.length) (Rng.nextBelow_transition chosen.2 maxActions))
private theorem pad_fst_eq {maxActions : Word.Count} :
    ∀ (spare : List Nat) (chosen : Fin maxActions.word.toNat × Rng.Xoshiro256),
      (spare.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen).1 =
        chosen.1
  | [], _ => rfl
  | _ :: rest, _ => pad_fst_eq rest _
theorem selectMaskedAction_rng_advance2
    (values : Vector Binary32 binaryProbeInterface.maxActions.word.toNat)
    (mask : ActionMask binaryProbeInterface.maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).2 = Rng.advance 3 rng := by
  dsimp only [selectMaskedAction, selectMaskedActionCosted]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
    CostedWith.foldl_val]
  let pool : List (Fin binaryProbeInterface.maxActions.word.toNat) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then legalActions mask
    else (maskedCandidatesCosted values (legalActions mask)).val
  have hLegalLe : (legalActions mask).length ≤ 2 := by
    rw [legalActions_def]
    exact le_trans (List.length_filter_le _ _) (le_of_eq (List.length_finRange (n := 2)))
  have hPoolLe : pool.length ≤ 2 := by
    dsimp only [pool]
    by_cases hE : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true
    · simp only [hE, ↓reduceIte]; exact hLegalLe
    · rw [Bool.eq_false_iff.mpr hE]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [maskedCandidatesCosted]
      simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]
      split <;> [exact hLegalLe; exact le_trans (List.length_filter_le _ _) hLegalLe]
  let chosen : Fin binaryProbeInterface.maxActions.word.toNat × Rng.Xoshiro256 :=
    reservoir pool 0 (firstOfLegal (legalActions mask)) rng.nextF64.2
  have hPad := pad_rng_advance (maxActions := binaryProbeInterface.maxActions)
    (List.range (2 - pool.length)) chosen
  change ((List.range (2 - pool.length)).foldl
    (fun drawn _ => (drawn.1, (drawn.2.nextBelow binaryProbeInterface.maxActions).2)) chosen).2 =
    Rng.advance 3 rng
  rw [hPad, List.length_range]; dsimp only [chosen]
  rw [reservoir_rng_advance, Rng.nextF64_transition, ← Rng.advance_add]
  have hStep : Rng.advance (pool.length + (2 - pool.length)) rng.next.2 =
      Rng.advance (1 + (pool.length + (2 - pool.length))) rng :=
    (Rng.advance_add 1 (pool.length + (2 - pool.length)) rng).symm
  rw [hStep, Nat.add_sub_of_le hPoolLe]
private theorem tieWindow_sep (hi lo : Binary32) (hHiF : hi.Finite) (hLoF : lo.Finite)
    (hHiAbs : |numerical32 hi| ≤ 16) (hG : numerical32 lo + 1 / 200000 ≤ numerical32 hi) :
    b32LessOrEqual (hi.sub tieWindow) hi = true ∧
      b32LessOrEqual (hi.sub tieWindow) lo = false := by
  have hTieB := tieWindow_bounds
  have hAbsSub : |numerical32 hi - numerical32 tieWindow| ≤ 17 :=
    qtr (qle (qabs_sub (numerical32 hi) (numerical32 tieWindow))
      (congrArg (_ + ·) (qabs_of_pos hTieB.2.1)))
      (qtr (qadd hHiAbs hTieB.2.2) q_ln_consts.2.2.2.2.2.2.2.2.2.1)
  have hSubF := binary32_sub_finite_of_abs_le hi tieWindow hHiF hTieB.1
    (qtr hAbsSub (q_le_nat 17 64))
  have hSubLeHi : numerical32 (hi.sub tieWindow) ≤ numerical32 hi := by
    have hMono := roundNearestEven_mono Format.binary32
      (sub_le_self (numerical32 hi : ℝ) (rle_of_lt (rc_pos.mpr hTieB.2.1)))
    rw [← binary32_sub_roundNearestEven hi tieWindow hHiF hTieB.1 hSubF,
      roundNearestEven_exact32 hi hHiF] at hMono
    exact rc_le.mp hMono
  have hLoLtSub : numerical32 lo < numerical32 (hi.sub tieWindow) := by
    have hErrLe := qadd (div_le_div_of_nonneg_right hAbsSub (q_nn 16777216)) q_inv2_150_le
    have hTotLt := qlt_of_le_lt (qadd hTieB.2.2 hErrLe)
      q_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSubLo : numerical32 lo <
        numerical32 hi - numerical32 tieWindow -
          (|numerical32 hi - numerical32 tieWindow| / 16777216 + 1 / 2 ^ 150) := by
      rw [sub_sub, lt_sub_iff_add_lt]
      exact qlt_of_lt_le (add_lt_add_right hTotLt (numerical32 lo)) hG
    exact qlt_of_lt_le hSubLo
      (q_sub_le_of_abs (binary32_sub_relative hi tieWindow hHiF hTieB.1 hSubF))
  refine ⟨?_, ?_⟩
  · dsimp only [b32LessOrEqual]
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hHiF,
      numerical32_less hi _ hHiF hSubF, decide_eq_false (not_lt.mpr hSubLeHi)]; rfl
  · dsimp only [b32LessOrEqual]
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hLoF,
      numerical32_less lo _ hLoF hSubF, decide_eq_true hLoLtSub]; rfl
theorem selectMaskedAction_twoArm_sign_picks
    (vals : Vector Binary32 binaryProbeInterface.maxActions.word.toNat)
    (a0 : Fin 2) (hit : Bool) (hOtherF : (vals.get (otherFin2 a0)).Finite)
    (hOther0 : numerical32 (vals.get (otherFin2 a0)) = 0)
    (hA0F : (vals.get a0).Finite) (hA0Abs : |numerical32 (vals.get a0)| ≤ 16)
    (hGap : (1 : ℚ) / 200000 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals.get a0))
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256)
    (hNoExplore : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = false) :
    (selectMaskedAction vals (ActionMask.all binaryProbeInterface.maxActions)
      behaviorEpsilon targetEpsilon rng).1.action = if hit then a0 else otherFin2 a0 := by
  let act0 : Fin binaryProbeInterface.maxActions.word.toNat := ⟨0, Nat.zero_lt_two⟩
  let act1 : Fin binaryProbeInterface.maxActions.word.toNat := ⟨1, Nat.one_lt_two⟩
  have hLegalAll :
      legalActions (ActionMask.all binaryProbeInterface.maxActions) = [act0, act1] := by
    rw [legalActions_def]; rfl
  let win : Fin 2 := if hit then a0 else otherFin2 a0
  have hWinProps : (vals.get win).Finite ∧ (vals.get (otherFin2 win)).Finite ∧
      |numerical32 (vals.get win)| ≤ 16 ∧
      numerical32 (vals.get (otherFin2 win)) + 1 / 200000 ≤ numerical32 (vals.get win) := by
    cases hit
    · dsimp only [win]; rw [ite_eq_right Bool.false_ne_true, otherFin2_other]
      rw [ite_eq_right Bool.false_ne_true, qneg_one_mul] at hGap
      exact ⟨hOtherF, hA0F, qel (by rw [hOther0, qabs_zero]) (q_nn 16),
        qle (add_le_of_le_sub_right (qle (le_neg.mp hGap) (zero_sub _).symm)) hOther0.symm⟩
    · dsimp only [win]; rw [ite_eq_left rfl]
      rw [ite_eq_left rfl, qone_mul] at hGap
      exact ⟨hA0F, hOtherF, hA0Abs, qel (by rw [hOther0, qzero_add]) hGap⟩
  have hCandsEq : (maskedCandidatesCosted vals
      (legalActions (ActionMask.all binaryProbeInterface.maxActions))).val = [win] := by
    rw [hLegalAll]; dsimp only [maskedCandidatesCosted, maskedBestCosted, firstOfLegal]
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val, CostedWith.filter_val,
      List.foldl_cons, List.foldl_nil]
    have hWin01 : win = act0 ∨ win = act1 :=
      match win with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    have hTie := tieWindow_sep (vals.get win) (vals.get (otherFin2 win)) hWinProps.1 hWinProps.2.1
      hWinProps.2.2.1 hWinProps.2.2.2
    rcases hWin01 with hW | hW
    · have hO : otherFin2 win = act1 := by rw [hW]; rfl
      rw [hO] at hTie hWinProps; rw [hW] at hTie hWinProps
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hWinProps.1 hWinProps.1]; exact decide_eq_false (lt_irrefl _)
      have hNLt : (vals.get act0).less (vals.get act1) = false := by
        rw [numerical32_less _ _ hWinProps.1 hWinProps.2.1]
        exact decide_eq_false (not_lt.mpr (qtr (le_add_of_nonneg_right (q_div_nn 1 200000))
          hWinProps.2.2.2))
      simp only [Binary32.finite_not_nan _ hWinProps.1, hSelf, hNLt, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, hTie.1, hTie.2, hW]; rfl
    · have hO : otherFin2 win = act0 := by rw [hW]; rfl
      rw [hO] at hTie hWinProps; rw [hW] at hTie hWinProps
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hWinProps.2.1 hWinProps.2.1]; exact decide_eq_false (lt_irrefl _)
      have hLt : (vals.get act0).less (vals.get act1) = true := by
        rw [numerical32_less _ _ hWinProps.2.1 hWinProps.1]
        exact decide_eq_true (lt_of_lt_of_le
          (lt_add_of_pos_right _ (q_div_pos 1 200000)) hWinProps.2.2.2)
      simp only [Binary32.finite_not_nan _ hWinProps.2.1, hSelf, hLt, Bool.or_self,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
        hTie.1, hTie.2, hW]; rfl
  dsimp only [selectMaskedAction, selectMaskedActionCosted]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
    CostedWith.foldl_val]
  let pool : List (Fin 2) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then
      legalActions (ActionMask.all binaryProbeInterface.maxActions)
    else (maskedCandidatesCosted vals
        (legalActions (ActionMask.all binaryProbeInterface.maxActions))).val
  let chosen : Fin binaryProbeInterface.maxActions.word.toNat × Rng.Xoshiro256 :=
    reservoir pool 0
      (firstOfLegal (legalActions (ActionMask.all binaryProbeInterface.maxActions))) rng.nextF64.2
  have hPad := pad_fst_eq (maxActions := binaryProbeInterface.maxActions)
    (List.range (binaryProbeInterface.maxActions.word.toNat - pool.length)) chosen
  change ((List.range (binaryProbeInterface.maxActions.word.toNat - pool.length)).foldl
    (fun drawn _ => (drawn.1, (drawn.2.nextBelow binaryProbeInterface.maxActions).2)) chosen).1 =
    win
  rw [hPad]
  have hPoolEq : pool = [win] := by
    dsimp only [pool]; rw [hNoExplore]; simp only [Bool.false_eq_true, ↓reduceIte, hCandsEq]
  change (reservoir pool 0 _ _).1 = win; rw [hPoolEq]; exact reservoir_singleton _ _ _
def wireFactoryPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64) :
    PolyAgent w.iface where
  Memory := AgentState w
  initial := factory.init w seed
  act m p :=
    let out := factory.step w m p
    (if p.available.allowed[out.1]'out.1.isLt = true then out.1 else p.available.firstLegal, out.2)
  legal _ p := by dsimp only; split <;> [assumption; exact p.available.firstLegal_allowed]
theorem wireFactoryPolyAgent_act_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (m : AgentState w) (p : PolyPercept w.iface) :
    (wireFactoryPolyAgent factory w seed).act m p = factory.step w m p := by
  have hL : p.available.allowed[(factory.step w m p).1]'(factory.step w m p).1.isLt = true :=
    hLegal m p
  dsimp only [wireFactoryPolyAgent]; simp only [hL, ↓reduceIte]
structure BlendedMaskedControlSeam {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) where
  seedToRng : UInt64 → Rng.Xoshiro256
  rngProj : AgentState binaryProbeWireInterface → Rng.Xoshiro256
  valProj : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
    Vector Binary32 binaryProbeInterface.maxActions.word.toNat
  epsProj : AgentState binaryProbeWireInterface → Bounded32 Acorn.Poly.unitInterval
  targetEps : Bounded32 Acorn.Poly.unitInterval
  init_rng : ∀ seed, rngProj (factory.init binaryProbeWireInterface seed) = seedToRng seed
  step_legal : ∀ m p, PolyAction.Legal p.available (factory.step binaryProbeWireInterface m p).1
  step_select : ∀ m p,
    let sel := selectMaskedAction (valProj m p) p.available (epsProj m) targetEps (rngProj m)
    (factory.step binaryProbeWireInterface m p).1 = sel.1.action ∧
    rngProj (factory.step binaryProbeWireInterface m p).2 = sel.2
  probe2_separated : ∀ (seed : UInt64) (hit : Bool),
    let m0 := factory.init binaryProbeWireInterface seed
    let step0 := factory.step binaryProbeWireInterface m0 (binaryProbePercept Binary32.zero)
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := factory.step binaryProbeWireInterface step0.2 p1
    let vals2 := valProj step1.2 (binaryProbePercept Binary32.zero)
    (vals2.get (otherFin2 step0.1)).Finite ∧ numerical32 (vals2.get (otherFin2 step0.1)) = 0 ∧
    (vals2.get step0.1).Finite ∧ |numerical32 (vals2.get step0.1)| ≤ 16 ∧
    (1 : ℚ) / 200000 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals2.get step0.1) ∧
    numerical32 (epsProj step1.2).value ≤ numerical32 defaultSarsaConfig.initialEpsilon.value
def defaultInitialEpsilon32 : Binary32 := ⟨Acorn.Constants.optionEpsilonBits⟩
theorem defaultSarsaConfig_initialEpsilon_eq :
    defaultSarsaConfig.initialEpsilon.value = defaultInitialEpsilon32 := of_decide_eq_true rfl
def seedExploresAt2 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  (Rng.advance 6 (seedToRng seed)).nextF64.1.less (Conversion.widen defaultInitialEpsilon32)
private theorem b64_less_false_of_widen_le (x : Binary64) (e1 e2 : Binary32)
    (hx : x.Finite) (he1 : e1.Finite) (he2 : e2.Finite) (hLe : numerical32 e1 ≤ numerical32 e2)
    (hFalse : x.less (Conversion.widen e2) = false) : x.less (Conversion.widen e1) = false := by
  have hw1 := Conversion.widen_finite e1 he1; have hw2 := Conversion.widen_finite e2 he2
  rw [numerical64_less x _ hx hw2, numerical_widen_exact e2 he2, decide_eq_false_iff_not,
    not_lt] at hFalse
  rw [numerical64_less x _ hx hw1, numerical_widen_exact e1 he1]
  exact decide_eq_false (not_lt.mpr (qtr hLe hFalse))
private theorem nextF64_finite (rng : Rng.Xoshiro256) : rng.nextF64.1.Finite :=
  fraction_finite (Rng.Fraction53.ofWord rng.next.1)
private theorem fin2_eq_of_ne_both {a b c : Fin 2} (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) :
    a.val = c.val :=
  match a, b, c with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, _ => (h1 rfl).elim | ⟨1, _⟩, ⟨1, _⟩, _ => (h1 rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => (h2 rfl).elim | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (h2 rfl).elim
theorem BlendedMaskedControlSeam.joint_solves_of_not_explores
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (seed : UInt64)
    (hNoExp : seedExploresAt2 seam.seedToRng seed = false) (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    (π.invFun (PolyKernel.actionAt w (wireFactoryPolyAgent factory binaryProbeWireInterface seed)
      (0, false) 2)).val = target.val := by
  let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
  let agent : PolyAgent binaryProbeInterface :=
    wireFactoryPolyAgent factory binaryProbeWireInterface seed
  have hActEq := wireFactoryPolyAgent_act_eq factory binaryProbeWireInterface seed seam.step_legal
  have hMask := permuteActionMask_all π
  have hPerRW : ∀ st : ℕ × Bool, w.percept st =
      if st.1 = 1 then binaryProbePercept (if st.2 then Binary32.one else Binary32.one.negate)
      else binaryProbePercept Binary32.zero := fun st => by
    change permutePolyPercept π (relabelPolyPercept σ ((binaryProbeWorld target).percept st)) = _
    rw [relabelPolyPercept_binaryProbe]; dsimp only [binaryProbeWorld]
    split
    · cases st.2 <;> dsimp only [permutePolyPercept, binaryProbePercept] <;> rw [hMask]
    · dsimp only [permutePolyPercept, binaryProbePercept]; rw [hMask]
  let m0 : agent.Memory := factory.init binaryProbeWireInterface seed
  let p0 := binaryProbePercept Binary32.zero
  let step0 := factory.step binaryProbeWireInterface m0 p0
  let hit : Bool := decide ((π.invFun step0.1).val = target.val)
  let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := factory.step binaryProbeWireInterface step0.2 p1
  let p2 := binaryProbePercept Binary32.zero
  have hp0 : PolyKernel.perceptAt w agent (0, false) 0 = p0 := by
    change w.percept (0, false) = _; rw [hPerRW]; rfl
  have ha0 : PolyKernel.actionAt w agent (0, false) 0 = step0.1 :=
    (congrArg (fun p => (agent.act m0 p).1) hp0).trans (congrArg Prod.fst (hActEq m0 p0))
  have hm1 : PolyKernel.memoryAt w agent (0, false) 1 = step0.2 :=
    (congrArg (fun p => (agent.act m0 p).2) hp0).trans (congrArg Prod.snd (hActEq m0 p0))
  have hp1 : PolyKernel.perceptAt w agent (0, false) 1 = p1 := by
    change w.percept (if (0 : ℕ) = 0 then
      (1, decide ((π.invFun (PolyKernel.actionAt w agent (0, false) 0)).val = target.val))
      else (1, false)) = _
    rw [ha0]; simp only [↓reduceIte, hPerRW]; rfl
  have hm2 : PolyKernel.memoryAt w agent (0, false) 2 = step1.2 :=
    (congrArg₂ (fun m p => (agent.act m p).2) hm1 hp1).trans (congrArg Prod.snd (hActEq step0.2 p1))
  have hp2 : PolyKernel.perceptAt w agent (0, false) 2 = p2 := by
    change w.percept (PolyKernel.stateAt w agent (0, false) 2) = _
    rw [hPerRW (PolyKernel.stateAt w agent (0, false) 2),
      binaryProbeWorld_state_fst target π σ agent 2]; rfl
  have hRng2 : seam.rngProj step1.2 = Rng.advance 6 (seam.seedToRng seed) := by
    rw [(seam.step_select step0.2 p1).2, selectMaskedAction_rng_advance2,
      (seam.step_select m0 p0).2, selectMaskedAction_rng_advance2, seam.init_rng seed,
      ← Rng.advance_add]
  have hSep := seam.probe2_separated seed hit
  have hNoExp2 : (seam.rngProj step1.2).nextF64.1.less
      (Conversion.widen (seam.epsProj step1.2).value) = false := by
    rw [hRng2]
    exact b64_less_false_of_widen_le _ (seam.epsProj step1.2).value
      defaultSarsaConfig.initialEpsilon.value (nextF64_finite _)
      (seam.epsProj step1.2).legal.1 defaultSarsaConfig.initialEpsilon.legal.1 hSep.2.2.2.2.2
      (by rw [defaultSarsaConfig_initialEpsilon_eq]; exact hNoExp)
  have ha2 : PolyKernel.actionAt w agent (0, false) 2 =
      if hit then step0.1 else otherFin2 step0.1 :=
    ((congrArg₂ (fun m p => (agent.act m p).1) hm2 hp2).trans
      (congrArg Prod.fst (hActEq step1.2 p2))).trans
      ((seam.step_select step1.2 p2).1.trans
        (selectMaskedAction_twoArm_sign_picks (seam.valProj step1.2 p2) step0.1 hit
          hSep.1 hSep.2.1 hSep.2.2.1 hSep.2.2.2.1 hSep.2.2.2.2.1
          (seam.epsProj step1.2) seam.targetEps (seam.rngProj step1.2) hNoExp2))
  change (π.invFun (PolyKernel.actionAt w agent (0, false) 2)).val = target.val; rw [ha2]
  by_cases hHit : hit = true
  · simp only [hHit, ↓reduceIte]; exact of_decide_eq_true hHit
  · have hHitF := Bool.eq_false_iff.mpr hHit
    rw [hHitF]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact fin2_eq_of_ne_both
      (fun hv => otherFin2_ne step0.1 ((π.right_inv (otherFin2 step0.1)).symm.trans
        ((congrArg π.toFun (Fin.ext hv)).trans (π.right_inv step0.1))))
      (of_decide_eq_false hHitF)
end AcornVerif.V2.AgentV2Frame2
