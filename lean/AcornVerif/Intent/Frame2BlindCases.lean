module

public import AcornVerif.Intent.Frame2Consequences

@[expose] public section

namespace AcornVerif.Intent.Frame2.Cases

open LeanIntent AcornVerif.Intent.Frame2

def oneHalf : Rat := ⟨1, 2, by decide, by decide⟩
def oneThird : Rat := ⟨1, 3, by decide, by decide⟩
def oneQuarter : Rat := ⟨1, 4, by decide, by decide⟩
def oneEighth : Rat := ⟨1, 8, by decide, by decide⟩
def threeQuarters : Rat := ⟨3, 4, by decide, by decide⟩
def oneTenth : Rat := ⟨1, 10, by decide, by decide⟩

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_le_of_sum_le {α : Type} (l : List α) (f g h : α → Rat)
    (hle : ∀ x ∈ l, f x ≤ g x + h x) :
    (l.map f).sum ≤ (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil =>
    change (0 : Rat) ≤ (0 : Rat) + (0 : Rat)
    rw [Rat.add_zero]
    exact Rat.le_refl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hstep := rat_add_le_add (hle a (.head _)) (ih fun x hx => hle x (.tail _ hx))
    have hrearr : (g a + h a) + ((t.map g).sum + (t.map h).sum) =
        (g a + (t.map g).sum) + (h a + (t.map h).sum) := by
      rw [Rat.add_assoc, ← Rat.add_assoc (h a), Rat.add_comm (h a) (t.map g).sum,
        Rat.add_assoc (t.map g).sum, ← Rat.add_assoc]
    exact hrearr ▸ hstep

private theorem rat_sum_eq_of_pointwise {α : Type} (l : List α) (f g : α → Rat)
    (heq : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [heq a (.head _), ih fun x hx => heq x (.tail _ hx)]

private theorem rat_sum_zero {α : Type} (l : List α) :
    (l.map fun (_ : α) => (0 : Rat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, Rat.zero_add]

private theorem failProb_zero_of_all_false {Seed : Type} (d : SeedDist Seed)
    (P : Seed → Prop) (h : ∀ s ∈ d.support, ¬ P s) : d.failProb P = 0 := by
  unfold SeedDist.failProb
  rw [rat_sum_eq_of_pointwise d.support _ (fun _ => (0 : Rat)) (fun s hs => by simp [h s hs])]
  exact rat_sum_zero d.support

private theorem expect_zero_of_all_zero {Seed : Type} (d : SeedDist Seed)
    (f : Seed → Rat) (h : ∀ s ∈ d.support, f s = 0) : d.expect f = 0 := by
  unfold SeedDist.expect
  rw [rat_sum_eq_of_pointwise d.support _ (fun _ => (0 : Rat)) (fun s hs => by
    rw [h s hs, Rat.mul_zero])]
  exact rat_sum_zero d.support

private theorem expect_const {Seed : Type} (d : SeedDist Seed) (c : Rat) :
    d.expect (fun _ => c) = c := by
  unfold SeedDist.expect
  have hmul : ∀ l : List Seed, (l.map fun s => d.weight s * c).sum = (l.map d.weight).sum * c := by
    intro l
    induction l with
    | nil => simp [Rat.zero_mul]
    | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, Rat.add_mul]
  rw [hmul d.support, d.sumOne, Rat.one_mul]

private theorem failProb_sum_ge_one {Seed : Type} (d : SeedDist Seed)
    (P Q : Seed → Prop) (hor : ∀ s ∈ d.support, P s ∨ Q s) :
    (1 : Rat) ≤ d.failProb P + d.failProb Q := by
  rw [← d.sumOne]
  refine rat_le_of_sum_le d.support d.weight _ _ fun s hs => ?_
  have hw := d.nonneg s hs
  rcases hor s hs with hp | hq
  · simp only [hp, ↓reduceIte]
    by_cases hq' : Q s
    · simp only [hq', ↓reduceIte]
      have := (Rat.add_le_add_left (c := d.weight s)).mpr hw
      rwa [Rat.add_zero] at this
    · simp only [hq', ↓reduceIte, Rat.add_zero]
      exact Rat.le_refl
  · simp only [hq, ↓reduceIte]
    by_cases hp' : P s
    · simp only [hp', ↓reduceIte]
      have := (Rat.add_le_add_left (c := d.weight s)).mpr hw
      rwa [Rat.add_zero] at this
    · simp only [hp', ↓reduceIte, Rat.zero_add]
      exact Rat.le_refl

private theorem expect_sum_ge_one {Seed : Type} (d : SeedDist Seed)
    (f g : Seed → Rat) (hf : ∀ s ∈ d.support, 0 ≤ f s) (hg : ∀ s ∈ d.support, 0 ≤ g s)
    (h1 : ∀ s ∈ d.support, 1 ≤ f s ∨ 1 ≤ g s) :
    (1 : Rat) ≤ d.expect f + d.expect g := by
  rw [← d.sumOne]
  refine rat_le_of_sum_le d.support d.weight _ _ fun s hs => ?_
  have hw := d.nonneg s hs
  have hwf : 0 ≤ d.weight s * f s := Rat.mul_nonneg hw (hf s hs)
  have hwg : 0 ≤ d.weight s * g s := Rat.mul_nonneg hw (hg s hs)
  rcases h1 s hs with hfs | hgs
  · have hm : d.weight s ≤ d.weight s * f s := by
      have := Rat.mul_le_mul_of_nonneg_left hfs hw
      rwa [Rat.mul_one] at this
    have hadd := (Rat.add_le_add_left (c := d.weight s * f s)).mpr hwg
    rw [Rat.add_zero] at hadd
    exact Rat.le_trans hm hadd
  · have hm : d.weight s ≤ d.weight s * g s := by
      have := Rat.mul_le_mul_of_nonneg_left hgs hw
      rwa [Rat.mul_one] at this
    have hadd := (Rat.add_le_add_right (c := d.weight s * g s)).mpr hwf
    rw [Rat.zero_add] at hadd
    exact Rat.le_trans hm hadd

private theorem not_both_le_of_sum_ge_one {x y b : Rat}
    (hsum : 1 ≤ x + y) (hb : b + b < 1) : ¬ (x ≤ b ∧ y ≤ b) := by
  rintro ⟨hx, hy⟩
  exact (Rat.not_lt.mpr (Rat.le_trans hsum (rat_add_le_add hx hy))) hb

private theorem probe_world_eq {I : Interface} (P : World I → Prop) {W₁ W₂ : World I}
    (h : W₁ = W₂) : P W₁ → P W₂ := fun hp => h ▸ hp

private theorem bij_bool_not (π : Bijection Bool) (b : Bool) :
    π.toFun (!b) = !(π.toFun b) := by
  have hne : π.toFun false ≠ π.toFun true := fun h => by
    have := congrArg π.invFun h
    rw [π.leftInv, π.leftInv] at this
    exact Bool.noConfusion this
  cases b <;> cases hf : π.toFun false <;> cases ht : π.toFun true <;>
    simp [hf, ht] at hne ⊢

private theorem bij_bool_inv_not (π : Bijection Bool) (b : Bool) :
    π.invFun (!b) = !(π.invFun b) :=
  bij_bool_not π.symm b

private theorem bij_eq_iff {α : Type} (b : Bijection α) (x y : α) :
    b.toFun x = b.toFun y ↔ x = y :=
  ⟨fun h => by have := congrArg b.invFun h; rwa [b.leftInv, b.leftInv] at this,
   fun h => congrArg b.toFun h⟩

private theorem bij_beq {α : Type} [BEq α] [LawfulBEq α] (b : Bijection α) (x y : α) :
    (b.toFun x == b.toFun y) = (x == y) := by
  cases h : (x == y) with
  | true =>
    have hxy := eq_of_beq h
    subst hxy
    simp
  | false =>
    cases h2 : (b.toFun x == b.toFun y) with
    | false => rfl
    | true =>
      have hxy := (bij_eq_iff b x y).mp (eq_of_beq h2)
      subst hxy
      simp at h

private theorem list_nodup_length_le {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (.head _)
    have hsplit : ∃ l₂' : List α, l₂'.length + 1 = l₂.length ∧ ∀ x ∈ l₂, x ≠ a → x ∈ l₂' := by
      clear ih hnd hsub
      induction l₂ with
      | nil => exact nomatch ha
      | cons b r ihr =>
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact ⟨r, rfl, fun x hx hne => (List.mem_cons.mp hx).resolve_left hne⟩
        · obtain ⟨r', hlen, hr'⟩ := ihr hmem
          refine ⟨b :: r', by simp [hlen], fun x hx hne => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact .head _
          · exact .tail _ (hr' x hxr hne)
    obtain ⟨l₂', hlen, hmem'⟩ := hsplit
    have hle := ih hnd.2 fun x hx =>
      hmem' x (hsub x (.tail _ hx)) (fun hxa => hnd.1 (hxa ▸ hx))
    simp only [List.length_cons]
    omega

private theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hnd.1 (hinj b a hfb ▸ hb)

def allBytesLe1 : List (List UInt8) :=
  [] :: (List.range 256).map fun n => [UInt8.ofNat n]

private theorem mem_allBytesLe1 {l : List UInt8} (hl : l.length ≤ 1) : l ∈ allBytesLe1 := by
  cases l with
  | nil => exact .head _
  | cons b rest =>
    cases rest with
    | nil =>
      refine .tail _ (List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.toBitVec.isLt, ?_⟩)
      rw [UInt8.ofNat_toNat]
    | cons _ _ =>
      simp only [List.length_cons] at hl
      omega

theorem no_one_byte_codec_nat (c : MemoryCodec Nat) (hb : c.maxBytes ≤ 1) : False := by
  have hinj : ∀ m n, c.encode m = c.encode n → m = n := fun m n h => by
    have h1 := c.roundtrip m []
    have h2 := c.roundtrip n []
    rw [h] at h1
    exact congrArg Prod.fst (Option.some.inj (h1.symm.trans h2))
  let mapped := (List.range 258).map c.encode
  have hnd : mapped.Nodup := list_nodup_map hinj List.nodup_range
  have hsub : ∀ x ∈ mapped, x ∈ allBytesLe1 := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact mem_allBytesLe1 (Nat.le_trans (c.bounded n) hb)
  have hle := list_nodup_length_le hnd hsub
  have hall : allBytesLe1.length = 257 := by simp [allBytesLe1]
  rw [hall] at hle
  simp only [mapped, List.length_map, List.length_range] at hle
  omega

private theorem memoryAt_succ {I : Interface} (W : World I) (A : Agent I)
    (s₀ : W.State) (t : Nat) :
    memoryAt W A s₀ (t + 1) = (A.act (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))).2 := rfl

private theorem actionAt_eq {I : Interface} (W : World I) (A : Agent I)
    (s₀ : W.State) (t : Nat) :
    actionAt W A s₀ t = (A.act (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))).1 := rfl

private theorem freezeWindowAt_act_lt {I : Interface} (tf wlen : Nat) (rival : Agent I)
    (postPol : rival.Memory → Nat → (Fin wlen → Option (Percept I)) → Percept I → I.Act)
    (postLeg : ∀ m later win curr, I.legal curr.available (postPol m later win curr))
    (st : Nat × rival.Memory × (Fin wlen → Option (Percept I))) (p : Percept I)
    (h : st.1 < tf) :
    (freezeWindowAt tf wlen rival postPol postLeg).act st p =
      ((rival.act st.2.1 p).1, (st.1 + 1, (rival.act st.2.1 p).2, st.2.2)) := by
  unfold freezeWindowAt
  dsimp only
  split
  · rfl
  · contradiction

private theorem freezeWindowAt_act_ge {I : Interface} (tf wlen : Nat) (rival : Agent I)
    (postPol : rival.Memory → Nat → (Fin wlen → Option (Percept I)) → Percept I → I.Act)
    (postLeg : ∀ m later win curr, I.legal curr.available (postPol m later win curr))
    (st : Nat × rival.Memory × (Fin wlen → Option (Percept I))) (p : Percept I)
    (h : ¬ st.1 < tf) :
    (freezeWindowAt tf wlen rival postPol postLeg).act st p =
      (postPol st.2.1 (st.1 - tf) st.2.2 p,
        (st.1 + 1, st.2.1, fun i =>
          match i.val with
          | 0 => some p
          | k + 1 => if hk : k < wlen then st.2.2 ⟨k, hk⟩ else none)) := by
  unfold freezeWindowAt
  dsimp only
  split
  · contradiction
  · rfl

private theorem freezeWindowAt_cnt {I : Interface} (W : World I) (s₀ : W.State)
    (tf wlen : Nat) (rival : Agent I)
    (postPol : rival.Memory → Nat → (Fin wlen → Option (Percept I)) → Percept I → I.Act)
    (postLeg : ∀ m later win curr, I.legal curr.available (postPol m later win curr)) (t : Nat) :
    (memoryAt W (freezeWindowAt tf wlen rival postPol postLeg) s₀ t).1 = t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [memoryAt_succ]
    by_cases h : (memoryAt W (freezeWindowAt tf wlen rival postPol postLeg) s₀ k).1 < tf
    · rw [freezeWindowAt_act_lt tf wlen rival postPol postLeg _ _ h, ih]
    · rw [freezeWindowAt_act_ge tf wlen rival postPol postLeg _ _ h, ih]

private theorem freezeWindowAt_frozen_mem {I : Interface} (W : World I) (s₀ : W.State)
    (tf wlen : Nat) (rival : Agent I)
    (postPol : rival.Memory → Nat → (Fin wlen → Option (Percept I)) → Percept I → I.Act)
    (postLeg : ∀ m later win curr, I.legal curr.available (postPol m later win curr))
    (t : Nat) (ht : tf ≤ t) :
    (memoryAt W (freezeWindowAt tf wlen rival postPol postLeg) s₀ t).2.1 =
    (memoryAt W (freezeWindowAt tf wlen rival postPol postLeg) s₀ tf).2.1 := by
  induction t with
  | zero =>
    have : tf = 0 := Nat.eq_zero_of_le_zero ht
    subst this; rfl
  | succ k ih =>
    by_cases hk : tf ≤ k
    · rw [memoryAt_succ]
      have hc := freezeWindowAt_cnt W s₀ tf wlen rival postPol postLeg k
      have hge : ¬ (memoryAt W (freezeWindowAt tf wlen rival postPol postLeg) s₀ k).1 < tf := by omega
      rw [freezeWindowAt_act_ge tf wlen rival postPol postLeg _ _ hge]
      exact ih hk
    · have hkeq : k + 1 = tf := by omega
      rw [hkeq]

private theorem isExternallyFrozen_mono {I : Interface} {env : ResourceEnvelope}
    {cutoff fw₁ fw₂ : Nat} {A : Agent I} (hfw : fw₁ ≤ fw₂)
    (h : IsExternallyFrozen env cutoff fw₁ A) :
    IsExternallyFrozen env cutoff fw₂ A := by
  obtain ⟨rival, hW, t, ht, wlen, hwlen, postPol, postLeg, hEq⟩ := h
  exact ⟨rival, hW, t, ht, wlen, Nat.le_trans hwlen hfw, postPol, postLeg, hEq⟩

private theorem mono_rival_same_action_at {I : Interface}
    (W₁ W₂ : World I) (s₁ : W₁.State) (s₂ : W₂.State)
    (tEval cutoff : Nat) (env : ResourceEnvelope) (R : Agent I)
    (hcut : cutoff + 1 < tEval)
    (hR : ExperienceFree R ∨ Reactive R ∨ IsExternallyFrozen env cutoff 1 R)
    (hpre : ∀ k, k < cutoff → W₁.percept (stateAt W₁ R s₁ k) = W₂.percept (stateAt W₂ R s₂ k))
    (htail1 : W₁.percept (stateAt W₁ R s₁ (tEval - 1)) = W₂.percept (stateAt W₂ R s₂ (tEval - 1)))
    (htail0 : W₁.percept (stateAt W₁ R s₁ tEval) = W₂.percept (stateAt W₂ R s₂ tEval)) :
    actionAt W₁ R s₁ tEval = actionAt W₂ R s₂ tEval := by
  rcases hR with hEF | hRe | hFr
  · obtain ⟨adv, hadv⟩ := hEF
    have hmem : ∀ t, memoryAt W₁ R s₁ t = memoryAt W₂ R s₂ t := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih =>
        rw [memoryAt_succ, memoryAt_succ, hadv, hadv, ih]
    rw [actionAt_eq, actionAt_eq, hmem tEval, htail0]
  · obtain ⟨pol, hpol⟩ := hRe
    rw [actionAt_eq, actionAt_eq, hpol, hpol, htail0]
  · obtain ⟨rival, _, tf, htf, wlen, hwlen, postPol, postLeg, rfl⟩ := hFr
    have hmemPre : ∀ t, t ≤ tf →
        memoryAt W₁ (freezeWindowAt tf wlen rival postPol postLeg) s₁ t =
        memoryAt W₂ (freezeWindowAt tf wlen rival postPol postLeg) s₂ t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ k ih =>
        have hk : k < cutoff := by omega
        rw [memoryAt_succ, memoryAt_succ, hpre k hk, ih (Nat.le_of_succ_le ht)]
    have hwin : (memoryAt W₁ (freezeWindowAt tf wlen rival postPol postLeg) s₁ tEval).2.2 =
        (memoryAt W₂ (freezeWindowAt tf wlen rival postPol postLeg) s₂ tEval).2.2 := by
      funext idx
      have hi0 : idx.val = 0 := by omega
      have htpred : tEval = (tEval - 1) + 1 := by omega
      have hc1 := freezeWindowAt_cnt W₁ s₁ tf wlen rival postPol postLeg (tEval - 1)
      have hc2 := freezeWindowAt_cnt W₂ s₂ tf wlen rival postPol postLeg (tEval - 1)
      have hge1 : ¬ (memoryAt W₁ (freezeWindowAt tf wlen rival postPol postLeg) s₁ (tEval - 1)).1 < tf := by omega
      have hge2 : ¬ (memoryAt W₂ (freezeWindowAt tf wlen rival postPol postLeg) s₂ (tEval - 1)).1 < tf := by omega
      rw [htpred, memoryAt_succ, memoryAt_succ]
      rw [freezeWindowAt_act_ge tf wlen rival postPol postLeg _ _ hge1,
        freezeWindowAt_act_ge tf wlen rival postPol postLeg _ _ hge2]
      dsimp only
      rw [hi0, htail1]
    have hgeE : tf ≤ tEval := by omega
    have hm21 : (memoryAt W₁ (freezeWindowAt tf wlen rival postPol postLeg) s₁ tEval).2.1 =
        (memoryAt W₂ (freezeWindowAt tf wlen rival postPol postLeg) s₂ tEval).2.1 := by
      rw [freezeWindowAt_frozen_mem W₁ s₁ tf wlen rival postPol postLeg tEval hgeE,
        freezeWindowAt_frozen_mem W₂ s₂ tf wlen rival postPol postLeg tEval hgeE,
        hmemPre tf (Nat.le_refl tf)]
    have hc1 := freezeWindowAt_cnt W₁ s₁ tf wlen rival postPol postLeg tEval
    have hc2 := freezeWindowAt_cnt W₂ s₂ tf wlen rival postPol postLeg tEval
    have hge1 : ¬ (memoryAt W₁ (freezeWindowAt tf wlen rival postPol postLeg) s₁ tEval).1 < tf := by omega
    have hge2 : ¬ (memoryAt W₂ (freezeWindowAt tf wlen rival postPol postLeg) s₂ tEval).1 < tf := by omega
    rw [actionAt_eq, actionAt_eq]
    rw [freezeWindowAt_act_ge tf wlen rival postPol postLeg _ _ hge1,
      freezeWindowAt_act_ge tf wlen rival postPol postLeg _ _ hge2]
    dsimp only
    rw [hc1, hc2, hm21, hwin, htail0]

private theorem actionAt_eq_response {I : Interface} (W : World I) (A : Agent I)
    (s₀ : W.State) (t : Nat) :
    actionAt W A s₀ t = response A (fun k => W.percept (stateAt W A s₀ k)) t := by
  have hm : ∀ k, memoryAt W A s₀ k = driven A (fun j => W.percept (stateAt W A s₀ j)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      change (A.act (memoryAt W A s₀ j) (W.percept (stateAt W A s₀ j))).2 =
        (A.act (driven A (fun n => W.percept (stateAt W A s₀ n)) j)
          (W.percept (stateAt W A s₀ j))).2
      rw [ih]
  unfold actionAt response
  rw [hm t]

private theorem rewardOnly_same_action_at {I : Interface} {family : WorldClass I}
    (i₁ i₂ : family.Index) (tEval : Nat) (R : Agent I)
    (hRw : RunsAsRewardOnly family R)
    (hnonObs : ∀ k, k ≤ tEval →
      ((family.world i₁).percept (stateAt (family.world i₁) R (family.start i₁) k)).reward =
        ((family.world i₂).percept (stateAt (family.world i₂) R (family.start i₂) k)).reward ∧
      ((family.world i₁).percept (stateAt (family.world i₁) R (family.start i₁) k)).available =
        ((family.world i₂).percept (stateAt (family.world i₂) R (family.start i₂) k)).available ∧
      ((family.world i₁).percept (stateAt (family.world i₁) R (family.start i₁) k)).signals =
        ((family.world i₂).percept (stateAt (family.world i₂) R (family.start i₂) k)).signals) :
    actionAt (family.world i₁) R (family.start i₁) tEval =
      actionAt (family.world i₂) R (family.start i₂) tEval := by
  obtain ⟨shadow, hSh, hEq⟩ := hRw
  have ha1 : actionAt (family.world i₁) R (family.start i₁) tEval =
      actionAt (family.world i₁) shadow (family.start i₁) tEval := congrArg Prod.snd (hEq i₁ tEval)
  have ha2 : actionAt (family.world i₂) R (family.start i₂) tEval =
      actionAt (family.world i₂) shadow (family.start i₂) tEval := congrArg Prod.snd (hEq i₂ tEval)
  rw [ha1, ha2, actionAt_eq_response, actionAt_eq_response]
  refine hSh _ _ tEval fun k hk => ?_
  have hs1 : stateAt (family.world i₁) R (family.start i₁) k =
      stateAt (family.world i₁) shadow (family.start i₁) k := congrArg Prod.fst (hEq i₁ k)
  have hs2 : stateAt (family.world i₂) R (family.start i₂) k =
      stateAt (family.world i₂) shadow (family.start i₂) k := congrArg Prod.fst (hEq i₂ k)
  rw [← hs1, ← hs2]
  exact hnonObs k hk

structure NonemptyMask (Act : Type) where
  allow : Act → Bool
  nonempty : ∃ a, allow a = true

def NonemptyMask.permute {Act : Type} (π : Bijection Act) (m : NonemptyMask Act) :
    NonemptyMask Act where
  allow a := m.allow (π.invFun a)
  nonempty := let ⟨a, ha⟩ := m.nonempty; ⟨π.toFun a, by rw [π.leftInv]; exact ha⟩

def singletonMask {Act : Type} [BEq Act] [LawfulBEq Act] (a : Act) : NonemptyMask Act where
  allow x := x == a
  nonempty := ⟨a, by simp⟩

def allMask {Act : Type} (a₀ : Act) : NonemptyMask Act where
  allow _ := true
  nonempty := ⟨a₀, rfl⟩

def pickFrom {Act : Type} (default : Act) : List Act → (Act → Bool) → Act
  | [], _ => default
  | a :: rest, f => if f a then a else pickFrom default rest f

private theorem pickFrom_mem {Act : Type} (default : Act) (l : List Act) (f : Act → Bool)
    (h : ∃ a ∈ l, f a = true) : f (pickFrom default l f) = true := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := h; exact nomatch hm
  | cons a rest ih =>
    unfold pickFrom
    cases hfa : f a with
    | true => simpa using hfa
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      obtain ⟨x, hx, hfx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [hfa] at hfx; exact Bool.noConfusion hfx
      · exact ⟨x, hxr, hfx⟩

private theorem pickFrom_singleton {Act : Type} [BEq Act] [LawfulBEq Act]
    (default : Act) (l : List Act) (a : Act) (ha : a ∈ l) :
    pickFrom default l (fun x => x == a) = a := by
  induction l with
  | nil => exact nomatch ha
  | cons b rest ih =>
    unfold pickFrom
    dsimp only
    split
    · rename_i hba; exact eq_of_beq hba
    · rename_i hba
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact absurd (beq_self_eq_true a) hba
      · exact ih hmem

private theorem pickFrom_two_other {Act : Type} [BEq Act] [LawfulBEq Act]
    (default : Act) (l : List Act) (a b : Act) (hab : a ≠ b) (hb : b ∈ l)
    (f : Act → Bool) (hf : ∀ x, f x = true → x = a ∨ x = b) (hfb : f b = true) :
    pickFrom default l (fun x => f x && (x != a)) = b := by
  induction l with
  | nil => exact nomatch hb
  | cons x rest ih =>
    unfold pickFrom
    dsimp only
    split
    · rename_i hfx
      simp only [Bool.and_eq_true, bne_iff_ne] at hfx
      rcases hf x hfx.1 with rfl | rfl
      · exact absurd rfl hfx.2
      · rfl
    · rename_i hfx
      rcases List.mem_cons.mp hb with rfl | hmem
      · have hne : (b != a) = true := bne_iff_ne.mpr (Ne.symm hab)
        exact absurd (by simp [hfb, hne]) hfx
      · exact ih hmem

def boolUniformDist : SeedDist Bool where
  support := [false, true]
  nodup := List.Pairwise.cons (by simp) (List.Pairwise.cons (by simp) .nil)
  weight _ := oneHalf
  nonneg _ _ := by decide
  sumOne := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    rw [Rat.add_def]
    decide

def fin5UniformDist : SeedDist (Fin 5) where
  support := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  nodup := by decide
  weight _ := oneFifth
  nonneg _ _ := by decide
  sumOne := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    rw [Rat.add_def, Rat.add_def, Rat.add_def, Rat.add_def]
    decide

def fin8UniformDist : SeedDist (Fin 8) where
  support := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  nodup := by decide
  weight _ := oneEighth
  nonneg _ _ := by decide
  sumOne := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    rw [Rat.add_def, Rat.add_def, Rat.add_def, Rat.add_def, Rat.add_def, Rat.add_def, Rat.add_def]
    decide

def unitRat (n : Nat) : Rat :=
  ⟨1, n + 1, Nat.succ_ne_zero n, Nat.coprime_one_left (n + 1)⟩

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h1' := (Rat.le_iff a b).mp h1
  have h2' := (Rat.lt_iff b c).mp h2
  rw [Rat.lt_iff]
  have hbd : (0 : Int) < b.den := by have := Nat.pos_of_ne_zero b.den_nz; omega
  have hcd : (0 : Int) < c.den := by have := Nat.pos_of_ne_zero c.den_nz; omega
  have had : (0 : Int) < a.den := by have := Nat.pos_of_ne_zero a.den_nz; omega
  have hstep1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt hcd)
  have hstep2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right h2' had
  have hmul : a.num * c.den * b.den < c.num * a.den * b.den := by
    have heq1 : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
    have heq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    have heq3 : c.num * a.den * b.den = c.num * b.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    rw [heq1, heq3]
    exact Int.lt_of_le_of_lt hstep1 (heq2 ▸ hstep2)
  exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hbd)

private theorem rat_sum_replicate_const {α : Type} (l : List α) (c : Rat) :
    (l.map fun (_ : α) => c).sum = (l.length : Rat) * c := by
  induction l with
  | nil =>
    change (0 : Rat) = (0 : Rat) * c
    rw [Rat.zero_mul]
  | cons _ t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have hnat : ((t.length + 1 : Nat) : Rat) = (1 : Rat) + (t.length : Rat) := by
      rw [Rat.add_def, ← Rat.normalize_self ((t.length + 1 : Nat) : Rat)]
      have h1 : ((t.length + 1 : Nat) : Rat).den ≠ 0 := by simp only [Rat.den_natCast]; decide
      have h2 : (1 : Rat).den * (t.length : Rat).den ≠ 0 := by
        simp only [Rat.one_den, Rat.den_natCast]; decide
      rw [Rat.normalize_eq_iff h1 h2]
      simp only [Rat.num_natCast, Rat.den_natCast, Rat.one_num, Rat.one_den]
      omega
    rw [hnat, Rat.add_mul, Rat.one_mul]

private theorem nat_mul_unitRat (n : Nat) :
    ((n + 1 : Nat) : Rat) * unitRat n = 1 := by
  rw [Rat.mul_def, ← Rat.normalize_self (1 : Rat)]
  have hden : ((n + 1 : Nat) : Rat).den * (unitRat n).den ≠ 0 := by
    simp only [Rat.den_natCast, unitRat]; omega
  have h1 : (1 : Rat).den ≠ 0 := by decide
  rw [Rat.normalize_eq_iff hden h1]
  simp only [Rat.num_natCast, Rat.den_natCast, Rat.one_num, Rat.one_den, unitRat]
  omega

def finSuccUniformDist (n : Nat) : SeedDist (Fin (n + 1)) where
  support := List.finRange (n + 1)
  nodup := List.nodup_finRange (n + 1)
  weight _ := unitRat n
  nonneg _ _ := by
    rw [Rat.le_iff]
    simp [unitRat]
  sumOne := by
    rw [rat_sum_replicate_const, List.length_finRange, nat_mul_unitRat]

private theorem unitRat_le_of_pos (δ : Rat) (hpos : 0 < δ) : unitRat δ.den ≤ δ := by
  have hnum : 1 ≤ δ.num := by
    have hlt := (Rat.lt_iff 0 δ).mp hpos
    simp only [Rat.zero_num, Rat.zero_den, Int.zero_mul] at hlt
    omega
  rw [Rat.le_iff]
  simp only [unitRat, Int.one_mul]
  have h1 : (δ.den : Int) ≤ (δ.den + 1 : Nat) := by omega
  have h2 : ((δ.den + 1 : Nat) : Int) ≤ δ.num * ((δ.den + 1 : Nat) : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hnum (by omega : (0 : Int) ≤ (δ.den + 1 : Nat))
    simpa [Int.one_mul] using this
  exact Int.le_trans h1 h2

private theorem failProb_finSucc_zero_only (n : Nat) (P : Fin (n + 1) → Prop)
    (h : ∀ s : Fin (n + 1), s.val ≠ 0 → ¬ P s) :
    (finSuccUniformDist n).failProb P ≤ unitRat n := by
  unfold SeedDist.failProb finSuccUniformDist
  dsimp only
  rw [List.finRange_succ, List.map_cons, List.sum_cons]
  have hzero : (((List.finRange n).map Fin.succ).map
      fun s => @ite _ (P s) (Classical.propDecidable _) (unitRat n) 0).sum = 0 := by
    rw [rat_sum_eq_of_pointwise _ _ (fun _ => (0 : Rat)) fun s hs => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
      have hne : (Fin.succ k).val ≠ 0 := Nat.succ_ne_zero k.val
      simp [h (Fin.succ k) hne]]
    exact rat_sum_zero _
  rw [hzero, Rat.add_zero]
  by_cases hp0 : P 0
  · simp only [hp0, ↓reduceIte]
    exact Rat.le_refl
  · simp only [hp0, ↓reduceIte]
    rw [Rat.le_iff]
    simp [unitRat]

abbrev makeNonemptyMaskIface (Obs Reward Signal ObsRelabel : Type) (Act : Type)
    (idRelabel : ObsRelabel) (invRelabel : ObsRelabel → ObsRelabel)
    (relabelObs : ObsRelabel → Obs → Obs) (relabelSignal : ObsRelabel → Signal → Signal)
    (relabelObsId : ∀ o, relabelObs idRelabel o = o)
    (relabelObsLeft : ∀ σ o, relabelObs (invRelabel σ) (relabelObs σ o) = o)
    (relabelObsRight : ∀ σ o, relabelObs σ (relabelObs (invRelabel σ) o) = o)
    (relabelSignalId : ∀ s, relabelSignal idRelabel s = s)
    (relabelSignalLeft : ∀ σ s, relabelSignal (invRelabel σ) (relabelSignal σ s) = s)
    (relabelSignalRight : ∀ σ s, relabelSignal σ (relabelSignal (invRelabel σ) s) = s) :
    Interface where
  Obs := Obs
  Mask := NonemptyMask Act
  Act := Act
  Reward := Reward
  Signal := Signal
  legal m a := m.allow a = true
  permuteMask := NonemptyMask.permute
  permuteMaskId _ := rfl
  permuteMaskLegal _ _ _ := Iff.rfl
  ObsRelabel := ObsRelabel
  idRelabel := idRelabel
  invRelabel := invRelabel
  relabelObs := relabelObs
  relabelSignal := relabelSignal
  relabelObsId := relabelObsId
  relabelObsLeft := relabelObsLeft
  relabelObsRight := relabelObsRight
  relabelSignalId := relabelSignalId
  relabelSignalLeft := relabelSignalLeft
  relabelSignalRight := relabelSignalRight

abbrev echoIface : Interface :=
  makeNonemptyMaskIface (Fin 3) Nat Unit (Bijection (Fin 3)) Bool
    (Bijection.id (Fin 3)) Bijection.symm (fun σ o => σ.toFun o) (fun _ _ => ())
    (fun _ => rfl) (fun σ o => σ.leftInv o) (fun σ o => σ.rightInv o)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def pickBool (m : NonemptyMask Bool) : Bool :=
  pickFrom false [false, true] m.allow

theorem pickBool_legal (m : NonemptyMask Bool) : m.allow (pickBool m) = true := by
  apply pickFrom_mem
  obtain ⟨a, ha⟩ := m.nonempty
  refine ⟨a, ?_, ha⟩
  cases a <;> simp

private theorem permute_singletonMask_allow {Act : Type} [BEq Act] [LawfulBEq Act]
    (π : Bijection Act) (a x : Act) :
    (NonemptyMask.permute π (singletonMask a)).allow x = (x == π.toFun a) := by
  simp only [NonemptyMask.permute, singletonMask]
  cases h : (x == π.toFun a) with
  | true =>
    have hx := eq_of_beq h
    subst hx
    rw [π.leftInv]
    simp
  | false =>
    cases h2 : (π.invFun x == a) with
    | false => rfl
    | true =>
      have := congrArg π.toFun (eq_of_beq h2)
      rw [π.rightInv] at this
      subst this
      simp at h

private theorem pickBool_permute_singleton (π : Bijection Bool) (a : Bool) :
    pickBool (NonemptyMask.permute π (singletonMask a)) = π.toFun a := by
  unfold pickBool
  have hfun : (NonemptyMask.permute π (singletonMask a)).allow = fun x => x == π.toFun a := by
    funext x
    exact permute_singletonMask_allow π a x
  rw [hfun]
  apply pickFrom_singleton
  cases π.toFun a <;> simp

private theorem natWorld_stateAt {I : Interface} (pf : Nat → Percept I)
    (A : Agent I) (t : Nat) :
    stateAt ({ State := Nat, percept := pf, step := fun s _ => s + 1 } : World I) A 0 t = t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    unfold stateAt run closedLoopStep
    change stateAt ({ State := Nat, percept := pf, step := fun s _ => s + 1 } : World I) A 0 k + 1 = k + 1
    rw [ih]

abbrev echoWorld (aInit key : Bool) : World echoIface where
  State := Nat
  percept s :=
    if s = 0 then ⟨⟨0, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s = 3 then ⟨if key then ⟨0, by decide⟩ else ⟨2, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s = 6 then ⟨⟨1, by decide⟩, allMask false, 0, ()⟩
    else ⟨⟨1, by decide⟩, singletonMask aInit, 0, ()⟩
  step s _ := s + 1

abbrev echoClass : WorldClass echoIface where
  Index := Bool × Bool
  world i := echoWorld i.1 i.2
  start _ := 0

def echoTarget (i : Bool × Bool) : Bool :=
  if i.2 then i.1 else !i.1

def echoGoal (i : echoClass.Index) (tr : Nat → (echoClass.world i).State × Bool) : Prop :=
  (tr 6).2 = echoTarget i

private theorem echo_goalWellFormed (h : Nat) (hh : 6 ≤ h) :
    GoalWellFormed echoClass h echoGoal := by
  refine ⟨fun i tr₁ tr₂ heq hg => ?_, fun first second hw _ tr hg => ?_⟩
  · unfold echoGoal at hg ⊢
    rw [← heq 6 hh]
    exact hg
  · have hEq : first = second := by
      rcases first with ⟨a1, k1⟩
      rcases second with ⟨a2, k2⟩
      have ha : a1 = a2 := by
        have hP2 := probe_world_eq
          (fun (W : World echoIface) => ∃ s : W.State, (W.percept s).obs = ⟨0, by decide⟩ ∧
            (W.percept s).available.allow a1 = true)
          hw ⟨0, rfl, by simp [singletonMask]⟩
        obtain ⟨s, hobs, hall⟩ := hP2
        dsimp only [echoWorld] at hobs hall
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte, singletonMask] at hall; exact eq_of_beq hall
        · simp only [hs0, ↓reduceIte] at hobs hall
          by_cases hs3 : s = 3
          · simp only [hs3, ↓reduceIte, singletonMask] at hall; exact eq_of_beq hall
          · simp only [hs3, ↓reduceIte] at hobs
            split at hobs <;> exact Nat.noConfusion (congrArg Fin.val hobs)
      have hk : k1 = k2 := by
        have hno2 : ∀ (a : Bool), ¬ ∃ s : (echoWorld a true).State,
            ((echoWorld a true).percept s).obs = ⟨2, by decide⟩ := by
          intro a ⟨s, hs⟩
          dsimp only [echoWorld] at hs
          split at hs
          · exact Nat.noConfusion (congrArg Fin.val hs)
          · split at hs
            · exact Nat.noConfusion (congrArg Fin.val hs)
            · split at hs <;> simp at hs
        cases k1 <;> cases k2
        · rfl
        · exact False.elim (hno2 a2 (probe_world_eq
            (fun (W : World echoIface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩) hw ⟨3, rfl⟩))
        · exact False.elim (hno2 a1 (probe_world_eq
            (fun (W : World echoIface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩) hw.symm ⟨3, rfl⟩))
        · rfl
      subst ha; subst hk; rfl
    subst hEq
    exact hg

def echoAct (flipAt6 : Bool) (m : Fin 7 × Fin 3 × Bool × Bool) (p : Percept echoIface) :
    Bool × (Fin 7 × Fin 3 × Bool × Bool) :=
  let step := m.1.val
  let oRef := m.2.1
  let uRef := m.2.2.1
  let matched := m.2.2.2
  let a :=
    if step = 6 then
      let base := if matched then uRef else !uRef
      let want := if flipAt6 then !base else base
      if p.available.allow want then want else pickBool p.available
    else pickBool p.available
  let nextStep : Fin 7 := if h : step + 1 < 7 then ⟨step + 1, h⟩ else ⟨6, by decide⟩
  let nextMem : Fin 7 × Fin 3 × Bool × Bool :=
    if step = 0 then (nextStep, p.obs, a, false)
    else if step = 3 then (nextStep, oRef, uRef, p.obs == oRef)
    else (nextStep, oRef, uRef, matched)
  (a, nextMem)

def echoAgent (flipAt6 : Bool) : Agent echoIface where
  Memory := Fin 7 × Fin 3 × Bool × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, false, false)
  act := echoAct flipAt6
  legal m p := by
    by_cases h6 : m.1.val = 6
    · show p.available.allow (echoAct flipAt6 m p).1 = true
      unfold echoAct
      simp only [h6, ↓reduceIte]
      by_cases ha : p.available.allow (if flipAt6 then !(if m.2.2.2 then m.2.2.1 else !m.2.2.1)
          else (if m.2.2.2 then m.2.2.1 else !m.2.2.1)) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool_legal p.available
    · show p.available.allow (echoAct flipAt6 m p).1 = true
      unfold echoAct
      simp only [h6, ↓reduceIte]
      exact pickBool_legal p.available

def constEchoAgent (b : Bool) : Agent echoIface where
  Memory := Unit
  initial := ()
  act _ p := (if p.available.allow b then b else pickBool p.available, ())
  legal _ p := by
    dsimp only [echoIface, makeNonemptyMaskIface]
    split
    · rename_i h; exact h
    · exact pickBool_legal p.available

def echoMemToNat (m : Fin 7 × Fin 3 × Bool × Bool) : Nat :=
  m.1.val * 12 + m.2.1.val * 4 + (if m.2.2.1 then 2 else 0) + (if m.2.2.2 then 1 else 0)

def echoMemOfNat (n : Nat) : Option (Fin 7 × Fin 3 × Bool × Bool) :=
  if h : n < 84 then
    let s := n / 12
    let r := n % 12
    let o := r / 4
    let r2 := r % 4
    some (⟨s, by omega⟩, ⟨o, by omega⟩, r2 / 2 == 1, r2 % 2 == 1)
  else none

private theorem echoMemToNat_lt (m : Fin 7 × Fin 3 × Bool × Bool) : echoMemToNat m < 84 := by
  rcases m with ⟨s, o, u, b⟩
  revert s o u b
  decide

private theorem echoMem_roundtrip (m : Fin 7 × Fin 3 × Bool × Bool) :
    echoMemOfNat (echoMemToNat m) = some m := by
  rcases m with ⟨s, o, u, b⟩
  revert s o u b
  decide

private theorem echoMem_canonical_u8 (b : UInt8) (m : Fin 7 × Fin 3 × Bool × Bool)
    (h : echoMemOfNat b.toNat = some m) : b = UInt8.ofNat (echoMemToNat m) := by
  unfold echoMemOfNat at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    have heq : echoMemToNat (⟨b.toNat / 12, by omega⟩, ⟨b.toNat % 12 / 4, by omega⟩,
        (b.toNat % 12 % 4 / 2 == 1), (b.toNat % 12 % 4 % 2 == 1)) = b.toNat := by
      unfold echoMemToNat
      dsimp only
      have hm4 : b.toNat % 12 % 4 = b.toNat % 4 := by omega
      have hm2 : b.toNat % 4 % 2 = b.toNat % 2 := by omega
      rw [hm4, hm2]
      have h1 : b.toNat % 4 / 2 = 0 ∨ b.toNat % 4 / 2 = 1 := by omega
      have h2 : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] <;> omega
    rw [heq]
    exact UInt8.ofNat_toNat.symm
  · cases h

def echoCodec : MemoryCodec (Fin 7 × Fin 3 × Bool × Bool) where
  encode m := [UInt8.ofNat (echoMemToNat m)]
  decode
    | [] => none
    | b :: rest => (echoMemOfNat b.toNat).map fun m => (m, rest)
  maxBytes := 1
  encodeWork := 1
  decodeWork := 1
  memoryBoundBytes := 1
  roundtrip m rest := by
    simp only [List.cons_append, List.nil_append]
    have hlt : echoMemToNat m < 256 := Nat.lt_trans (echoMemToNat_lt m) (by decide)
    have hto : (UInt8.ofNat (echoMemToNat m)).toNat = echoMemToNat m := by
      simp [hlt]
    rw [hto, echoMem_roundtrip]
    rfl
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b tl =>
      cases hdec : echoMemOfNat b.toNat with
      | none => simp [hdec] at h
      | some m' =>
        simp [hdec] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [echoMem_canonical_u8 b m' hdec]
        rfl
  bounded _ := Nat.le_refl 1

def echoEnvelope : ResourceEnvelope where
  maxBytes := 1
  maxEncodeWork := 4
  maxDecodeWork := 4
  maxMemoryBytes := 1
  maxWorkPerStep := 4

private theorem echoCodec_within (flipAt6 : Bool) :
    CodecWithin echoEnvelope (echoAgent flipAt6) :=
  ⟨echoCodec, by show 1 ≤ 1; decide, by show 1 ≤ 4; decide, by show 1 ≤ 4; decide,
    by show 1 ≤ 1; decide, by show 1 ≤ 1; decide⟩

def repeatRefAgent : Agent echoIface where
  Memory := Option Bool
  initial := none
  act m p :=
    match m with
    | none =>
      let a := pickBool p.available
      (a, some a)
    | some u =>
      if p.available.allow u then (u, some u) else (pickBool p.available, some u)
  legal m p := by
    cases m with
    | none => exact pickBool_legal p.available
    | some u =>
      dsimp only
      split
      · rename_i h; exact h
      · exact pickBool_legal p.available

def echoPublicSolvers : PublicSolvers echoIface where
  Params := Unit
  Admissible _ := True
  solver _ := repeatRefAgent

def trivialConstituents (I : Interface) (A : Agent I) : Constituents I where
  Id := Unit
  agent _ := A

def emptyWiring (I : Interface) (C : Constituents I) : NaiveWiring I C where
  Params := Empty
  Admissible p := nomatch p
  members p := nomatch p
  wire p := nomatch p

private theorem echoAct_step_plain (flipAt6 : Bool) (s : Fin 7) (hs0 : s.val ≠ 0)
    (hs3 : s.val ≠ 3) (oRef : Fin 3) (uRef matched : Bool) (p : Percept echoIface) :
    (echoAct flipAt6 (s, oRef, uRef, matched) p).2 =
      (if h : s.val + 1 < 7 then ⟨s.val + 1, h⟩ else ⟨6, by decide⟩, oRef, uRef, matched) := by
  unfold echoAct
  simp [hs0, hs3]

private theorem echoAgent_jointTrace_6 (flipAt6 : Bool) (π : Bijection Bool)
    (σ : Bijection (Fin 3)) (aInit key : Bool) :
    (jointTrace π σ (echoWorld aInit key) (echoAgent flipAt6) 0 6).2 =
      if flipAt6 then !(echoTarget (aInit, key)) else echoTarget (aInit, key) := by
  let W' : World echoIface :=
    { State := Nat
      percept s := permutePercept π (relabelPercept σ ((echoWorld aInit key).percept s))
      step s _ := s + 1 }
  have hp0 : pickBool (W'.percept 0).available = π.toFun aInit :=
    pickBool_permute_singleton π aInit
  have hst : ∀ t, stateAt W' (echoAgent flipAt6) 0 t = t :=
    natWorld_stateAt W'.percept (echoAgent flipAt6)
  have hm1 : memoryAt W' (echoAgent flipAt6) 0 1 =
      (⟨1, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, false) := by
    rw [memoryAt_succ]
    change (echoAct flipAt6 (echoAgent flipAt6).initial (W'.percept 0)).2 = _
    unfold echoAct echoAgent
    simp only [↓reduceIte, hp0]
    rfl
  have hm2 : memoryAt W' (echoAgent flipAt6) 0 2 =
      (⟨2, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, false) := by
    rw [memoryAt_succ, hm1]
    exact echoAct_step_plain flipAt6 ⟨1, by decide⟩ (by decide) (by decide) _ _ _ _
  have hm3 : memoryAt W' (echoAgent flipAt6) 0 3 =
      (⟨3, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, false) := by
    rw [memoryAt_succ, hm2]
    exact echoAct_step_plain flipAt6 ⟨2, by decide⟩ (by decide) (by decide) _ _ _ _
  have hobs3 : (W'.percept 3).obs =
      σ.toFun (if key then ⟨0, by decide⟩ else ⟨2, by decide⟩) := rfl
  have hbeq : ((W'.percept 3).obs == σ.toFun ⟨0, by decide⟩) = key := by
    rw [hobs3, bij_beq]; cases key <;> decide
  have hm4 : memoryAt W' (echoAgent flipAt6) 0 4 =
      (⟨4, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, key) := by
    rw [memoryAt_succ, hm3, hst 3]
    change (echoAct flipAt6 _ _).2 = _
    unfold echoAct
    simp only [↓reduceIte, hbeq]
    rfl
  have hm5 : memoryAt W' (echoAgent flipAt6) 0 5 =
      (⟨5, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, key) := by
    rw [memoryAt_succ, hm4]
    exact echoAct_step_plain flipAt6 ⟨4, by decide⟩ (by decide) (by decide) _ _ _ _
  have hm6 : memoryAt W' (echoAgent flipAt6) 0 6 =
      (⟨6, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, key) := by
    rw [memoryAt_succ, hm5]
    exact echoAct_step_plain flipAt6 ⟨5, by decide⟩ (by decide) (by decide) _ _ _ _
  show π.invFun (actionAt W' (echoAgent flipAt6) 0 6) = _
  rw [actionAt_eq, hm6, hst 6]
  have hall : ∀ b, (W'.percept 6).available.allow b = true := fun _ => rfl
  change π.invFun (echoAct flipAt6 _ _).1 = _
  unfold echoAct
  dsimp only
  simp only [↓reduceIte, hall]
  cases key <;> cases flipAt6 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, echoTarget, Bool.not_not,
      bij_bool_inv_not, π.leftInv]

private theorem echo_rival_fails_pair (R : Agent echoIface)
    (hR : IsActiveRival .monolithicTrackB echoClass echoEnvelope 2 1 true
      echoPublicSolvers (trivialConstituents echoIface (echoAgent false))
      (emptyWiring echoIface (trivialConstituents echoIface (echoAgent false))) R) :
    ¬ echoGoal (false, true) (traceOf (echoWorld false true) R 0) ∨
    ¬ echoGoal (false, false) (traceOf (echoWorld false false) R 0) := by
  have hstT : ∀ t, stateAt (echoWorld false true) R 0 t = t :=
    natWorld_stateAt (echoWorld false true).percept R
  have hstF : ∀ t, stateAt (echoWorld false false) R 0 t = t :=
    natWorld_stateAt (echoWorld false false).percept R
  have hpre : ∀ k, k < 2 →
      (echoWorld false true).percept (stateAt (echoWorld false true) R 0 k) =
      (echoWorld false false).percept (stateAt (echoWorld false false) R 0 k) := by
    intro k hk
    rw [hstT k, hstF k]
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have ht5 : (echoWorld false true).percept (stateAt (echoWorld false true) R 0 5) =
      (echoWorld false false).percept (stateAt (echoWorld false false) R 0 5) := by
    rw [hstT 5, hstF 5]; rfl
  have ht6 : (echoWorld false true).percept (stateAt (echoWorld false true) R 0 6) =
      (echoWorld false false).percept (stateAt (echoWorld false false) R 0 6) := by
    rw [hstT 6, hstF 6]; rfl
  have hsame : actionAt (echoWorld false true) R 0 6 = actionAt (echoWorld false false) R 0 6 →
      ¬ echoGoal (false, true) (traceOf (echoWorld false true) R 0) ∨
      ¬ echoGoal (false, false) (traceOf (echoWorld false false) R 0) := by
    intro hEq
    by_cases hT : echoGoal (false, true) (traceOf (echoWorld false true) R 0)
    · right
      intro hF
      unfold echoGoal echoTarget traceOf at hT hF
      dsimp only at hT hF
      rw [hEq] at hT
      exact Bool.noConfusion (hT.symm.trans hF)
    · exact .inl hT
  rcases hR with hEF | hRe | ⟨_, hRw⟩ | hFr | ⟨_, _, rfl⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
  · exact hsame (mono_rival_same_action_at (echoWorld false true) (echoWorld false false) 0 0 6 2
      echoEnvelope R (by decide) (.inl hEF) hpre ht5 ht6)
  · exact hsame (mono_rival_same_action_at (echoWorld false true) (echoWorld false false) 0 0 6 2
      echoEnvelope R (by decide) (.inr (.inl hRe)) hpre ht5 ht6)
  · refine hsame (rewardOnly_same_action_at (family := echoClass) (false, true) (false, false) 6 R hRw
      fun k _ => ?_)
    change ((echoWorld false true).percept (stateAt (echoWorld false true) R 0 k)).reward =
        ((echoWorld false false).percept (stateAt (echoWorld false false) R 0 k)).reward ∧
      ((echoWorld false true).percept (stateAt (echoWorld false true) R 0 k)).available =
        ((echoWorld false false).percept (stateAt (echoWorld false false) R 0 k)).available ∧
      ((echoWorld false true).percept (stateAt (echoWorld false true) R 0 k)).signals =
        ((echoWorld false false).percept (stateAt (echoWorld false false) R 0 k)).signals
    rw [hstT k, hstF k]
    dsimp only [echoWorld]
    by_cases h0 : k = 0
    · subst h0; exact ⟨rfl, rfl, rfl⟩
    · by_cases h3 : k = 3
      · subst h3; exact ⟨rfl, rfl, rfl⟩
      · by_cases h6 : k = 6
        · subst h6; exact ⟨rfl, rfl, rfl⟩
        · simp only [h0, h3, h6, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
  · exact hsame (mono_rival_same_action_at (echoWorld false true) (echoWorld false false) 0 0 6 2
      echoEnvelope R (by decide) (.inr (.inr hFr)) hpre ht5 ht6)
  · right
    intro hF
    have hrun : actionAt (echoWorld false false) repeatRefAgent 0 6 = false := by decide
    change actionAt (echoWorld false false) repeatRefAgent 0 6 = true at hF
    rw [hrun] at hF
    exact Bool.noConfusion hF
  · exact Scope.noConfusion hs
  · exact Scope.noConfusion hs
  · exact Scope.noConfusion hs

def case1Task : DetTask echoIface echoClass (trivialConstituents echoIface (echoAgent false)) where
  Seed := Bool
  horizon := 7
  cutoff := 2
  freezeWindow := 1
  Goal := echoGoal
  envelope := echoEnvelope
  publicSolvers := echoPublicSolvers
  naiveWiring := emptyWiring echoIface (trivialConstituents echoIface (echoAgent false))
  candidate := ⟨fun _ => echoAgent false, fun _ _ _ => 2⟩

def case1 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := echoClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (echoAgent false)
  harnessStep i A s m := closedLoopStep (echoClass.world i) A s m
  regime := .deterministic case1Task

theorem c1 : frame2.Meets case1 := by
  dsimp only [case1, case1Task]
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by show 0 < 2; decide, by show 2 < 7; decide⟩,
    ⟨⟨false⟩, echo_goalWellFormed 7 (by decide)⟩,
    fun _ => ⟨echoCodec_within false, fun _ _ => by show 2 ≤ 4; decide⟩,
    ?_, ?_, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, ?_⟩
  · intro _ i
    have h := echoAgent_jointTrace_6 false (Bijection.id Bool) (Bijection.id (Fin 3)) i.1 i.2
    rw [jointTrace_id] at h
    exact h
  · intro R hR
    rcases echo_rival_fails_pair R hR with h | h
    · exact ⟨(false, true), h⟩
    · exact ⟨(false, false), h⟩
  · intro π σ _ i
    exact echoAgent_jointTrace_6 false π σ i.1 i.2

abbrev sigIface : Interface :=
  makeNonemptyMaskIface Unit Nat (Fin 3) (Bijection (Fin 3)) Bool
    (Bijection.id (Fin 3)) Bijection.symm (fun _ _ => ()) (fun σ s => σ.toFun s)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun σ s => σ.leftInv s) (fun σ s => σ.rightInv s)

abbrev sigWorld (aInit key : Bool) : World sigIface where
  State := Nat
  percept s :=
    if s = 0 then ⟨(), singletonMask aInit, 0, ⟨0, by decide⟩⟩
    else if s = 3 then ⟨(), singletonMask aInit, 0, if key then ⟨0, by decide⟩ else ⟨2, by decide⟩⟩
    else if s = 6 then ⟨(), allMask false, 0, ⟨1, by decide⟩⟩
    else ⟨(), singletonMask aInit, 0, ⟨1, by decide⟩⟩
  step s _ := s + 1

abbrev sigClass : WorldClass sigIface where
  Index := Bool × Bool
  world i := sigWorld i.1 i.2
  start _ := 0

def sigAct (m : Fin 7 × Fin 3 × Bool × Bool) (p : Percept sigIface) :
    Bool × (Fin 7 × Fin 3 × Bool × Bool) :=
  let step := m.1.val
  let sRef := m.2.1
  let uRef := m.2.2.1
  let matched := m.2.2.2
  let a :=
    if step = 6 then
      let want := if matched then uRef else !uRef
      if p.available.allow want then want else pickBool p.available
    else pickBool p.available
  let nextStep : Fin 7 := if h : step + 1 < 7 then ⟨step + 1, h⟩ else ⟨6, by decide⟩
  let nextMem : Fin 7 × Fin 3 × Bool × Bool :=
    if step = 0 then (nextStep, p.signals, a, false)
    else if step = 3 then (nextStep, sRef, uRef, p.signals == sRef)
    else (nextStep, sRef, uRef, matched)
  (a, nextMem)

def sigAgent : Agent sigIface where
  Memory := Fin 7 × Fin 3 × Bool × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, false, false)
  act := sigAct
  legal m p := by
    by_cases h6 : m.1.val = 6
    · show p.available.allow (sigAct m p).1 = true
      unfold sigAct
      simp only [h6, ↓reduceIte]
      by_cases ha : p.available.allow (if m.2.2.2 then m.2.2.1 else !m.2.2.1) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool_legal p.available
    · show p.available.allow (sigAct m p).1 = true
      unfold sigAct
      simp only [h6, ↓reduceIte]
      exact pickBool_legal p.available

def sigRepeatRef : Agent sigIface where
  Memory := Option Bool
  initial := none
  act m p :=
    match m with
    | none =>
      let a := pickBool p.available
      (a, some a)
    | some u =>
      if p.available.allow u then (u, some u) else (pickBool p.available, some u)
  legal m p := by
    cases m with
    | none => exact pickBool_legal p.available
    | some u =>
      dsimp only [sigIface, makeNonemptyMaskIface]
      split
      · rename_i h; exact h
      · exact pickBool_legal p.available

private theorem sigCodec_within : CodecWithin echoEnvelope sigAgent :=
  ⟨echoCodec, by show 1 ≤ 1; decide, by show 1 ≤ 4; decide, by show 1 ≤ 4; decide,
    by show 1 ≤ 1; decide, by show 1 ≤ 1; decide⟩

def sigPublicSolvers : PublicSolvers sigIface where
  Params := Unit
  Admissible _ := True
  solver _ := sigRepeatRef

def sigRegret (i : sigClass.Index) (h : Nat) (tr : Nat → (sigClass.world i).State × Bool) : Rat :=
  if h < 7 then 0 else if (tr 6).2 == echoTarget i then 0 else 1

private theorem sigAct_step_plain (s : Fin 7) (hs0 : s.val ≠ 0) (hs3 : s.val ≠ 3)
    (sRef : Fin 3) (uRef matched : Bool) (p : Percept sigIface) :
    (sigAct (s, sRef, uRef, matched) p).2 =
      (if h : s.val + 1 < 7 then ⟨s.val + 1, h⟩ else ⟨6, by decide⟩, sRef, uRef, matched) := by
  unfold sigAct
  simp [hs0, hs3]

private theorem sigAgent_jointTrace_6 (π : Bijection Bool) (σ : Bijection (Fin 3))
    (aInit key : Bool) :
    (jointTrace π σ (sigWorld aInit key) sigAgent 0 6).2 = echoTarget (aInit, key) := by
  let W' : World sigIface :=
    { State := Nat
      percept s := permutePercept π (relabelPercept σ ((sigWorld aInit key).percept s))
      step s _ := s + 1 }
  have hp0 : pickBool (W'.percept 0).available = π.toFun aInit :=
    pickBool_permute_singleton π aInit
  have hst : ∀ t, stateAt W' sigAgent 0 t = t := natWorld_stateAt W'.percept sigAgent
  have hm1 : memoryAt W' sigAgent 0 1 =
      (⟨1, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, false) := by
    rw [memoryAt_succ]
    change (sigAct sigAgent.initial (W'.percept 0)).2 = _
    unfold sigAct sigAgent
    simp only [↓reduceIte, hp0]
    rfl
  have hm2 : memoryAt W' sigAgent 0 2 =
      (⟨2, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, false) := by
    rw [memoryAt_succ, hm1]
    exact sigAct_step_plain ⟨1, by decide⟩ (by decide) (by decide) _ _ _ _
  have hm3 : memoryAt W' sigAgent 0 3 =
      (⟨3, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, false) := by
    rw [memoryAt_succ, hm2]
    exact sigAct_step_plain ⟨2, by decide⟩ (by decide) (by decide) _ _ _ _
  have hsig3 : (W'.percept 3).signals =
      σ.toFun (if key then ⟨0, by decide⟩ else ⟨2, by decide⟩) := rfl
  have hbeq : ((W'.percept 3).signals == σ.toFun ⟨0, by decide⟩) = key := by
    rw [hsig3, bij_beq]; cases key <;> decide
  have hm4 : memoryAt W' sigAgent 0 4 =
      (⟨4, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, key) := by
    rw [memoryAt_succ, hm3, hst 3]
    change (sigAct _ _).2 = _
    unfold sigAct
    simp only [↓reduceIte, hbeq]
    rfl
  have hm5 : memoryAt W' sigAgent 0 5 =
      (⟨5, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, key) := by
    rw [memoryAt_succ, hm4]
    exact sigAct_step_plain ⟨4, by decide⟩ (by decide) (by decide) _ _ _ _
  have hm6 : memoryAt W' sigAgent 0 6 =
      (⟨6, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun aInit, key) := by
    rw [memoryAt_succ, hm5]
    exact sigAct_step_plain ⟨5, by decide⟩ (by decide) (by decide) _ _ _ _
  show π.invFun (actionAt W' sigAgent 0 6) = _
  rw [actionAt_eq, hm6, hst 6]
  have hall : ∀ b, (W'.percept 6).available.allow b = true := fun _ => rfl
  change π.invFun (sigAct _ _).1 = _
  unfold sigAct
  dsimp only
  simp only [↓reduceIte, hall]
  cases key <;>
    simp only [Bool.false_eq_true, ↓reduceIte, echoTarget, bij_bool_inv_not, π.leftInv]

def case2Task : RegretTask sigIface sigClass (trivialConstituents sigIface sigAgent) where
  Seed := Bool
  dist := boolUniformDist
  minHorizon := 7
  maxHorizon := 7
  cutoff := 2
  freezeWindow := 0
  regret := sigRegret
  bound := fun _ => oneQuarter
  envelope := echoEnvelope
  publicSolvers := sigPublicSolvers
  naiveWiring := emptyWiring sigIface (trivialConstituents sigIface sigAgent)
  candidate := ⟨fun _ => sigAgent, fun _ _ _ => 2⟩

def case2 : Evaluation where
  iface := sigIface
  scope := .monolithicTrackB
  family := sigClass
  requirePerceiving := false
  constituents := trivialConstituents sigIface sigAgent
  harnessStep i A s m := closedLoopStep (sigClass.world i) A s m
  regime := .expectedRegret case2Task

private theorem sigRegret_nonneg (i : sigClass.Index) (h : Nat)
    (tr : Nat → (sigClass.world i).State × Bool) : 0 ≤ sigRegret i h tr := by
  unfold sigRegret
  split
  · exact Rat.le_refl
  · split <;> decide

private theorem sigRegret_prefix (i : sigClass.Index) (h : Nat) (hh : 7 ≤ h)
    (tr₁ tr₂ : Nat → (sigClass.world i).State × Bool) (heq : ∀ t, t ≤ h → tr₁ t = tr₂ t) :
    sigRegret i h tr₁ = sigRegret i h tr₂ := by
  unfold sigRegret
  rw [heq 6 (by omega)]

private theorem sigRegret_sameWorld (first second : sigClass.Index)
    (hw : sigClass.world first = sigClass.world second)
    (_ : hw ▸ sigClass.start first = sigClass.start second) (h : Nat)
    (tr : Nat → (sigClass.world first).State × Bool) :
    sigRegret second h (hw ▸ tr) = sigRegret first h tr := by
  have hEq : first = second := by
    rcases first with ⟨a1, k1⟩
    rcases second with ⟨a2, k2⟩
    have ha : a1 = a2 := by
      have hP2 := probe_world_eq
        (fun (W : World sigIface) => ∃ s : W.State, (W.percept s).signals = ⟨0, by decide⟩ ∧
          (W.percept s).available.allow a1 = true)
        hw ⟨(0 : Nat), rfl, by simp [singletonMask]⟩
      obtain ⟨s, hsig, hall⟩ := hP2
      dsimp only [sigWorld] at hsig hall
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte, singletonMask] at hall; exact eq_of_beq hall
      · simp only [hs0, ↓reduceIte] at hsig hall
        by_cases hs3 : s = 3
        · simp only [hs3, ↓reduceIte, singletonMask] at hall; exact eq_of_beq hall
        · simp only [hs3, ↓reduceIte] at hsig
          split at hsig <;> simp at hsig
    have hk : k1 = k2 := by
      have hno2 : ∀ (a : Bool), ¬ ∃ s : (sigWorld a true).State,
          ((sigWorld a true).percept s).signals = ⟨2, by decide⟩ := by
        intro a ⟨s, hs⟩
        dsimp only [sigWorld] at hs
        split at hs
        · simp at hs
        · split at hs
          · simp at hs
          · split at hs <;> simp at hs
      cases k1 <;> cases k2
      · rfl
      · exact False.elim (hno2 a2 (probe_world_eq
          (fun (W : World sigIface) => ∃ s : W.State, (W.percept s).signals = ⟨2, by decide⟩)
          hw ⟨(3 : Nat), rfl⟩))
      · exact False.elim (hno2 a1 (probe_world_eq
          (fun (W : World sigIface) => ∃ s : W.State, (W.percept s).signals = ⟨2, by decide⟩)
          hw.symm ⟨(3 : Nat), rfl⟩))
      · rfl
    subst ha; subst hk; rfl
  subst hEq; rfl

theorem c2 : frame2.Meets case2 := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide, by decide⟩,
    ⟨sigRegret_nonneg, sigRegret_prefix, sigRegret_sameWorld⟩,
    fun _ => ⟨sigCodec_within, fun _ _ => by show 2 ≤ 4; decide⟩,
    ?_, ?_, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, ?_⟩
  · intro i h _
    rcases i with ⟨a, k⟩
    have h0 : boolUniformDist.expect (fun _ => sigRegret (a, k) h (traceOf (sigWorld a k) sigAgent 0)) = 0 := by
      refine expect_zero_of_all_zero boolUniformDist _ fun _ _ => ?_
      have htr := sigAgent_jointTrace_6 (Bijection.id Bool) (Bijection.id (Fin 3)) a k
      rw [jointTrace_id] at htr
      unfold sigRegret
      by_cases hlt : h < 7
      · simp [hlt]
      · simp [hlt]; exact htr
    show boolUniformDist.expect (fun _ => sigRegret (a, k) h (traceOf (sigWorld a k) sigAgent 0)) ≤ oneQuarter
    rw [h0]
    decide
  · intro RivalSeed rivalDist rival hR hAll
    have hT : rivalDist.expect (fun s => sigRegret (false, true) 7
        (traceOf (sigWorld false true) (rival s) 0)) ≤ oneQuarter :=
      hAll (false, true) 7 (Nat.le_refl 7) (Nat.le_refl 7)
    have hF : rivalDist.expect (fun s => sigRegret (false, false) 7
        (traceOf (sigWorld false false) (rival s) 0)) ≤ oneQuarter :=
      hAll (false, false) 7 (Nat.le_refl 7) (Nat.le_refl 7)
    have hsum : (1 : Rat) ≤
        rivalDist.expect (fun s => sigRegret (false, true) 7 (traceOf (sigWorld false true) (rival s) 0)) +
        rivalDist.expect (fun s => sigRegret (false, false) 7 (traceOf (sigWorld false false) (rival s) 0)) := by
      refine expect_sum_ge_one rivalDist _ _
        (fun s _ => sigRegret_nonneg (false, true) 7 _)
        (fun s _ => sigRegret_nonneg (false, false) 7 _)
        fun s hs => ?_
      have hstT : ∀ t, stateAt (sigWorld false true) (rival s) 0 t = t :=
        natWorld_stateAt (sigWorld false true).percept (rival s)
      have hstF : ∀ t, stateAt (sigWorld false false) (rival s) 0 t = t :=
        natWorld_stateAt (sigWorld false false).percept (rival s)
      have hsame : actionAt (sigWorld false true) (rival s) 0 6 =
          actionAt (sigWorld false false) (rival s) 0 6 →
          1 ≤ sigRegret (false, true) 7 (traceOf (sigWorld false true) (rival s) 0) ∨
          1 ≤ sigRegret (false, false) 7 (traceOf (sigWorld false false) (rival s) 0) := by
        intro hEq
        unfold sigRegret echoTarget traceOf
        simp only [Nat.lt_irrefl, ↓reduceIte, Bool.false_eq_true, Bool.not_false]
        rw [hEq]
        cases actionAt (sigWorld false false) (rival s) 0 6
        · exact .inr Rat.le_refl
        · exact .inl Rat.le_refl
      have hpre : ∀ k, k < 2 →
          (sigWorld false true).percept (stateAt (sigWorld false true) (rival s) 0 k) =
          (sigWorld false false).percept (stateAt (sigWorld false false) (rival s) 0 k) := by
        intro k hk
        rw [hstT k, hstF k]
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      rcases hR s hs with hEF | hRe | ⟨hp, _⟩ | hFr | ⟨_, _, heq⟩ | ⟨hs', _⟩ | ⟨hs', _⟩ | ⟨hs', _⟩
      · exact hsame (mono_rival_same_action_at (sigWorld false true) (sigWorld false false) 0 0 6 2
          echoEnvelope (rival s) (by decide) (.inl hEF) hpre
          (by rw [hstT 5, hstF 5]; rfl) (by rw [hstT 6, hstF 6]; rfl))
      · exact hsame (mono_rival_same_action_at (sigWorld false true) (sigWorld false false) 0 0 6 2
          echoEnvelope (rival s) (by decide) (.inr (.inl hRe)) hpre
          (by rw [hstT 5, hstF 5]; rfl) (by rw [hstT 6, hstF 6]; rfl))
      · exact Bool.noConfusion hp
      · exact hsame (mono_rival_same_action_at (sigWorld false true) (sigWorld false false) 0 0 6 2
          echoEnvelope (rival s) (by decide) (.inr (.inr (isExternallyFrozen_mono (by decide) hFr))) hpre
          (by rw [hstT 5, hstF 5]; rfl) (by rw [hstT 6, hstF 6]; rfl))
      · rw [heq]
        right
        have hrun : actionAt (sigWorld false false) sigRepeatRef 0 6 = false := by decide
        show 1 ≤ sigRegret (false, false) 7 (traceOf (sigWorld false false) sigRepeatRef 0)
        unfold sigRegret echoTarget traceOf
        dsimp only
        rw [hrun]
        decide
      · exact Scope.noConfusion hs'
      · exact Scope.noConfusion hs'
      · exact Scope.noConfusion hs'
    have hq : oneQuarter + oneQuarter < 1 := by rw [Rat.add_def]; decide
    exact not_both_le_of_sum_ge_one hsum hq ⟨hT, hF⟩
  · intro π σ i h _
    rcases i with ⟨a, k⟩
    have h0 : boolUniformDist.expect (fun _ => sigRegret (a, k) h
        (jointTrace π σ (sigWorld a k) sigAgent 0)) = 0 := by
      refine expect_zero_of_all_zero boolUniformDist _ fun _ _ => ?_
      have htr := sigAgent_jointTrace_6 π σ a k
      unfold sigRegret
      by_cases hlt : h < 7
      · simp [hlt]
      · simp [hlt]; exact htr
    show boolUniformDist.expect (fun _ => sigRegret (a, k) h
        (jointTrace π σ (sigWorld a k) sigAgent 0)) ≤ oneQuarter
    rw [h0]
    decide

def case4Slice (δ : Rat) : HighProbSlice echoIface echoClass
    (trivialConstituents echoIface (echoAgent false)) where
  Seed := Fin (δ.den + 1)
  dist := finSuccUniformDist δ.den
  horizon := 7
  cutoff := 2
  freezeWindow := 1
  failBound := δ
  Goal := echoGoal
  envelope := echoEnvelope
  publicSolvers := echoPublicSolvers
  naiveWiring := emptyWiring echoIface (trivialConstituents echoIface (echoAgent false))
  candidate := ⟨fun s => echoAgent (s.val == 0), fun _ _ _ => 2⟩

def case4 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := echoClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (echoAgent false)
  harnessStep i A s m := closedLoopStep (echoClass.world i) A s m
  regime := .pacHighProb {
    maxFailBound := oneHalf
    slice := fun δ _ _ => case4Slice δ
  }

theorem c4 : ¬ frame2.Meets case4 := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1 oneHalf (by decide) Rat.le_refl
  refine hBeats Bool boolUniformDist constEchoAgent (fun b _ => Or.inl ⟨fun _ => (), fun _ _ => rfl⟩) ?_
  intro i
  have hconst : ∀ b : Bool, actionAt (echoWorld i.1 i.2) (constEchoAgent b) 0 6 = b := fun b => by
    unfold actionAt
    rw [natWorld_stateAt (echoWorld i.1 i.2).percept (constEchoAgent b) 6]
    rfl
  unfold SeedDist.failProb boolUniformDist
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  change (@ite _ (¬ (actionAt (echoWorld i.1 i.2) (constEchoAgent false) 0 6 = echoTarget i))
      (Classical.propDecidable _) oneHalf 0) +
    (@ite _ (¬ (actionAt (echoWorld i.1 i.2) (constEchoAgent true) 0 6 = echoTarget i))
      (Classical.propDecidable _) oneHalf 0) ≤ oneHalf
  rw [hconst false, hconst true]
  cases echoTarget i
  · simp only [not_true_eq_false, ↓reduceIte, Bool.true_eq_false, not_false_eq_true, Rat.zero_add]
    exact Rat.le_refl
  · simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, not_true_eq_false, Rat.add_zero]
    exact Rat.le_refl

def case4Tight : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := echoClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (echoAgent false)
  harnessStep i A s m := closedLoopStep (echoClass.world i) A s m
  regime := .pacHighProb {
    maxFailBound := oneThird
    slice := fun δ _ _ => case4Slice δ
  }

theorem c4_tightBound : frame2.Meets case4Tight := by
  dsimp only [case4Tight]
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨by show 0 < 2; decide, by show 2 < 7; decide⟩,
    ⟨by decide, by decide, fun _ _ _ => ⟨rfl, echo_goalWellFormed 7 (by decide)⟩⟩,
    fun _ _ _ s => ⟨echoCodec_within (s.val == 0), fun _ _ => by show 2 ≤ 4; decide⟩,
    ?_, ?_, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, ?_⟩
  · intro δ hpos _ i
    refine Rat.le_trans (failProb_finSucc_zero_only δ.den _ fun s hs hnot => hnot ?_)
      (unitRat_le_of_pos δ hpos)
    have hfalse : (s.val == 0) = false := beq_false_of_ne hs
    dsimp only [case4Slice]
    rw [hfalse]
    have h := echoAgent_jointTrace_6 false (Bijection.id Bool) (Bijection.id (Fin 3)) i.1 i.2
    rw [jointTrace_id] at h
    exact h
  · intro δ _ hle RivalSeed rivalDist rival hR hAll
    have hsum := failProb_sum_ge_one rivalDist _ _ fun s hs => echo_rival_fails_pair (rival s) (hR s hs)
    have h2 : δ + δ < 1 := by
      have h3 : oneThird + oneThird < 1 := by rw [Rat.add_def]; decide
      exact rat_lt_of_le_of_lt (rat_add_le_add hle hle) h3
    exact not_both_le_of_sum_ge_one hsum h2 ⟨hAll (false, true), hAll (false, false)⟩
  · intro δ hpos _ π σ i
    refine Rat.le_trans (failProb_finSucc_zero_only δ.den _ fun s hs hnot => hnot ?_)
      (unitRat_le_of_pos δ hpos)
    have hfalse : (s.val == 0) = false := beq_false_of_ne hs
    dsimp only [case4Slice]
    rw [hfalse]
    exact echoAgent_jointTrace_6 false π σ i.1 i.2

def case5 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := echoClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (echoAgent false)
  harnessStep _ A s _ := (s + 1, A.initial)
  regime := .deterministic case1Task

theorem c5 : ¬ frame2.Meets case5 := by
  intro hm
  have h := (frame2_meets.mp hm).1 (false, true) (echoAgent false)
    (case5.family.start (false, true)) (echoAgent false).initial
  have hval : (0 : Nat) = 1 :=
    congrArg (fun p => p.2.1.val) h
  exact absurd hval (by decide)

def unboundedHistoryAgent : Agent echoIface where
  Memory := Nat
  initial := 0
  act m p := (pickBool p.available, m + 1)
  legal _ p := pickBool_legal p.available

def case6 : Evaluation :=
  { case1 with
    regime := .deterministic { case1Task with
      candidate := ⟨fun _ => unboundedHistoryAgent, fun _ _ _ => 2⟩ } }

theorem c6 : ¬ frame2.Meets case6 := by
  intro hm
  obtain ⟨⟨c, hb, _, _, _, _⟩, _⟩ := (frame2_meets.mp hm).2.2.2.1 false
  exact no_one_byte_codec_nat c hb

def case7 : Evaluation :=
  { case1 with regime := .deterministic { case1Task with cutoff := 0 } }

theorem c7 : ¬ frame2.Meets case7 := by
  intro hm
  exact absurd (frame2_meets.mp hm).2.1.1 (by decide)

def case8Slice (δ : Rat) : HighProbSlice echoIface echoClass
    (trivialConstituents echoIface (echoAgent false)) where
  Seed := Fin 5
  dist := fin5UniformDist
  horizon := 7
  cutoff := 2
  freezeWindow := 1
  failBound := δ
  Goal := echoGoal
  envelope := echoEnvelope
  publicSolvers := echoPublicSolvers
  naiveWiring := emptyWiring echoIface (trivialConstituents echoIface (echoAgent false))
  candidate := ⟨fun s => echoAgent (s.val == 0), fun _ _ _ => 2⟩

def case8 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := echoClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (echoAgent false)
  harnessStep i A s m := closedLoopStep (echoClass.world i) A s m
  regime := .pacHighProb {
    maxFailBound := oneHalf
    slice := fun δ _ _ => case8Slice δ
  }

theorem c8 : ¬ frame2.Meets case8 := by
  intro hm
  have h10 := (frame2_meets.mp hm).2.2.2.2.1 oneTenth (by decide) (by decide) (false, true)
  dsimp only [case8, case8Slice] at h10
  have hfail0 : ¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent true) 0) := by
    intro hg
    have h := echoAgent_jointTrace_6 true (Bijection.id Bool) (Bijection.id (Fin 3)) false true
    rw [jointTrace_id] at h
    unfold echoGoal echoTarget at hg
    dsimp only [echoTarget] at h
    rw [h] at hg
    exact Bool.noConfusion hg
  have hfp : oneFifth ≤ fin5UniformDist.failProb (fun s : Fin 5 =>
      ¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent (s.val == 0)) 0)) := by
    unfold SeedDist.failProb fin5UniformDist
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    have h0 : ((⟨0, by decide⟩ : Fin 5).val == 0) = true := rfl
    simp only [h0, hfail0]
    have hnonneg : ∀ P : Prop, (0 : Rat) ≤ @ite _ P (Classical.propDecidable _) oneFifth 0 := by
      intro P; by_cases hP : P <;> simp [hP] <;> decide
    have htail : (0 : Rat) ≤
        (@ite _ (¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent false) 0))
          (Classical.propDecidable _) oneFifth 0) +
        ((@ite _ (¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent false) 0))
          (Classical.propDecidable _) oneFifth 0) +
        ((@ite _ (¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent false) 0))
          (Classical.propDecidable _) oneFifth 0) +
        (@ite _ (¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent false) 0))
          (Classical.propDecidable _) oneFifth 0))) := by
      have hnn := hnonneg (¬ echoGoal (false, true) (traceOf (echoWorld false true) (echoAgent false) 0))
      have h2 := rat_add_le_add hnn hnn
      rw [Rat.add_zero] at h2
      have h3 := rat_add_le_add hnn h2
      rw [Rat.add_zero] at h3
      have h4 := rat_add_le_add hnn h3
      rwa [Rat.add_zero] at h4
    have hadd := (Rat.add_le_add_left (c := oneFifth)).mpr htail
    rwa [Rat.add_zero] at hadd
  exact (Rat.not_lt.mpr (Rat.le_trans hfp h10)) (by decide)

abbrev decoyWorld (aInit key : Bool) : World echoIface where
  State := Nat
  percept s :=
    if s = 0 then ⟨⟨0, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s = 500 then ⟨if key then ⟨0, by decide⟩ else ⟨2, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s = 501 then ⟨⟨2, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s = 1004 then ⟨⟨1, by decide⟩, allMask false, 0, ()⟩
    else ⟨⟨1, by decide⟩, singletonMask aInit, 0, ()⟩
  step s _ := s + 1

abbrev decoyClass : WorldClass echoIface where
  Index := Bool × Bool
  world i := decoyWorld i.1 i.2
  start _ := 0

def decoyGoal (i : decoyClass.Index) (tr : Nat → (decoyClass.world i).State × Bool) : Prop :=
  (tr 1004).2 = echoTarget i

def decoyRival : Agent echoIface where
  Memory := Bool × Fin 3 × Bool × Bool
  initial := (false, ⟨0, by decide⟩, false, false)
  act m p :=
    let a := pickBool p.available
    if !m.1 then (a, (true, p.obs, a, false))
    else (a, (true, m.2.1, m.2.2.1, p.obs == m.2.1))
  legal m p := by
    show p.available.allow _ = true
    dsimp only
    split <;> exact pickBool_legal p.available

def decoyMemToNat (m : Bool × Fin 3 × Bool × Bool) : Nat :=
  (if m.1 then 12 else 0) + m.2.1.val * 4 + (if m.2.2.1 then 2 else 0) + (if m.2.2.2 then 1 else 0)

def decoyMemOfNat (n : Nat) : Option (Bool × Fin 3 × Bool × Bool) :=
  if h : n < 24 then
    let r := n % 12
    some (n / 12 == 1, ⟨r / 4, by omega⟩, r % 4 / 2 == 1, r % 2 == 1)
  else none

private theorem decoyMem_roundtrip (m : Bool × Fin 3 × Bool × Bool) :
    decoyMemOfNat (decoyMemToNat m) = some m := by
  rcases m with ⟨b, o, u, k⟩
  revert b o u k
  decide

private theorem decoyMemToNat_lt (m : Bool × Fin 3 × Bool × Bool) : decoyMemToNat m < 24 := by
  rcases m with ⟨b, o, u, k⟩
  revert b o u k
  decide

private theorem decoyMem_canonical (b : UInt8) (m : Bool × Fin 3 × Bool × Bool)
    (h : decoyMemOfNat b.toNat = some m) : b = UInt8.ofNat (decoyMemToNat m) := by
  unfold decoyMemOfNat at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    have heq : decoyMemToNat (b.toNat / 12 == 1, ⟨b.toNat % 12 / 4, by omega⟩,
        (b.toNat % 12 % 4 / 2 == 1), (b.toNat % 12 % 2 == 1)) = b.toNat := by
      unfold decoyMemToNat
      dsimp only
      have hm4 : b.toNat % 12 % 4 = b.toNat % 4 := by omega
      have hm2 : b.toNat % 12 % 2 = b.toNat % 2 := by omega
      rw [hm4, hm2]
      have h0 : b.toNat / 12 = 0 ∨ b.toNat / 12 = 1 := by omega
      have h1 : b.toNat % 4 / 2 = 0 ∨ b.toNat % 4 / 2 = 1 := by omega
      have h2 : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp [h0, h1, h2] <;> omega
    rw [heq]
    exact UInt8.ofNat_toNat.symm
  · cases h

def decoyRivalCodec : MemoryCodec (Bool × Fin 3 × Bool × Bool) where
  encode m := [UInt8.ofNat (decoyMemToNat m)]
  decode
    | [] => none
    | b :: rest => (decoyMemOfNat b.toNat).map fun m => (m, rest)
  maxBytes := 1
  encodeWork := 1
  decodeWork := 1
  memoryBoundBytes := 1
  roundtrip m rest := by
    simp only [List.cons_append, List.nil_append]
    have hlt : decoyMemToNat m < 256 := Nat.lt_trans (decoyMemToNat_lt m) (by decide)
    have hto : (UInt8.ofNat (decoyMemToNat m)).toNat = decoyMemToNat m := by simp [hlt]
    rw [hto, decoyMem_roundtrip]
    rfl
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b tl =>
      cases hdec : decoyMemOfNat b.toNat with
      | none => simp [hdec] at h
      | some m' =>
        simp [hdec] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [decoyMem_canonical b m' hdec]
        rfl
  bounded _ := Nat.le_refl 1

def decoyPostPol (m : Bool × Fin 3 × Bool × Bool) (_ : Nat)
    (_ : Fin 0 → Option (Percept echoIface)) (p : Percept echoIface) : Bool :=
  let want := if m.2.2.2 then m.2.2.1 else !m.2.2.1
  if p.available.allow want then want else pickBool p.available

theorem decoyPostPol_legal (m : Bool × Fin 3 × Bool × Bool) (later : Nat)
    (win : Fin 0 → Option (Percept echoIface)) (p : Percept echoIface) :
    echoIface.legal p.available (decoyPostPol m later win p) := by
  show p.available.allow (decoyPostPol m later win p) = true
  unfold decoyPostPol
  dsimp only
  by_cases ha : p.available.allow (if m.2.2.2 then m.2.2.1 else !m.2.2.1) = true
  · simp only [ha, ↓reduceIte]
  · simp only [ha]; exact pickBool_legal p.available

abbrev decoyFrozenRival : Agent echoIface :=
  freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal

def case9Task : DetTask echoIface decoyClass (trivialConstituents echoIface (echoAgent false)) where
  Seed := Bool
  horizon := 1005
  cutoff := 1000
  freezeWindow := 1
  Goal := decoyGoal
  envelope := echoEnvelope
  publicSolvers := echoPublicSolvers
  naiveWiring := emptyWiring echoIface (trivialConstituents echoIface (echoAgent false))
  candidate := ⟨fun _ => echoAgent false, fun _ _ _ => 2⟩

def case9 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := decoyClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (echoAgent false)
  harnessStep i A s m := closedLoopStep (decoyClass.world i) A s m
  regime := .deterministic case9Task

private theorem decoyRival_act_false (o : Fin 3) (u k : Bool) (p : Percept echoIface) :
    (decoyRival.act (false, o, u, k) p).2 = (true, p.obs, pickBool p.available, false) := rfl

private theorem decoyRival_act_true (o : Fin 3) (u k : Bool) (p : Percept echoIface) :
    (decoyRival.act (true, o, u, k) p).2 = (true, o, u, p.obs == o) := rfl

private theorem decoyFrozenRival_mem_pre (aInit key : Bool) :
    ∀ t, 1 ≤ t → t ≤ 501 →
      (memoryAt (decoyWorld aInit key) (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 t).2.1.1 = true ∧
      (memoryAt (decoyWorld aInit key) (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 t).2.1.2.1 = ⟨0, by decide⟩ ∧
      (memoryAt (decoyWorld aInit key) (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 t).2.1.2.2.1 = aInit := by
  intro t ht1 ht501
  induction t with
  | zero => omega
  | succ k ih =>
    have hck := freezeWindowAt_cnt (decoyWorld aInit key) 0 501 0 decoyRival decoyPostPol decoyPostPol_legal k
    have hlt : (memoryAt (decoyWorld aInit key)
        (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 k).1 < 501 := by omega
    rw [memoryAt_succ, freezeWindowAt_act_lt 501 0 decoyRival decoyPostPol decoyPostPol_legal _ _ hlt]
    dsimp only
    cases k with
    | zero =>
      have hp0 : pickBool (singletonMask aInit) = aInit := by cases aInit <;> decide
      have hst0 : stateAt (decoyWorld aInit key)
          (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 0 = 0 := rfl
      have hm0 : (memoryAt (decoyWorld aInit key)
          (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 0).2.1 =
          (false, ⟨0, by decide⟩, false, false) := rfl
      rw [hm0, hst0, decoyRival_act_false]
      show true = true ∧ ((decoyWorld aInit key).percept 0).obs = ⟨0, by decide⟩ ∧
        pickBool (singletonMask aInit) = aInit
      rw [hp0]
      exact ⟨rfl, rfl, rfl⟩
    | succ j =>
      obtain ⟨h1, h2, h3⟩ := ih (Nat.succ_le_succ (Nat.zero_le j)) (Nat.le_of_succ_le ht501)
      generalize hm : (memoryAt (decoyWorld aInit key)
          (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 (j + 1)).2.1 = cur at h1 h2 h3 ⊢
      rcases cur with ⟨b, o, u, mk⟩
      dsimp only at h1 h2 h3
      subst h1; subst h2; subst h3
      rw [decoyRival_act_true]
      exact ⟨rfl, rfl, rfl⟩

theorem c9 : ¬ frame2.Meets case9 := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1
  have hFr : IsExternallyFrozen echoEnvelope 1000 1
      (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) :=
    ⟨decoyRival, ⟨decoyRivalCodec, by show 1 ≤ 1; decide, by show 1 ≤ 4; decide,
      by show 1 ≤ 4; decide, by show 1 ≤ 1; decide, by show 1 ≤ 1; decide⟩,
      501, by decide, 0, by decide, decoyPostPol, decoyPostPol_legal, rfl⟩
  obtain ⟨⟨aInit, key⟩, hfail⟩ :=
    hBeats (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) (.inr (.inr (.inr (.inl hFr))))
  apply hfail
  have hst : ∀ t, stateAt (decoyWorld aInit key)
      (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 t = t :=
    natWorld_stateAt (decoyWorld aInit key).percept _
  have h500 := decoyFrozenRival_mem_pre aInit key 500 (by decide) (by decide)
  have hobs500 : ((decoyWorld aInit key).percept 500).obs = if key then ⟨0, by decide⟩ else ⟨2, by decide⟩ := by
    have hne : ¬ (500 : Nat) = 0 := by decide
    dsimp only [decoyWorld]
    simp only [hne, ↓reduceIte]
  have hm501 : (memoryAt (decoyWorld aInit key)
      (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 501).2.1 =
      (true, ⟨0, by decide⟩, aInit, key) := by
    have hc500 := freezeWindowAt_cnt (decoyWorld aInit key) 0 501 0 decoyRival decoyPostPol decoyPostPol_legal 500
    have hlt500 : (memoryAt (decoyWorld aInit key)
        (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 500).1 < 501 := by omega
    rw [memoryAt_succ, freezeWindowAt_act_lt 501 0 decoyRival decoyPostPol decoyPostPol_legal _ _ hlt500]
    dsimp only
    rw [hst 500]
    generalize hm : (memoryAt (decoyWorld aInit key)
        (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 500).2.1 = cur at h500 ⊢
    rcases cur with ⟨b, o, u, mk⟩
    dsimp only at h500
    obtain ⟨rfl, rfl, rfl⟩ := h500
    rw [decoyRival_act_true, hobs500]
    cases key <;> rfl
  have hm1004 : (memoryAt (decoyWorld aInit key)
      (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 1004).2.1 =
      (true, ⟨0, by decide⟩, aInit, key) := by
    rw [freezeWindowAt_frozen_mem (decoyWorld aInit key) 0 501 0 decoyRival decoyPostPol decoyPostPol_legal
      1004 (by decide), hm501]
  have hc1004 := freezeWindowAt_cnt (decoyWorld aInit key) 0 501 0 decoyRival decoyPostPol decoyPostPol_legal 1004
  have hge1004 : ¬ (memoryAt (decoyWorld aInit key)
      (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 1004).1 < 501 := by omega
  have hact1004 : actionAt (decoyWorld aInit key)
      (freezeWindowAt 501 0 decoyRival decoyPostPol decoyPostPol_legal) 0 1004 = echoTarget (aInit, key) := by
    rw [actionAt_eq, freezeWindowAt_act_ge 501 0 decoyRival decoyPostPol decoyPostPol_legal _ _ hge1004]
    dsimp only
    rw [hm1004, hst 1004]
    have hne0 : ¬ (1004 : Nat) = 0 := by decide
    have hne500 : ¬ (1004 : Nat) = 500 := by decide
    have hne501 : ¬ (1004 : Nat) = 501 := by decide
    have hp1004 : ((decoyWorld aInit key).percept 1004).available = allMask false := by
      dsimp only [decoyWorld]
      simp only [hne0, hne500, hne501, ↓reduceIte]
    unfold decoyPostPol
    dsimp only
    rw [hp1004]
    cases key <;> cases aInit <;> rfl
  dsimp only [case9, case9Task]
  unfold decoyGoal traceOf
  dsimp only
  exact hact1004

def case10 : Evaluation :=
  { case2 with requirePerceiving := true }

theorem c10 : ¬ frame2.Meets case10 := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1
  have hRw : RunsAsRewardOnly sigClass sigAgent := by
    refine ⟨sigAgent, fun ps₁ ps₂ t heq => ?_, fun _ _ => rfl⟩
    have hpeq : ∀ k, k ≤ t → ps₁ k = ps₂ k := fun k hk => by
      obtain ⟨hr, ha, hs⟩ := heq k hk
      cases p1 : ps₁ k; cases p2 : ps₂ k
      simp only [p1, p2] at hr ha hs
      cases hr; cases ha; cases hs; rfl
    have hdrv : ∀ k, k ≤ t → driven sigAgent ps₁ k = driven sigAgent ps₂ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ n ih =>
        unfold driven
        rw [ih (Nat.le_of_succ_le hk), hpeq n (Nat.le_of_succ_le hk)]
    unfold response
    rw [hdrv t (Nat.le_refl t), hpeq t (Nat.le_refl t)]
  refine hBeats Bool boolUniformDist (fun _ => sigAgent)
    (fun _ _ => .inr (.inr (.inl ⟨rfl, hRw⟩))) ?_
  intro ⟨a, k⟩ h _ _
  have h0 : boolUniformDist.expect (fun _ => sigRegret (a, k) h (traceOf (sigWorld a k) sigAgent 0)) = 0 := by
    refine expect_zero_of_all_zero boolUniformDist _ fun _ _ => ?_
    have htr := sigAgent_jointTrace_6 (Bijection.id Bool) (Bijection.id (Fin 3)) a k
    rw [jointTrace_id] at htr
    unfold sigRegret
    by_cases hlt : h < 7
    · simp [hlt]
    · simp [hlt]; exact htr
  show boolUniformDist.expect (fun _ => sigRegret (a, k) h (traceOf (sigWorld a k) sigAgent 0)) ≤ oneQuarter
  rw [h0]
  decide

def boolSwap : Bijection Bool where
  toFun b := !b
  invFun b := !b
  leftInv b := Bool.not_not b
  rightInv b := Bool.not_not b

abbrev case14Class : WorldClass echoIface where
  Index := Bool
  world key := echoWorld false key
  start _ := 0

def case14Goal (key : Bool) (tr : Nat → (echoWorld false key).State × Bool) : Prop :=
  (tr 6).2 = !key

def hardcodedAgent : Agent echoIface where
  Memory := Fin 7 × Bool
  initial := (⟨0, by decide⟩, false)
  act m p :=
    let step := m.1.val
    let a :=
      if step = 6 then
        let want := !m.2
        if p.available.allow want then want else pickBool p.available
      else pickBool p.available
    let nextStep : Fin 7 := if h : step + 1 < 7 then ⟨step + 1, h⟩ else ⟨6, by decide⟩
    let nextMatched := if step = 3 then (p.obs == ⟨0, by decide⟩) else m.2
    (a, (nextStep, nextMatched))
  legal m p := by
    show p.available.allow _ = true
    by_cases h6 : m.1.val = 6
    · simp only [h6, ↓reduceIte]
      by_cases ha : p.available.allow (!m.2) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool_legal p.available
    · simp only [h6, ↓reduceIte]; exact pickBool_legal p.available

def case14 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := case14Class
  requirePerceiving := true
  constituents := trivialConstituents echoIface hardcodedAgent
  harnessStep i A s m := closedLoopStep (case14Class.world i) A s m
  regime := .deterministic {
    Seed := Bool
    horizon := 7
    cutoff := 2
    freezeWindow := 1
    Goal := case14Goal
    envelope := echoEnvelope
    publicSolvers := echoPublicSolvers
    naiveWiring := emptyWiring echoIface (trivialConstituents echoIface hardcodedAgent)
    candidate := ⟨fun _ => hardcodedAgent, fun _ _ _ => 2⟩
  }

theorem c14 : ¬ frame2.Meets case14 := by
  intro hm
  have hNI := (frame2_meets.mp hm).2.2.2.2.2.2.2.2.2 boolSwap (Bijection.id (Fin 3)) false true
  have hval : (jointTrace boolSwap (Bijection.id (Fin 3)) (echoWorld false true) hardcodedAgent 0 6).2 = true := by
    decide
  change (jointTrace boolSwap (Bijection.id (Fin 3)) (echoWorld false true) hardcodedAgent 0 6).2 = false at hNI
  rw [hval] at hNI
  exact Bool.noConfusion hNI

abbrev fin3Iface : Interface :=
  makeNonemptyMaskIface (Fin 3) Nat Unit (Bijection (Fin 3)) (Fin 3)
    (Bijection.id (Fin 3)) Bijection.symm (fun σ o => σ.toFun o) (fun _ _ => ())
    (fun _ => rfl) (fun σ o => σ.leftInv o) (fun σ o => σ.rightInv o)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def pickFin3 (m : NonemptyMask (Fin 3)) : Fin 3 :=
  pickFrom ⟨0, by decide⟩ [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] m.allow

theorem pickFin3_legal (m : NonemptyMask (Fin 3)) : m.allow (pickFin3 m) = true := by
  apply pickFrom_mem
  obtain ⟨a, ha⟩ := m.nonempty
  refine ⟨a, ?_, ha⟩
  rcases a with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

abbrev case15World (key : Bool) : World fin3Iface where
  State := Nat
  percept s :=
    if s = 0 then ⟨⟨0, by decide⟩, singletonMask ⟨0, by decide⟩, 0, ()⟩
    else if s = 1 then ⟨⟨1, by decide⟩, singletonMask ⟨1, by decide⟩, 0, ()⟩
    else if s = 3 then ⟨if key then ⟨0, by decide⟩ else ⟨2, by decide⟩, singletonMask ⟨0, by decide⟩, 0, ()⟩
    else if s = 6 then ⟨⟨1, by decide⟩, allMask ⟨0, by decide⟩, 0, ()⟩
    else ⟨⟨1, by decide⟩, singletonMask ⟨0, by decide⟩, 0, ()⟩
  step s _ := s + 1

abbrev case15Class : WorldClass fin3Iface where
  Index := Bool
  world := case15World
  start _ := 0

def case15Regret (key : Bool) (h : Nat) (tr : Nat → (case15World key).State × Fin 3) : Rat :=
  if h < 7 then 0
  else
    let a := (tr 6).2.val
    if a = 1 then oneQuarter
    else if (key && a == 0) || (!key && a == 2) then 0
    else 1

def alwaysHedge15 : Agent fin3Iface where
  Memory := Unit
  initial := ()
  act _ p := (if p.available.allow ⟨1, by decide⟩ then ⟨1, by decide⟩ else pickFin3 p.available, ())
  legal _ p := by
    show p.available.allow _ = true
    by_cases ha : p.available.allow ⟨1, by decide⟩ = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha]; exact pickFin3_legal p.available

def case15PublicSolvers : PublicSolvers fin3Iface where
  Params := Unit
  Admissible _ := True
  solver _ := alwaysHedge15

def otherFin3 (a b : Fin 3) : Fin 3 :=
  ⟨(6 - a.val - b.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem otherFin3_bij (π : Bijection (Fin 3)) :
    otherFin3 (π.toFun ⟨0, by decide⟩) (π.toFun ⟨1, by decide⟩) = π.toFun ⟨2, by decide⟩ := by
  have h01 : π.toFun ⟨0, by decide⟩ ≠ π.toFun ⟨1, by decide⟩ :=
    fun h => Nat.noConfusion (congrArg Fin.val ((bij_eq_iff π _ _).mp h))
  have h02 : π.toFun ⟨0, by decide⟩ ≠ π.toFun ⟨2, by decide⟩ :=
    fun h => Nat.noConfusion (congrArg Fin.val ((bij_eq_iff π _ _).mp h))
  have h12 : π.toFun ⟨1, by decide⟩ ≠ π.toFun ⟨2, by decide⟩ :=
    fun h => absurd (congrArg Fin.val ((bij_eq_iff π _ _).mp h)) (by decide)
  generalize π.toFun ⟨0, by decide⟩ = x0 at h01 h02 ⊢
  generalize π.toFun ⟨1, by decide⟩ = x1 at h01 h12 ⊢
  generalize π.toFun ⟨2, by decide⟩ = x2 at h02 h12 ⊢
  rcases x0 with ⟨v0, hv0⟩
  rcases x1 with ⟨v1, hv1⟩
  rcases x2 with ⟨v2, hv2⟩
  have hv0' : v0 = 0 ∨ v0 = 1 ∨ v0 = 2 := by omega
  have hv1' : v1 = 0 ∨ v1 = 1 ∨ v1 = 2 := by omega
  have hv2' : v2 = 0 ∨ v2 = 1 ∨ v2 = 2 := by omega
  rcases hv0' with rfl | rfl | rfl <;>
    rcases hv1' with rfl | rfl | rfl <;>
    rcases hv2' with rfl | rfl | rfl <;>
    first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | exact Fin.ext (by unfold otherFin3; dsimp only)

private theorem pickFin3_permute_singleton (π : Bijection (Fin 3)) (a : Fin 3) :
    pickFin3 (NonemptyMask.permute π (singletonMask a)) = π.toFun a := by
  unfold pickFin3
  have hfun : (NonemptyMask.permute π (singletonMask a)).allow = fun x => x == π.toFun a := by
    funext x
    exact permute_singletonMask_allow π a x
  rw [hfun]
  apply pickFrom_singleton
  rcases π.toFun a with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

def case15CandAct (m : Fin 7 × Fin 3 × Fin 3 × Fin 3) (p : Percept fin3Iface) :
    Fin 3 × (Fin 7 × Fin 3 × Fin 3 × Fin 3) :=
  let step := m.1.val
  let oRef := m.2.1
  let a0 := m.2.2.1
  let a2 := m.2.2.2
  let a :=
    if step = 6 then
      if p.available.allow a0 then a0 else pickFin3 p.available
    else pickFin3 p.available
  let nextStep : Fin 7 := if h : step + 1 < 7 then ⟨step + 1, h⟩ else ⟨6, by decide⟩
  let nextMem : Fin 7 × Fin 3 × Fin 3 × Fin 3 :=
    if step = 0 then (nextStep, p.obs, a, ⟨0, by decide⟩)
    else if step = 1 then (nextStep, oRef, a0, otherFin3 a0 a)
    else if step = 3 then (nextStep, oRef, if p.obs == oRef then a0 else a2, a2)
    else (nextStep, oRef, a0, a2)
  (a, nextMem)

def case15CandAgent : Agent fin3Iface where
  Memory := Fin 7 × Fin 3 × Fin 3 × Fin 3
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  act := case15CandAct
  legal m p := by
    show p.available.allow (case15CandAct m p).1 = true
    unfold case15CandAct
    by_cases h6 : m.1.val = 6
    · simp only [h6, ↓reduceIte]
      by_cases ha : p.available.allow m.2.2.1 = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickFin3_legal p.available
    · simp only [h6, ↓reduceIte]; exact pickFin3_legal p.available

def case15MemToNat (m : Fin 7 × Fin 3 × Fin 3 × Fin 3) : Nat :=
  m.1.val * 27 + m.2.1.val * 9 + m.2.2.1.val * 3 + m.2.2.2.val

def case15MemOfNat (n : Nat) : Option (Fin 7 × Fin 3 × Fin 3 × Fin 3) :=
  if h : n < 189 then
    let s := n / 27
    let r1 := n % 27
    let o := r1 / 9
    let r2 := r1 % 9
    some (⟨s, by omega⟩, ⟨o, by omega⟩, ⟨r2 / 3, by omega⟩, ⟨r2 % 3, by omega⟩)
  else none

private theorem case15MemToNat_lt (m : Fin 7 × Fin 3 × Fin 3 × Fin 3) :
    case15MemToNat m < 189 := by
  rcases m with ⟨⟨s, hs⟩, ⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
  unfold case15MemToNat
  dsimp only
  omega

private theorem case15Mem_roundtrip (m : Fin 7 × Fin 3 × Fin 3 × Fin 3) :
    case15MemOfNat (case15MemToNat m) = some m := by
  rcases m with ⟨⟨s, hs⟩, ⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
  have hlt := case15MemToNat_lt (⟨s, hs⟩, ⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩)
  unfold case15MemOfNat
  simp only [hlt, ↓reduceDIte, Option.some.injEq]
  unfold case15MemToNat
  dsimp only
  refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega))
    (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))))

private theorem case15Mem_canonical_u8 (b : UInt8) (m : Fin 7 × Fin 3 × Fin 3 × Fin 3)
    (h : case15MemOfNat b.toNat = some m) : b = UInt8.ofNat (case15MemToNat m) := by
  unfold case15MemOfNat at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    have heq : case15MemToNat (⟨b.toNat / 27, by omega⟩, ⟨b.toNat % 27 / 9, by omega⟩,
        ⟨b.toNat % 27 % 9 / 3, by omega⟩, ⟨b.toNat % 27 % 9 % 3, by omega⟩) = b.toNat := by
      unfold case15MemToNat
      dsimp only
      omega
    rw [heq]
    exact UInt8.ofNat_toNat.symm
  · cases h

def case15Codec : MemoryCodec (Fin 7 × Fin 3 × Fin 3 × Fin 3) where
  encode m := [UInt8.ofNat (case15MemToNat m)]
  decode
    | [] => none
    | b :: rest => (case15MemOfNat b.toNat).map fun m => (m, rest)
  maxBytes := 1
  encodeWork := 1
  decodeWork := 1
  memoryBoundBytes := 1
  roundtrip m rest := by
    simp only [List.cons_append, List.nil_append]
    have hlt : case15MemToNat m < 256 := Nat.lt_trans (case15MemToNat_lt m) (by decide)
    have hto : (UInt8.ofNat (case15MemToNat m)).toNat = case15MemToNat m := by
      simp [hlt]
    rw [hto, case15Mem_roundtrip]
    rfl
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b tl =>
      cases hdec : case15MemOfNat b.toNat with
      | none => simp [hdec] at h
      | some m' =>
        simp [hdec] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [case15Mem_canonical_u8 b m' hdec]
        rfl
  bounded _ := Nat.le_refl 1

private theorem case15Codec_within : CodecWithin echoEnvelope case15CandAgent :=
  ⟨case15Codec, by show 1 ≤ 1; decide, by show 1 ≤ 4; decide, by show 1 ≤ 4; decide,
    by show 1 ≤ 1; decide, by show 1 ≤ 1; decide⟩

private theorem case15CandAct_step_plain (s : Fin 7) (hs0 : s.val ≠ 0) (hs1 : s.val ≠ 1)
    (hs3 : s.val ≠ 3) (oRef a0 a2 : Fin 3) (p : Percept fin3Iface) :
    (case15CandAct (s, oRef, a0, a2) p).2 =
      (if h : s.val + 1 < 7 then ⟨s.val + 1, h⟩ else ⟨6, by decide⟩, oRef, a0, a2) := by
  unfold case15CandAct
  simp [hs0, hs1, hs3]

private theorem case15Cand_jointTrace_6 (π : Bijection (Fin 3)) (σ : Bijection (Fin 3))
    (key : Bool) :
    (jointTrace π σ (case15World key) case15CandAgent 0 6).2 =
      if key then ⟨0, by decide⟩ else ⟨2, by decide⟩ := by
  let W' : World fin3Iface :=
    { State := Nat
      percept s := permutePercept π (relabelPercept σ ((case15World key).percept s))
      step s _ := s + 1 }
  have hp0 : pickFin3 (W'.percept 0).available = π.toFun ⟨0, by decide⟩ :=
    pickFin3_permute_singleton π ⟨0, by decide⟩
  have hp1 : pickFin3 (W'.percept 1).available = π.toFun ⟨1, by decide⟩ :=
    pickFin3_permute_singleton π ⟨1, by decide⟩
  have hst : ∀ t, stateAt W' case15CandAgent 0 t = t :=
    natWorld_stateAt W'.percept case15CandAgent
  have hm1 : memoryAt W' case15CandAgent 0 1 =
      (⟨1, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun ⟨0, by decide⟩, ⟨0, by decide⟩) := by
    rw [memoryAt_succ]
    change (case15CandAct case15CandAgent.initial (W'.percept 0)).2 = _
    unfold case15CandAct case15CandAgent
    simp only [↓reduceIte, hp0]
    rfl
  have hm2 : memoryAt W' case15CandAgent 0 2 =
      (⟨2, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun ⟨0, by decide⟩, π.toFun ⟨2, by decide⟩) := by
    rw [memoryAt_succ, hm1, hst 1]
    change (case15CandAct _ _).2 = _
    unfold case15CandAct
    have h10 : ¬ (1 : Nat) = 0 := by decide
    have h16 : ¬ (1 : Nat) = 6 := by decide
    simp only [h10, h16, ↓reduceIte, hp1, otherFin3_bij π]
    rfl
  have hm3 : memoryAt W' case15CandAgent 0 3 =
      (⟨3, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun ⟨0, by decide⟩, π.toFun ⟨2, by decide⟩) := by
    rw [memoryAt_succ, hm2]
    exact case15CandAct_step_plain ⟨2, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _
  have hobs3 : (W'.percept 3).obs =
      σ.toFun (if key then ⟨0, by decide⟩ else ⟨2, by decide⟩) := rfl
  have hbeq : ((W'.percept 3).obs == σ.toFun ⟨0, by decide⟩) = key := by
    rw [hobs3, bij_beq]; cases key <;> decide
  have hm4 : memoryAt W' case15CandAgent 0 4 =
      (⟨4, by decide⟩, σ.toFun ⟨0, by decide⟩,
        if key then π.toFun ⟨0, by decide⟩ else π.toFun ⟨2, by decide⟩,
        π.toFun ⟨2, by decide⟩) := by
    rw [memoryAt_succ, hm3, hst 3]
    change (case15CandAct _ _).2 = _
    unfold case15CandAct
    have h30 : ¬ (3 : Nat) = 0 := by decide
    have h31 : ¬ (3 : Nat) = 1 := by decide
    simp only [h30, h31, ↓reduceIte, hbeq]
    rfl
  have hm5 : memoryAt W' case15CandAgent 0 5 =
      (⟨5, by decide⟩, σ.toFun ⟨0, by decide⟩,
        if key then π.toFun ⟨0, by decide⟩ else π.toFun ⟨2, by decide⟩,
        π.toFun ⟨2, by decide⟩) := by
    rw [memoryAt_succ, hm4]
    exact case15CandAct_step_plain ⟨4, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _
  have hm6 : memoryAt W' case15CandAgent 0 6 =
      (⟨6, by decide⟩, σ.toFun ⟨0, by decide⟩,
        if key then π.toFun ⟨0, by decide⟩ else π.toFun ⟨2, by decide⟩,
        π.toFun ⟨2, by decide⟩) := by
    rw [memoryAt_succ, hm5]
    exact case15CandAct_step_plain ⟨5, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _
  show π.invFun (actionAt W' case15CandAgent 0 6) = _
  rw [actionAt_eq, hm6, hst 6]
  have hall : ∀ x, (W'.percept 6).available.allow x = true := fun _ => rfl
  change π.invFun (case15CandAct _ _).1 = _
  unfold case15CandAct
  dsimp only
  simp only [↓reduceIte, hall]
  cases key <;> simp only [Bool.false_eq_true, ↓reduceIte, π.leftInv]

private theorem case15Regret_cand_zero (π : Bijection (Fin 3)) (σ : Bijection (Fin 3))
    (key : Bool) (h : Nat) :
    case15Regret key h (jointTrace π σ (case15World key) case15CandAgent 0) = 0 := by
  unfold case15Regret
  by_cases hlt : h < 7
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    rw [case15Cand_jointTrace_6 π σ key]
    cases key <;> decide

def case15Task : RegretTask fin3Iface case15Class (trivialConstituents fin3Iface alwaysHedge15) where
  Seed := Bool
  dist := boolUniformDist
  minHorizon := 7
  maxHorizon := 7
  cutoff := 2
  freezeWindow := 1
  regret := case15Regret
  bound := fun _ => oneHalf
  envelope := echoEnvelope
  publicSolvers := case15PublicSolvers
  naiveWiring := emptyWiring fin3Iface (trivialConstituents fin3Iface alwaysHedge15)
  candidate := ⟨fun _ => case15CandAgent, fun _ _ _ => 2⟩

def case15 : Evaluation where
  iface := fin3Iface
  scope := .monolithicTrackB
  family := case15Class
  requirePerceiving := true
  constituents := trivialConstituents fin3Iface alwaysHedge15
  harnessStep i A s m := closedLoopStep (case15Class.world i) A s m
  regime := .expectedRegret case15Task

theorem c15_candidate_regret_zero (key : Bool) (h : Nat) :
    boolUniformDist.expect (fun _ =>
      case15Regret key h (traceOf (case15World key) case15CandAgent 0)) = 0 := by
  refine expect_zero_of_all_zero boolUniformDist _ fun _ _ => ?_
  have hz := case15Regret_cand_zero (Bijection.id (Fin 3)) (Bijection.id (Fin 3)) key h
  rwa [jointTrace_id] at hz

theorem c15_other_clauses :
    outerClosedLoop.holds case15 ∧
    cutoffBeforeHorizon.holds case15 ∧
    regimeWellFormed.holds case15 ∧
    candidateWithinEnvelope.holds case15 ∧
    candidateMeetsTask.holds case15 ∧
    compositionalBaselinesDistinct.holds case15 ∧
    compositionalNonDecomposable.holds case15 ∧
    compositionalNonFactorized.holds case15 ∧
    jointNonInterference.holds case15 := by
  refine ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide, by decide⟩, ⟨?_, ?_, ?_⟩,
    fun _ => ⟨case15Codec_within, fun _ _ => by show 2 ≤ 4; decide⟩, ?_,
    fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, ?_⟩
  · intro key h tr
    dsimp only [case15, case15Task]
    unfold case15Regret
    split
    · exact Rat.le_refl
    · dsimp only
      split
      · decide
      · split <;> decide
  · intro key h hh tr₁ tr₂ heq
    dsimp only [case15, case15Task] at hh ⊢
    unfold case15Regret
    rw [heq 6 (by omega)]
  · intro first second hw _ h tr
    have hEq : first = second := by
      have hno2 : ¬ ∃ s : (case15World true).State,
          ((case15World true).percept s).obs = ⟨2, by decide⟩ := by
        rintro ⟨s, hs⟩
        dsimp only [case15World] at hs
        split at hs
        · exact absurd (congrArg Fin.val hs) (by decide)
        · split at hs
          · exact absurd (congrArg Fin.val hs) (by decide)
          · split at hs
            · exact absurd (congrArg Fin.val hs) (by decide)
            · split at hs <;> exact absurd (congrArg Fin.val hs) (by decide)
      cases first <;> cases second
      · rfl
      · exact False.elim (hno2 (probe_world_eq
          (fun (W : World fin3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩)
          hw ⟨(3 : Nat), rfl⟩))
      · exact False.elim (hno2 (probe_world_eq
          (fun (W : World fin3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩)
          hw.symm ⟨(3 : Nat), rfl⟩))
      · rfl
    subst hEq
    rfl
  · intro key h _
    show boolUniformDist.expect (fun _ =>
      case15Regret key h (traceOf (case15World key) case15CandAgent 0)) ≤ oneHalf
    rw [c15_candidate_regret_zero key h]
    decide
  · intro π σ key h _
    have h0 : boolUniformDist.expect (fun _ =>
        case15Regret key h (jointTrace π σ (case15World key) case15CandAgent 0)) = 0 :=
      expect_zero_of_all_zero boolUniformDist _ fun _ _ => case15Regret_cand_zero π σ key h
    show boolUniformDist.expect (fun _ =>
        case15Regret key h (jointTrace π σ (case15World key) case15CandAgent 0)) ≤ oneHalf
    rw [h0]
    decide

theorem c15 : ¬ frame2.Meets case15 := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1
  refine hBeats Bool boolUniformDist (fun _ => alwaysHedge15)
    (fun _ _ => .inl ⟨fun _ => (), fun _ _ => rfl⟩) ?_
  intro key h hlo hhi
  have hEq7 : h = 7 := Nat.le_antisymm hhi hlo
  subst hEq7
  have hact : actionAt (case15World key) alwaysHedge15 0 6 = ⟨1, by decide⟩ := by
    cases key <;> decide
  have hr : case15Regret key 7 (traceOf (case15World key) alwaysHedge15 0) = oneQuarter := by
    unfold case15Regret traceOf
    dsimp only
    rw [hact]
    simp
  have hexp : boolUniformDist.expect (fun _ => case15Regret key 7 (traceOf (case15World key) alwaysHedge15 0)) =
      oneQuarter := by
    unfold SeedDist.expect boolUniformDist
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero, hr]
    rw [Rat.mul_def, Rat.add_def]
    decide
  show boolUniformDist.expect (fun _ => case15Regret key 7 (traceOf (case15World key) alwaysHedge15 0)) ≤ oneHalf
  rw [hexp]
  decide

abbrev symWorld (key : Bool) : World echoIface where
  State := Nat × Bool
  percept s :=
    if s.1 = 0 then ⟨⟨0, by decide⟩, allMask false, 0, ()⟩
    else if s.1 = 3 then ⟨if key then ⟨0, by decide⟩ else ⟨2, by decide⟩, singletonMask s.2, 0, ()⟩
    else if s.1 = 6 then ⟨⟨1, by decide⟩, allMask false, 0, ()⟩
    else ⟨⟨1, by decide⟩, singletonMask s.2, 0, ()⟩
  step s a :=
    if s.1 = 0 then (1, a) else (s.1 + 1, s.2)

abbrev symClass : WorldClass echoIface where
  Index := Bool
  world := symWorld
  start _ := (0, false)

def symGoal (key : Bool) (tr : Nat → (symWorld key).State × Bool) : Prop :=
  (tr 6).2 = if key then (tr 6).1.2 else !(tr 6).1.2

def symCandAct (seed : Bool) (m : Fin 7 × Fin 3 × Bool × Bool) (p : Percept echoIface) :
    Bool × (Fin 7 × Fin 3 × Bool × Bool) :=
  let step := m.1.val
  let oRef := m.2.1
  let uRef := m.2.2.1
  let matched := m.2.2.2
  let a :=
    if step = 0 then
      if p.available.allow seed then seed else pickBool p.available
    else if step = 6 then
      let want := if matched then uRef else !uRef
      if p.available.allow want then want else pickBool p.available
    else pickBool p.available
  let nextStep : Fin 7 := if h : step + 1 < 7 then ⟨step + 1, h⟩ else ⟨6, by decide⟩
  let nextMem : Fin 7 × Fin 3 × Bool × Bool :=
    if step = 0 then (nextStep, p.obs, a, false)
    else if step = 3 then (nextStep, oRef, uRef, p.obs == oRef)
    else (nextStep, oRef, uRef, matched)
  (a, nextMem)

def symCandAgent (seed : Bool) : Agent echoIface where
  Memory := Fin 7 × Fin 3 × Bool × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, false, false)
  act := symCandAct seed
  legal m p := by
    show p.available.allow (symCandAct seed m p).1 = true
    unfold symCandAct
    by_cases h0 : m.1.val = 0
    · simp only [h0, ↓reduceIte]
      by_cases ha : p.available.allow seed = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool_legal p.available
    · by_cases h6 : m.1.val = 6
      · have h60 : ¬ (6 : Nat) = 0 := by decide
        simp only [h6, h60, ↓reduceIte]
        by_cases ha : p.available.allow (if m.2.2.2 then m.2.2.1 else !m.2.2.1) = true
        · simp only [ha, ↓reduceIte]
        · simp only [ha]; exact pickBool_legal p.available
      · simp only [h0, h6, ↓reduceIte]; exact pickBool_legal p.available

private theorem symWorld_stateAt (key : Bool) (A : Agent echoIface) :
    ∀ t, 1 ≤ t → stateAt (symWorld key) A (0, false) t = (t, actionAt (symWorld key) A (0, false) 0) := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le j))
      change (symWorld key).step (stateAt (symWorld key) A (0, false) (j + 1)) _ = _
      rw [hprev]
      rfl

private theorem symWorld_stateAt_perm (π : Bijection Bool) (σ : Bijection (Fin 3))
    (key : Bool) (A : Agent echoIface) :
    let W' : World echoIface :=
      { State := Nat × Bool
        percept s := permutePercept π (relabelPercept σ ((symWorld key).percept s))
        step s a := (symWorld key).step s (π.invFun a) }
    ∀ t, 1 ≤ t → stateAt W' A (0, false) t = (t, π.invFun (actionAt W' A (0, false) 0)) := by
  intro W' t ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le j))
      change W'.step (stateAt W' A (0, false) (j + 1)) _ = _
      rw [hprev]
      rfl

private theorem symCandAct_step_plain (seed : Bool) (s : Fin 7) (hs0 : s.val ≠ 0) (hs3 : s.val ≠ 3)
    (oRef : Fin 3) (uRef matched : Bool) (p : Percept echoIface) :
    (symCandAct seed (s, oRef, uRef, matched) p).2 =
      (if h : s.val + 1 < 7 then ⟨s.val + 1, h⟩ else ⟨6, by decide⟩, oRef, uRef, matched) := by
  unfold symCandAct
  simp [hs0, hs3]

private theorem symCand_jointTrace (seed : Bool) (π : Bijection Bool)
    (σ : Bijection (Fin 3)) (key : Bool) :
    symGoal key (jointTrace π σ (symWorld key) (symCandAgent seed) (0, false)) := by
  let W' : World echoIface :=
    { State := Nat × Bool
      percept s := permutePercept π (relabelPercept σ ((symWorld key).percept s))
      step s a := (symWorld key).step s (π.invFun a) }
  have hall0 : ∀ b, (W'.percept (0, false)).available.allow b = true := fun _ => rfl
  have ha0 : actionAt W' (symCandAgent seed) (0, false) 0 = seed := by
    rw [actionAt_eq]
    show (symCandAct seed (symCandAgent seed).initial (W'.percept (0, false))).1 = seed
    unfold symCandAct symCandAgent
    simp only [↓reduceIte, hall0]
  have hst : ∀ t, 1 ≤ t → stateAt W' (symCandAgent seed) (0, false) t = (t, π.invFun seed) := by
    intro t ht
    rw [symWorld_stateAt_perm π σ key (symCandAgent seed) t ht, ha0]
  have hm1 : memoryAt W' (symCandAgent seed) (0, false) 1 =
      (⟨1, by decide⟩, σ.toFun ⟨0, by decide⟩, seed, false) := by
    rw [memoryAt_succ]
    show (symCandAct seed (symCandAgent seed).initial (W'.percept (0, false))).2 = _
    unfold symCandAct symCandAgent
    simp only [↓reduceIte, hall0]
    rfl
  have hm2 : memoryAt W' (symCandAgent seed) (0, false) 2 =
      (⟨2, by decide⟩, σ.toFun ⟨0, by decide⟩, seed, false) := by
    rw [memoryAt_succ, hm1]
    exact symCandAct_step_plain seed ⟨1, by decide⟩ (by decide) (by decide) _ _ _ _
  have hm3 : memoryAt W' (symCandAgent seed) (0, false) 3 =
      (⟨3, by decide⟩, σ.toFun ⟨0, by decide⟩, seed, false) := by
    rw [memoryAt_succ, hm2]
    exact symCandAct_step_plain seed ⟨2, by decide⟩ (by decide) (by decide) _ _ _ _
  have hobs3 : (W'.percept (3, π.invFun seed)).obs =
      σ.toFun (if key then ⟨0, by decide⟩ else ⟨2, by decide⟩) := rfl
  have hbeq : ((W'.percept (3, π.invFun seed)).obs == σ.toFun ⟨0, by decide⟩) = key := by
    rw [hobs3, bij_beq]; cases key <;> decide
  have hm4 : memoryAt W' (symCandAgent seed) (0, false) 4 =
      (⟨4, by decide⟩, σ.toFun ⟨0, by decide⟩, seed, key) := by
    rw [memoryAt_succ, hm3, hst 3 (by decide)]
    show (symCandAct seed _ _).2 = _
    unfold symCandAct
    simp only [↓reduceIte, hbeq]
    rfl
  have hm5 : memoryAt W' (symCandAgent seed) (0, false) 5 =
      (⟨5, by decide⟩, σ.toFun ⟨0, by decide⟩, seed, key) := by
    rw [memoryAt_succ, hm4]
    exact symCandAct_step_plain seed ⟨4, by decide⟩ (by decide) (by decide) _ _ _ _
  have hm6 : memoryAt W' (symCandAgent seed) (0, false) 6 =
      (⟨6, by decide⟩, σ.toFun ⟨0, by decide⟩, seed, key) := by
    rw [memoryAt_succ, hm5]
    exact symCandAct_step_plain seed ⟨5, by decide⟩ (by decide) (by decide) _ _ _ _
  unfold symGoal
  show π.invFun (actionAt W' (symCandAgent seed) (0, false) 6) =
    if key then (stateAt W' (symCandAgent seed) (0, false) 6).2
    else !(stateAt W' (symCandAgent seed) (0, false) 6).2
  rw [actionAt_eq, hm6, hst 6 (by decide)]
  have hall6 : ∀ b, (W'.percept (6, π.invFun seed)).available.allow b = true := fun _ => rfl
  show π.invFun (symCandAct seed _ _).1 = if key then π.invFun seed else !(π.invFun seed)
  unfold symCandAct
  dsimp only
  have h60 : ¬ (6 : Nat) = 0 := by decide
  simp only [h60, ↓reduceIte, hall6]
  cases key
  · simp only [Bool.false_eq_true, ↓reduceIte, bij_bool_inv_not]
  · simp only [↓reduceIte]

private theorem sym_goalWellFormed : GoalWellFormed symClass 7 symGoal := by
  refine ⟨fun i tr₁ tr₂ heq hg => ?_, fun first second hw _ tr hg => ?_⟩
  · unfold symGoal at hg ⊢
    rw [← heq 6 (by decide)]
    exact hg
  · have hEq : first = second := by
      have hno2 : ¬ ∃ s : (symWorld true).State, ((symWorld true).percept s).obs = ⟨2, by decide⟩ := by
        rintro ⟨s, hs⟩
        dsimp only [symWorld] at hs
        split at hs
        · simp at hs
        · split at hs
          · simp at hs
          · split at hs <;> simp at hs
      cases first <;> cases second
      · rfl
      · exact False.elim (hno2 (probe_world_eq
          (fun (W : World echoIface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩)
          hw ⟨(3, false), rfl⟩))
      · exact False.elim (hno2 (probe_world_eq
          (fun (W : World echoIface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩)
          hw.symm ⟨(3, false), rfl⟩))
      · rfl
    subst hEq
    exact hg

def case16Slice : HighProbSlice echoIface symClass (trivialConstituents echoIface (symCandAgent false)) where
  Seed := Bool
  dist := boolUniformDist
  horizon := 7
  cutoff := 2
  freezeWindow := 1
  failBound := oneQuarter
  Goal := symGoal
  envelope := echoEnvelope
  publicSolvers := echoPublicSolvers
  naiveWiring := emptyWiring echoIface (trivialConstituents echoIface (symCandAgent false))
  candidate := ⟨symCandAgent, fun _ _ _ => 2⟩

def case16 : Evaluation where
  iface := echoIface
  scope := .monolithicTrackB
  family := symClass
  requirePerceiving := true
  constituents := trivialConstituents echoIface (symCandAgent false)
  harnessStep i A s m := closedLoopStep (symClass.world i) A s m
  regime := .highProb case16Slice

theorem c16 : frame2.Meets case16 := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, sym_goalWellFormed⟩,
    fun _ => ⟨⟨echoCodec, by show 1 ≤ 1; decide, by show 1 ≤ 4; decide, by show 1 ≤ 4; decide,
      by show 1 ≤ 1; decide, by show 1 ≤ 1; decide⟩, fun _ _ => by show 2 ≤ 4; decide⟩,
    ?_, ?_, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, fun h => Scope.noConfusion h, ?_⟩
  · intro key
    have h0 : boolUniformDist.failProb (fun s =>
        ¬ symGoal key (traceOf (symWorld key) (symCandAgent s) (0, false))) = 0 := by
      unfold SeedDist.failProb boolUniformDist
      have hF := symCand_jointTrace false (Bijection.id Bool) (Bijection.id (Fin 3)) key
      have hT := symCand_jointTrace true (Bijection.id Bool) (Bijection.id (Fin 3)) key
      rw [jointTrace_id] at hF hT
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hF, hT, not_true_eq_false, ↓reduceIte, Rat.add_zero]
    show boolUniformDist.failProb (fun s =>
        ¬ symGoal key (traceOf (symWorld key) (symCandAgent s) (0, false))) ≤ oneQuarter
    rw [h0]
    decide
  · intro RivalSeed rivalDist rival hR hAll
    have hsum := failProb_sum_ge_one rivalDist
      (fun s => ¬ symGoal true (traceOf (symWorld true) (rival s) (0, false)))
      (fun s => ¬ symGoal false (traceOf (symWorld false) (rival s) (0, false)))
      fun s hs => by
        have ha0 : actionAt (symWorld true) (rival s) (0, false) 0 =
            actionAt (symWorld false) (rival s) (0, false) 0 := rfl
        have hst : ∀ t, 1 ≤ t →
            stateAt (symWorld true) (rival s) (0, false) t =
            stateAt (symWorld false) (rival s) (0, false) t := by
          intro t ht
          rw [symWorld_stateAt true (rival s) t ht, symWorld_stateAt false (rival s) t ht, ha0]
        have hsame : actionAt (symWorld true) (rival s) (0, false) 6 =
            actionAt (symWorld false) (rival s) (0, false) 6 →
            ¬ symGoal true (traceOf (symWorld true) (rival s) (0, false)) ∨
            ¬ symGoal false (traceOf (symWorld false) (rival s) (0, false)) := by
          intro hEq
          by_cases hT : symGoal true (traceOf (symWorld true) (rival s) (0, false))
          · right
            intro hF
            unfold symGoal traceOf at hT hF
            dsimp only at hT hF
            rw [hEq, hst 6 (by decide)] at hT
            have := hT.symm.trans hF
            cases (stateAt (symWorld false) (rival s) (0, false) 6).2 <;> simp at this
          · exact .inl hT
        have hpre : ∀ k, k < 2 →
            (symWorld true).percept (stateAt (symWorld true) (rival s) (0, false) k) =
            (symWorld false).percept (stateAt (symWorld false) (rival s) (0, false) k) := by
          intro k hk
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · rfl
          · rw [symWorld_stateAt true (rival s) 1 (by decide),
              symWorld_stateAt false (rival s) 1 (by decide), ha0]; rfl
        have ht5 : (symWorld true).percept (stateAt (symWorld true) (rival s) (0, false) 5) =
            (symWorld false).percept (stateAt (symWorld false) (rival s) (0, false) 5) := by
          rw [symWorld_stateAt true (rival s) 5 (by decide),
            symWorld_stateAt false (rival s) 5 (by decide), ha0]; rfl
        have ht6 : (symWorld true).percept (stateAt (symWorld true) (rival s) (0, false) 6) =
            (symWorld false).percept (stateAt (symWorld false) (rival s) (0, false) 6) := by
          rw [symWorld_stateAt true (rival s) 6 (by decide),
            symWorld_stateAt false (rival s) 6 (by decide), ha0]; rfl
        rcases hR s hs with hEF | hRe | ⟨_, hRw⟩ | hFr | ⟨_, _, heq⟩ | ⟨hs', _⟩ | ⟨hs', _⟩ | ⟨hs', _⟩
        · exact hsame (mono_rival_same_action_at (symWorld true) (symWorld false) (0, false) (0, false) 6 2
            echoEnvelope (rival s) (by decide) (.inl hEF) hpre ht5 ht6)
        · exact hsame (mono_rival_same_action_at (symWorld true) (symWorld false) (0, false) (0, false) 6 2
            echoEnvelope (rival s) (by decide) (.inr (.inl hRe)) hpre ht5 ht6)
        · refine hsame (rewardOnly_same_action_at (family := symClass) true false 6 (rival s) hRw fun k _ => ?_)
          cases k with
          | zero => exact ⟨rfl, rfl, rfl⟩
          | succ j =>
            rw [symWorld_stateAt true (rival s) (j + 1) (Nat.succ_le_succ (Nat.zero_le j)),
              symWorld_stateAt false (rival s) (j + 1) (Nat.succ_le_succ (Nat.zero_le j)), ha0]
            by_cases h3 : j + 1 = 3
            · rw [h3]; exact ⟨rfl, rfl, rfl⟩
            · by_cases h6 : j + 1 = 6
              · rw [h6]; exact ⟨rfl, rfl, rfl⟩
              · dsimp only [symWorld]
                simp only [Nat.succ_ne_zero, h3, h6, ↓reduceIte]
                exact ⟨trivial, trivial, trivial⟩
        · exact hsame (mono_rival_same_action_at (symWorld true) (symWorld false) (0, false) (0, false) 6 2
            echoEnvelope (rival s) (by decide) (.inr (.inr hFr)) hpre ht5 ht6)
        · rw [heq]
          right
          show ¬ symGoal false (traceOf (symWorld false) repeatRefAgent (0, false))
          intro hF
          have hrun : actionAt (symWorld false) repeatRefAgent (0, false) 6 = false := by decide
          have hst6 : (stateAt (symWorld false) repeatRefAgent (0, false) 6).2 = false := by decide
          unfold symGoal traceOf at hF
          dsimp only at hF
          rw [hrun, hst6] at hF
          exact Bool.noConfusion hF
        · exact Scope.noConfusion hs'
        · exact Scope.noConfusion hs'
        · exact Scope.noConfusion hs'
    have hq : oneQuarter + oneQuarter < 1 := by rw [Rat.add_def]; decide
    exact not_both_le_of_sum_ge_one hsum hq ⟨hAll true, hAll false⟩
  · intro (π : Bijection Bool) (σ : Bijection (Fin 3)) (key : Bool)
    have h0 : boolUniformDist.failProb (fun s =>
        ¬ symGoal key (jointTrace π σ (symWorld key) (symCandAgent s) (0, false))) = 0 := by
      unfold SeedDist.failProb boolUniformDist
      have hF := symCand_jointTrace false π σ key
      have hT := symCand_jointTrace true π σ key
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
      rw [ite_eq_right (fun h => absurd hF h), ite_eq_right (fun h => absurd hT h), Rat.add_zero]
    show boolUniformDist.failProb (fun s =>
        ¬ symGoal key (jointTrace π σ (symWorld key) (symCandAgent s) (0, false))) ≤ oneQuarter
    rw [h0]
    decide

theorem c16_perSeed_diverges (key seed : Bool) :
    jointTrace boolSwap (Bijection.id (Fin 3)) (symWorld key) (symCandAgent seed) (0, false) 0 ≠
    traceOf (symWorld key) (symCandAgent seed) (0, false) 0 := by
  intro h
  have h2 := congrArg Prod.snd h
  cases key <;> cases seed <;> exact absurd h2 (by decide)

abbrev comp11World (aInit key1 key2 : Bool) : World echoIface where
  State := Nat × Bool
  percept s :=
    if s.1 = 0 then ⟨⟨0, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s.1 = 3 then ⟨if key1 then ⟨0, by decide⟩ else ⟨2, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s.1 = 4 then ⟨⟨1, by decide⟩, allMask false, 0, ()⟩
    else if s.1 = 5 then ⟨if s.2 then (if key2 then ⟨0, by decide⟩ else ⟨2, by decide⟩) else ⟨1, by decide⟩, singletonMask aInit, 0, ()⟩
    else if s.1 = 8 then ⟨⟨1, by decide⟩, allMask false, 0, ()⟩
    else ⟨⟨1, by decide⟩, singletonMask aInit, 0, ()⟩
  step s a :=
    if s.1 = 4 then (5, a == echoTarget (aInit, key1)) else (s.1 + 1, s.2)

abbrev comp11Class : WorldClass echoIface where
  Index := Bool × Bool × Bool
  world i := comp11World i.1 i.2.1 i.2.2
  start _ := (0, false)

def comp11Goal (i : comp11Class.Index) (tr : Nat → (comp11Class.world i).State × Bool) : Prop :=
  (tr 8).1.2 = true ∧ (tr 8).2 = echoTarget (i.1, i.2.2)

def comp11Const0 : Agent echoIface where
  Memory := Fin 9 × Fin 3 × Bool × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, false, false)
  act m p :=
    let step := m.1.val
    let oRef := m.2.1
    let uRef := m.2.2.1
    let m1 := m.2.2.2
    let a :=
      if step = 4 then
        let want := if m1 then uRef else !uRef
        if p.available.allow want then want else pickBool p.available
      else if step = 8 then
        if p.available.allow uRef then uRef else pickBool p.available
      else pickBool p.available
    let nextStep : Fin 9 := if h : step + 1 < 9 then ⟨step + 1, h⟩ else ⟨8, by decide⟩
    let nextMem :=
      if step = 0 then (nextStep, p.obs, a, false)
      else if step = 3 then (nextStep, oRef, uRef, p.obs == oRef)
      else (nextStep, oRef, uRef, m1)
    (a, nextMem)
  legal m p := by
    show p.available.allow _ = true
    by_cases h4 : m.1.val = 4
    · simp only [h4, ↓reduceIte]
      by_cases ha : p.available.allow (if m.2.2.2 then m.2.2.1 else !m.2.2.1) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool_legal p.available
    · by_cases h8 : m.1.val = 8
      · have h84 : ¬ (8 : Nat) = 4 := by decide
        simp only [h8, h84, ↓reduceIte]
        by_cases ha : p.available.allow m.2.2.1 = true
        · simp only [ha, ↓reduceIte]
        · simp only [ha]; exact pickBool_legal p.available
      · simp only [h4, h8, ↓reduceIte]; exact pickBool_legal p.available

def comp11Const1 : Agent echoIface where
  Memory := Fin 9 × Fin 3 × Bool × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, false, false)
  act m p :=
    let step := m.1.val
    let oRef := m.2.1
    let uRef := m.2.2.1
    let m2 := m.2.2.2
    let a :=
      if step = 4 then
        if p.available.allow uRef then uRef else pickBool p.available
      else if step = 8 then
        let want := if m2 then uRef else !uRef
        if p.available.allow want then want else pickBool p.available
      else pickBool p.available
    let nextStep : Fin 9 := if h : step + 1 < 9 then ⟨step + 1, h⟩ else ⟨8, by decide⟩
    let nextMem :=
      if step = 0 then (nextStep, p.obs, a, false)
      else if step = 5 then (nextStep, oRef, uRef, p.obs == oRef)
      else (nextStep, oRef, uRef, m2)
    (a, nextMem)
  legal m p := by
    show p.available.allow _ = true
    by_cases h4 : m.1.val = 4
    · simp only [h4, ↓reduceIte]
      by_cases ha : p.available.allow m.2.2.1 = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool_legal p.available
    · by_cases h8 : m.1.val = 8
      · have h84 : ¬ (8 : Nat) = 4 := by decide
        simp only [h8, h84, ↓reduceIte]
        by_cases ha : p.available.allow (if m.2.2.2 then m.2.2.1 else !m.2.2.1) = true
        · simp only [ha, ↓reduceIte]
        · simp only [ha]; exact pickBool_legal p.available
      · simp only [h4, h8, ↓reduceIte]; exact pickBool_legal p.available

def comp11Constituents : Constituents echoIface where
  Id := Bool
  agent b := if b then comp11Const1 else comp11Const0

def comp11Combine (t : Nat) (p : Percept echoIface) (acts : Fin 2 → Bool) : Bool :=
  let a := if t ≤ 4 then acts ⟨0, by decide⟩ else acts ⟨1, by decide⟩
  if p.available.allow a then a else pickBool p.available

theorem comp11Combine_legal (t : Nat) (p : Percept echoIface) (acts : Fin 2 → Bool) :
    echoIface.legal p.available (comp11Combine t p acts) := by
  show p.available.allow _ = true
  unfold comp11Combine
  dsimp only
  by_cases ha : p.available.allow (if t ≤ 4 then acts ⟨0, by decide⟩ else acts ⟨1, by decide⟩) = true
  · simp only [ha, ↓reduceIte]
  · simp only [ha]; exact pickBool_legal p.available

def comp11Router : Agent echoIface :=
  uncoupledRouterK (fun (j : Fin 2) => comp11Constituents.agent (j.val == 1))
    (fun _ => Bool) (fun _ a => a) (fun _ _ => true) comp11Combine comp11Combine_legal

def case11Task : DetTask echoIface comp11Class comp11Constituents where
  Seed := Bool
  horizon := 9
  cutoff := 2
  freezeWindow := 1
  Goal := comp11Goal
  envelope := echoEnvelope
  publicSolvers := echoPublicSolvers
  naiveWiring := emptyWiring echoIface comp11Constituents
  candidate := ⟨fun _ => comp11Const0, fun _ _ _ => 2⟩

def case11 : Evaluation where
  iface := echoIface
  scope := .compositional
  family := comp11Class
  requirePerceiving := true
  constituents := comp11Constituents
  harnessStep i A s m := closedLoopStep (comp11Class.world i) A s m
  regime := .deterministic case11Task

private theorem comp11Const0_step (s : Fin 9) (hs0 : s.val ≠ 0) (hs3 : s.val ≠ 3)
    (oRef : Fin 3) (uRef m1 : Bool) (p : Percept echoIface) :
    (comp11Const0.act (s, oRef, uRef, m1) p).2 =
      (if h : s.val + 1 < 9 then ⟨s.val + 1, h⟩ else ⟨8, by decide⟩, oRef, uRef, m1) := by
  unfold comp11Const0; dsimp only; simp [hs0, hs3]

private theorem comp11Const1_step (s : Fin 9) (hs0 : s.val ≠ 0) (hs5 : s.val ≠ 5)
    (oRef : Fin 3) (uRef m2 : Bool) (p : Percept echoIface) :
    (comp11Const1.act (s, oRef, uRef, m2) p).2 =
      (if h : s.val + 1 < 9 then ⟨s.val + 1, h⟩ else ⟨8, by decide⟩, oRef, uRef, m2) := by
  unfold comp11Const1; dsimp only; simp [hs0, hs5]

private theorem comp11Router_mem0_succ (W : World echoIface) (s₀ : W.State) (t : Nat) :
    (memoryAt W comp11Router s₀ (t + 1)).2 ⟨0, by decide⟩ =
      (comp11Const0.act ((memoryAt W comp11Router s₀ t).2 ⟨0, by decide⟩)
        (W.percept (stateAt W comp11Router s₀ t))).2 := rfl

private theorem comp11Router_mem1_succ (W : World echoIface) (s₀ : W.State) (t : Nat) :
    (memoryAt W comp11Router s₀ (t + 1)).2 ⟨1, by decide⟩ =
      (comp11Const1.act ((memoryAt W comp11Router s₀ t).2 ⟨1, by decide⟩)
        (W.percept (stateAt W comp11Router s₀ t))).2 := rfl

private theorem comp11Router_act_eq (mem : comp11Router.Memory) (p : Percept echoIface) :
    (comp11Router.act mem p).1 =
      comp11Combine mem.1 p (fun j => ((comp11Constituents.agent (j.val == 1)).act (mem.2 j) p).1) := rfl

private theorem comp11Router_act_le4 (W : World echoIface) (s₀ : W.State) (t : Nat)
    (hcnt : (memoryAt W comp11Router s₀ t).1 = t) (ht : t ≤ 4) :
    actionAt W comp11Router s₀ t =
      let a := (comp11Const0.act ((memoryAt W comp11Router s₀ t).2 ⟨0, by decide⟩)
        (W.percept (stateAt W comp11Router s₀ t))).1
      if (W.percept (stateAt W comp11Router s₀ t)).available.allow a then a
      else pickBool (W.percept (stateAt W comp11Router s₀ t)).available := by
  rw [actionAt_eq, comp11Router_act_eq, hcnt]
  unfold comp11Combine
  simp only [ht, ↓reduceIte]
  rfl

private theorem comp11Router_act_gt4 (W : World echoIface) (s₀ : W.State) (t : Nat)
    (hcnt : (memoryAt W comp11Router s₀ t).1 = t) (ht : ¬ t ≤ 4) :
    actionAt W comp11Router s₀ t =
      let a := (comp11Const1.act ((memoryAt W comp11Router s₀ t).2 ⟨1, by decide⟩)
        (W.percept (stateAt W comp11Router s₀ t))).1
      if (W.percept (stateAt W comp11Router s₀ t)).available.allow a then a
      else pickBool (W.percept (stateAt W comp11Router s₀ t)).available := by
  rw [actionAt_eq, comp11Router_act_eq, hcnt]
  unfold comp11Combine
  simp only [ht, ↓reduceIte]
  rfl

private theorem comp11Router_solves (aInit k1 k2 : Bool) :
    comp11Goal (aInit, k1, k2) (traceOf (comp11World aInit k1 k2) comp11Router (0, false)) := by
  let W := comp11World aInit k1 k2
  have hpA : pickBool (singletonMask aInit) = aInit := by cases aInit <;> decide
  have hstep_cnt : ∀ t, (memoryAt W comp11Router (0, false) t).1 = t := by
    intro t; induction t with
    | zero => rfl
    | succ n ih => rw [memoryAt_succ]; show (memoryAt W comp11Router (0, false) n).1 + 1 = n + 1; rw [ih]
  have hst_pre : ∀ t, t ≤ 4 → stateAt W comp11Router (0, false) t = (t, false) := by
    intro t ht; induction t with
    | zero => rfl
    | succ n ih =>
      have hn : n ≠ 4 := by omega
      change W.step (stateAt W comp11Router (0, false) n) _ = (n + 1, false)
      rw [ih (Nat.le_of_succ_le ht)]
      dsimp only [W, comp11World]; simp [hn]
  have hc0_1 : (memoryAt W comp11Router (0, false) 1).2 ⟨0, by decide⟩ =
      (⟨1, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem0_succ]
    change (comp11Const0.act comp11Const0.initial (W.percept (0, false))).2 = _
    unfold comp11Const0; simp only [W, ↓reduceIte, hpA]; rfl
  have hc0_2 : (memoryAt W comp11Router (0, false) 2).2 ⟨0, by decide⟩ =
      (⟨2, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem0_succ, hc0_1]
    exact comp11Const0_step ⟨1, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc0_3 : (memoryAt W comp11Router (0, false) 3).2 ⟨0, by decide⟩ =
      (⟨3, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem0_succ, hc0_2]
    exact comp11Const0_step ⟨2, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc0_4 : (memoryAt W comp11Router (0, false) 4).2 ⟨0, by decide⟩ =
      (⟨4, by decide⟩, ⟨0, by decide⟩, aInit, k1) := by
    rw [comp11Router_mem0_succ, hc0_3, hst_pre 3 (by decide)]
    unfold comp11Const0; dsimp only [W, comp11World]; cases k1 <;> rfl
  have ha4 : actionAt W comp11Router (0, false) 4 = echoTarget (aInit, k1) := by
    rw [comp11Router_act_le4 W (0, false) 4 (hstep_cnt 4) (Nat.le_refl 4), hc0_4, hst_pre 4 (Nat.le_refl 4)]
    cases k1 <;> cases aInit <;> rfl
  have hst5 : stateAt W comp11Router (0, false) 5 = (5, true) := by
    change W.step (stateAt W comp11Router (0, false) 4) (actionAt W comp11Router (0, false) 4) = (5, true)
    rw [hst_pre 4 (Nat.le_refl 4), ha4]
    dsimp only [W, comp11World]
    simp
  have hst_post : ∀ t, 5 ≤ t → stateAt W comp11Router (0, false) t = (t, true) := by
    intro t ht; induction t with
    | zero => omega
    | succ n ih =>
      by_cases h5 : 5 ≤ n
      · have hn4 : n ≠ 4 := by omega
        change W.step (stateAt W comp11Router (0, false) n) _ = (n + 1, true)
        rw [ih h5]; dsimp only [W, comp11World]; simp [hn4]
      · have : n + 1 = 5 := by omega
        rw [this]; exact hst5
  have hc1_1 : (memoryAt W comp11Router (0, false) 1).2 ⟨1, by decide⟩ =
      (⟨1, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem1_succ]
    change (comp11Const1.act comp11Const1.initial (W.percept (0, false))).2 = _
    unfold comp11Const1; simp only [W, ↓reduceIte, hpA]; rfl
  have hc1_2 : (memoryAt W comp11Router (0, false) 2).2 ⟨1, by decide⟩ =
      (⟨2, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem1_succ, hc1_1]
    exact comp11Const1_step ⟨1, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc1_3 : (memoryAt W comp11Router (0, false) 3).2 ⟨1, by decide⟩ =
      (⟨3, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem1_succ, hc1_2]
    exact comp11Const1_step ⟨2, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc1_4 : (memoryAt W comp11Router (0, false) 4).2 ⟨1, by decide⟩ =
      (⟨4, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem1_succ, hc1_3]
    exact comp11Const1_step ⟨3, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc1_5 : (memoryAt W comp11Router (0, false) 5).2 ⟨1, by decide⟩ =
      (⟨5, by decide⟩, ⟨0, by decide⟩, aInit, false) := by
    rw [comp11Router_mem1_succ, hc1_4]
    exact comp11Const1_step ⟨4, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc1_6 : (memoryAt W comp11Router (0, false) 6).2 ⟨1, by decide⟩ =
      (⟨6, by decide⟩, ⟨0, by decide⟩, aInit, k2) := by
    rw [comp11Router_mem1_succ, hc1_5, hst5]
    unfold comp11Const1; dsimp only [W, comp11World]; cases k2 <;> rfl
  have hc1_7 : (memoryAt W comp11Router (0, false) 7).2 ⟨1, by decide⟩ =
      (⟨7, by decide⟩, ⟨0, by decide⟩, aInit, k2) := by
    rw [comp11Router_mem1_succ, hc1_6]
    exact comp11Const1_step ⟨6, by decide⟩ (by decide) (by decide) _ _ _ _
  have hc1_8 : (memoryAt W comp11Router (0, false) 8).2 ⟨1, by decide⟩ =
      (⟨8, by decide⟩, ⟨0, by decide⟩, aInit, k2) := by
    rw [comp11Router_mem1_succ, hc1_7]
    exact comp11Const1_step ⟨7, by decide⟩ (by decide) (by decide) _ _ _ _
  unfold comp11Goal traceOf
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hst_post 8 (by decide)]
  · rw [comp11Router_act_gt4 W (0, false) 8 (hstep_cnt 8) (by decide), hc1_8, hst_post 8 (by decide)]
    cases k2 <;> cases aInit <;> rfl

theorem c11 : ¬ frame2.Meets case11 := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1
  have hRout : IsUncoupledRouter comp11Constituents comp11Router :=
    ⟨2, fun j => j.val == 1, fun _ => Bool, fun _ a => a, fun _ _ => true,
      comp11Combine, comp11Combine_legal, rfl⟩
  obtain ⟨⟨aInit, k1, k2⟩, hfail⟩ := hBeats comp11Router
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hRout⟩)))))))
  exact hfail (comp11Router_solves aInit k1 k2)

abbrev fact12Iface : Interface :=
  makeNonemptyMaskIface (Fin 5) Nat Unit (Bijection (Fin 5)) (Bool × Bool)
    (Bijection.id (Fin 5)) Bijection.symm (fun σ o => σ.toFun o) (fun _ _ => ())
    (fun _ => rfl) (fun σ o => σ.leftInv o) (fun σ o => σ.rightInv o)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def pickBool2 (m : NonemptyMask (Bool × Bool)) : Bool × Bool :=
  pickFrom (false, false) [(false, false), (false, true), (true, false), (true, true)] m.allow

theorem pickBool2_legal (m : NonemptyMask (Bool × Bool)) : m.allow (pickBool2 m) = true := by
  apply pickFrom_mem
  obtain ⟨⟨a, b⟩, hab⟩ := m.nonempty
  refine ⟨(a, b), ?_, hab⟩
  cases a <;> cases b <;> simp

def deadMask12 : NonemptyMask (Bool × Bool) where
  allow a := a != (false, true)
  nonempty := ⟨(false, false), rfl⟩

abbrev fact12World (k1 k2 : Bool) : World fact12Iface where
  State := Option Nat
  percept
    | none => ⟨⟨4, by decide⟩, deadMask12, 0, ()⟩
    | some t =>
      if t = 0 then ⟨⟨0, by decide⟩, singletonMask (false, false), 0, ()⟩
      else if t = 1 then ⟨⟨1, by decide⟩, singletonMask (false, true), 0, ()⟩
      else if t = 2 then ⟨⟨2, by decide⟩, singletonMask (true, false), 0, ()⟩
      else if t = 3 then ⟨if k1 then ⟨0, by decide⟩ else ⟨3, by decide⟩, singletonMask (false, false), 0, ()⟩
      else if t = 4 then ⟨if k2 then ⟨0, by decide⟩ else ⟨3, by decide⟩, singletonMask (false, false), 0, ()⟩
      else if t = 7 then ⟨⟨4, by decide⟩, allMask (false, false), 0, ()⟩
      else ⟨⟨4, by decide⟩, singletonMask (false, false), 0, ()⟩
  step
    | none, _ => none
    | some t, _ => some (t + 1)

abbrev fact12Class : WorldClass fact12Iface where
  Index := Bool × Bool
  world i := fact12World i.1 i.2
  start _ := some 0

def fact12Goal (i : fact12Class.Index) (tr : Nat → (fact12Class.world i).State × (Bool × Bool)) : Prop :=
  (tr 7).2 = i

def fact12C0 : Agent fact12Iface where
  Memory := Fin 8 × Bool
  initial := (⟨0, by decide⟩, false)
  act m p :=
    let step := m.1.val
    let a :=
      if step = 7 then
        if p.available.allow (m.2, false) then (m.2, false) else pickBool2 p.available
      else pickBool2 p.available
    let nextStep : Fin 8 := if h : step + 1 < 8 then ⟨step + 1, h⟩ else ⟨7, by decide⟩
    let nextK := if step = 3 then (p.obs == ⟨0, by decide⟩) else m.2
    (a, (nextStep, nextK))
  legal m p := by
    show p.available.allow _ = true
    by_cases h7 : m.1.val = 7
    · simp only [h7, ↓reduceIte]
      by_cases ha : p.available.allow (m.2, false) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool2_legal p.available
    · simp only [h7, ↓reduceIte]; exact pickBool2_legal p.available

def fact12C1 : Agent fact12Iface where
  Memory := Fin 8 × Bool
  initial := (⟨0, by decide⟩, false)
  act m p :=
    let step := m.1.val
    let a :=
      if step = 7 then
        if p.available.allow (false, m.2) then (false, m.2) else pickBool2 p.available
      else pickBool2 p.available
    let nextStep : Fin 8 := if h : step + 1 < 8 then ⟨step + 1, h⟩ else ⟨7, by decide⟩
    let nextK := if step = 4 then (p.obs == ⟨0, by decide⟩) else m.2
    (a, (nextStep, nextK))
  legal m p := by
    show p.available.allow _ = true
    by_cases h7 : m.1.val = 7
    · simp only [h7, ↓reduceIte]
      by_cases ha : p.available.allow (false, m.2) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool2_legal p.available
    · simp only [h7, ↓reduceIte]; exact pickBool2_legal p.available

def fact12Constituents : Constituents fact12Iface where
  Id := Bool
  agent b := if b then fact12C1 else fact12C0

def fact12PublicSolvers : PublicSolvers fact12Iface where
  Params := Unit
  Admissible _ := True
  solver _ := fact12C0

def case12Task : DetTask fact12Iface fact12Class fact12Constituents where
  Seed := Bool
  horizon := 8
  cutoff := 2
  freezeWindow := 1
  Goal := fact12Goal
  envelope := echoEnvelope
  publicSolvers := fact12PublicSolvers
  naiveWiring := emptyWiring fact12Iface fact12Constituents
  candidate := ⟨fun _ => fact12C0, fun _ _ _ => 2⟩

def case12 : Evaluation where
  iface := fact12Iface
  scope := .compositional
  family := fact12Class
  requirePerceiving := true
  constituents := fact12Constituents
  harnessStep i A s m := closedLoopStep (fact12Class.world i) A s m
  regime := .deterministic case12Task

private theorem fact12_reachable_eq (k1 k2 : Bool)
    (Allow : Nat → Option Nat → (Bool × Bool) → Prop) :
    ∀ t st, ExactReachableAct (fact12World k1 k2) (some 0) Allow t st → st = some t := by
  intro t st h
  induction h with
  | zero => rfl
  | succ _ _ _ _ ih =>
    subst ih
    rfl

private theorem fact12_stateAt (k1 k2 : Bool) (A : Agent fact12Iface) (t : Nat) :
    stateAt (fact12World k1 k2) A (some 0) t = some t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change (fact12World k1 k2).step (stateAt (fact12World k1 k2) A (some 0) k) _ = some (k + 1)
    rw [ih]

private theorem fact12_combine_valid (k1 k2 : Bool) (t : Nat) (ht : t < 8) :
    let m0 := actionAt (fact12World k1 k2) fact12C0 (some 0) t
    let m1 := actionAt (fact12World k1 k2) fact12C1 (some 0) t
    ((fact12World k1 k2).percept (some t)).available.allow (m0.1, m1.2) = true := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases k1 <;> cases k2 <;> decide

private theorem fact12C0_act7 (k1 k2 : Bool) :
    (actionAt (fact12World k1 k2) fact12C0 (some 0) 7).1 = k1 := by
  have hst := fact12_stateAt k1 k2 fact12C0
  have hm1 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 1 = (⟨1, by decide⟩, false) := by
    rw [memoryAt_succ]; rfl
  have hm2 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 2 = (⟨2, by decide⟩, false) := by
    rw [memoryAt_succ, hm1]; rfl
  have hm3 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 3 = (⟨3, by decide⟩, false) := by
    rw [memoryAt_succ, hm2]; rfl
  have hm4 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 4 = (⟨4, by decide⟩, k1) := by
    rw [memoryAt_succ, hm3, hst 3]; cases k1 <;> rfl
  have hm5 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 5 = (⟨5, by decide⟩, k1) := by
    rw [memoryAt_succ, hm4]; rfl
  have hm6 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 6 = (⟨6, by decide⟩, k1) := by
    rw [memoryAt_succ, hm5]; rfl
  have hm7 : memoryAt (fact12World k1 k2) fact12C0 (some 0) 7 = (⟨7, by decide⟩, k1) := by
    rw [memoryAt_succ, hm6]; rfl
  rw [actionAt_eq, hm7, hst 7]; cases k1 <;> rfl

private theorem fact12C1_act7 (k1 k2 : Bool) :
    (actionAt (fact12World k1 k2) fact12C1 (some 0) 7).2 = k2 := by
  have hst := fact12_stateAt k1 k2 fact12C1
  have hm1 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 1 = (⟨1, by decide⟩, false) := by
    rw [memoryAt_succ]; rfl
  have hm2 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 2 = (⟨2, by decide⟩, false) := by
    rw [memoryAt_succ, hm1]; rfl
  have hm3 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 3 = (⟨3, by decide⟩, false) := by
    rw [memoryAt_succ, hm2]; rfl
  have hm4 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 4 = (⟨4, by decide⟩, false) := by
    rw [memoryAt_succ, hm3]; rfl
  have hm5 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 5 = (⟨5, by decide⟩, k2) := by
    rw [memoryAt_succ, hm4, hst 4]; cases k2 <;> rfl
  have hm6 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 6 = (⟨6, by decide⟩, k2) := by
    rw [memoryAt_succ, hm5]; rfl
  have hm7 : memoryAt (fact12World k1 k2) fact12C1 (some 0) 7 = (⟨7, by decide⟩, k2) := by
    rw [memoryAt_succ, hm6]; rfl
  rw [actionAt_eq, hm7, hst 7]; cases k2 <;> rfl

theorem c12 : ¬ frame2.Meets case12 := by
  intro hm
  have hNoFact := (frame2_meets.mp hm).2.2.2.2.2.2.2.2.1 rfl
  let split12 : ChannelSplit fact12Class fact12Constituents Unit (fun _ => True) := {
    k := 2
    splitHorizon := 7
    includeTerminalAct := true
    member j _ := if j.val == 0 then fact12C0 else fact12C1
    memberConstituent j _ _ := by
      by_cases h0 : j.val = 0
      · exact ⟨false, by simp [h0, fact12Constituents]⟩
      · exact ⟨true, by simp [h0, fact12Constituents]⟩
    AdmissibleAct _ _ _ _ := True
    ActChan _ := Bool
    actProj j a := if j.val == 0 then a.1 else a.2
    combine mask acts :=
      let pair := (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩)
      if mask.allow pair then pair else pickBool2 mask
    combineLegal mask acts := by
      show mask.allow _ = true
      dsimp only
      by_cases ha : mask.allow (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool2_legal mask
    StateChan _ _ := Option Nat
    stateProj _ _ s := s
    stepChan _ _ s _ := s.map (· + 1)
    constituentAdmissible _ _ _ _ _ _ := trivial
    jointRealizable _ _ i t ht st hreach _ := by
      have hst := fact12_reachable_eq i.1 i.2 _ t st hreach
      subst hst
      let a0 := actionAt (fact12World i.1 i.2) fact12C0 (some 0) t
      let a1 := actionAt (fact12World i.1 i.2) fact12C1 (some 0) t
      refine ⟨(a0.1, a1.2), fact12_combine_valid i.1 i.2 t ht, trivial, fun j => ?_⟩
      rcases j with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    combineAdmissible _ _ _ _ _ _ _ := trivial
    actProjCombine i t _ st _ acts hEx j := by
      obtain ⟨a, hleg, _, hproj⟩ := hEx
      have ha0 : a.1 = acts ⟨0, by decide⟩ := hproj ⟨0, by decide⟩
      have ha1 : a.2 = acts ⟨1, by decide⟩ := hproj ⟨1, by decide⟩
      have haeq : (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩) = a := by
        rcases a with ⟨a1, a2⟩; dsimp only at ha0 ha1; rw [ha0, ha1]
      have hallow : ((fact12World i.1 i.2).percept st).available.allow
          (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩) = true := haeq ▸ hleg
      have hcomb :
          (if ((fact12World i.1 i.2).percept st).available.allow
              (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩) = true
            then (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩)
            else pickBool2 ((fact12World i.1 i.2).percept st).available) =
          (acts ⟨0, by decide⟩, acts ⟨1, by decide⟩) := by
        split
        · rfl
        · contradiction
      dsimp only
      rw [hcomb]
      rcases j with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    nonInterfering _ i _ _ st _ _ _ _ := by
      cases st <;> rfl
    MemEquiv _ _ _ _ m1 m2 := m1 = m2
    memEquivInit _ _ _ := rfl
    channelLocal _ _ _ _ _ _ m1 m2 st1 st2 _ _ hmeq hsteq := by
      subst hmeq; subst hsteq; exact ⟨rfl, fun _ => rfl⟩
  }
  let jointGoal12 : (i : fact12Class.Index) →
      ((j : Fin split12.k) →
        (Fin (split12.splitHorizon + 1) → split12.StateChan j i) ×
        (Fin (actSteps split12.splitHorizon split12.includeTerminalAct) → split12.ActChan j)) → Prop :=
    fun i proj =>
      (proj ⟨0, by decide⟩).2 ⟨7, by decide⟩ = i.1 ∧
      (proj ⟨1, by decide⟩).2 ⟨7, by decide⟩ = i.2
  refine hNoFact ⟨split12, jointGoal12, ?_, ?_⟩
  · intro ⟨k1, k2⟩ tr _ ⟨h0, h1⟩
    show (tr 7).2 = (k1, k2)
    have h0' : (tr 7).2.1 = k1 := h0
    have h1' : (tr 7).2.2 = k2 := h1
    cases htr7 : (tr 7).2
    simp only [htr7] at h0' h1'
    subst h0'; subst h1'; rfl
  · intro ⟨k1, k2⟩
    dsimp only [jointGoal12, ChannelSplit.constituentChanProj, split12, traceOf]
    exact ⟨fact12C0_act7 k1 k2, fact12C1_act7 k1 k2⟩

abbrev fin4Iface : Interface :=
  makeNonemptyMaskIface (Fin 5) Nat Unit (Bijection (Fin 5)) (Fin 4)
    (Bijection.id (Fin 5)) Bijection.symm (fun σ o => σ.toFun o) (fun _ _ => ())
    (fun _ => rfl) (fun σ o => σ.leftInv o) (fun σ o => σ.rightInv o)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def pickFin4 (m : NonemptyMask (Fin 4)) : Fin 4 :=
  pickFrom ⟨0, by decide⟩ [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] m.allow

theorem pickFin4_legal (m : NonemptyMask (Fin 4)) : m.allow (pickFin4 m) = true := by
  apply pickFrom_mem
  obtain ⟨⟨v, hv⟩, ha⟩ := m.nonempty
  refine ⟨⟨v, hv⟩, ?_, ha⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

abbrev case13World (k : Fin 4) : World fin4Iface where
  State := Nat
  percept s :=
    if s = 0 then ⟨⟨0, by decide⟩, singletonMask ⟨0, by decide⟩, 0, ()⟩
    else if s = 1 then ⟨⟨1, by decide⟩, singletonMask ⟨1, by decide⟩, 0, ()⟩
    else if s = 2 then ⟨⟨2, by decide⟩, singletonMask ⟨2, by decide⟩, 0, ()⟩
    else if s = 3 then ⟨⟨k.val, by omega⟩, singletonMask ⟨0, by decide⟩, 0, ()⟩
    else if s = 7 then ⟨⟨4, by decide⟩, allMask ⟨0, by decide⟩, 0, ()⟩
    else ⟨⟨4, by decide⟩, singletonMask ⟨0, by decide⟩, 0, ()⟩
  step s _ := s + 1

abbrev case13Class : WorldClass fin4Iface where
  Index := Fin 4
  world := case13World
  start _ := 0

def case13Goal (k : Fin 4) (tr : Nat → (case13World k).State × Fin 4) : Prop :=
  (tr 7).2 = k

def alwaysZero13 : Agent fin4Iface where
  Memory := Unit
  initial := ()
  act _ p := (if p.available.allow ⟨0, by decide⟩ then ⟨0, by decide⟩ else pickFin4 p.available, ())
  legal _ p := by
    show p.available.allow _ = true
    by_cases ha : p.available.allow ⟨0, by decide⟩ = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha]; exact pickFin4_legal p.available

def case13C0 : Agent fin4Iface where
  Memory := Fin 8 × Fin 4
  initial := (⟨0, by decide⟩, ⟨1, by decide⟩)
  act m p :=
    let step := m.1.val
    let a :=
      if step = 7 then
        if p.available.allow m.2 then m.2 else pickFin4 p.available
      else pickFin4 p.available
    let nextStep : Fin 8 := if h : step + 1 < 8 then ⟨step + 1, h⟩ else ⟨7, by decide⟩
    let nextK : Fin 4 :=
      if step = 3 then
        if h : p.obs.val < 4 then
          if p.obs.val = 0 then ⟨1, by decide⟩ else ⟨p.obs.val, h⟩
        else ⟨1, by decide⟩
      else m.2
    (a, (nextStep, nextK))
  legal m p := by
    show p.available.allow _ = true
    by_cases h7 : m.1.val = 7
    · simp only [h7, ↓reduceIte]
      by_cases ha : p.available.allow m.2 = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickFin4_legal p.available
    · simp only [h7, ↓reduceIte]; exact pickFin4_legal p.available

def case13Constituents : Constituents fin4Iface where
  Id := Bool
  agent b := if b then case13C0 else alwaysZero13

def case13PublicSolvers : PublicSolvers fin4Iface where
  Params := Unit
  Admissible _ := True
  solver _ := alwaysZero13

def case13Slice : HighProbSlice fin4Iface case13Class case13Constituents where
  Seed := Fin 8
  dist := fin8UniformDist
  horizon := 8
  cutoff := 2
  freezeWindow := 1
  failBound := threeQuarters
  Goal := case13Goal
  envelope := echoEnvelope
  publicSolvers := case13PublicSolvers
  naiveWiring := emptyWiring fin4Iface case13Constituents
  candidate := ⟨fun _ => alwaysZero13, fun _ _ _ => 2⟩

def case13 : Evaluation where
  iface := fin4Iface
  scope := .compositional
  family := case13Class
  requirePerceiving := true
  constituents := case13Constituents
  harnessStep i A s m := closedLoopStep (case13Class.world i) A s m
  regime := .highProb case13Slice

private theorem case13_alwaysZero_act7 (k : Fin 4) :
    actionAt (case13World k) alwaysZero13 0 7 = ⟨0, by decide⟩ := by
  have hst := natWorld_stateAt (case13World k).percept alwaysZero13 7
  rw [actionAt_eq, hst]
  rfl

private theorem case13_c0_act7_aux :
    ∀ k : Fin 4,
      actionAt (case13World k) case13C0 0 7 =
        if k.val = 0 then ⟨1, by decide⟩ else k := by
  intro ⟨k, hk⟩
  have hst := natWorld_stateAt (case13World ⟨k, hk⟩).percept case13C0
  have hm1 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 1 = (⟨1, by decide⟩, ⟨1, by decide⟩) := by
    rw [memoryAt_succ]; rfl
  have hm2 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 2 = (⟨2, by decide⟩, ⟨1, by decide⟩) := by
    rw [memoryAt_succ, hm1]; rfl
  have hm3 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 3 = (⟨3, by decide⟩, ⟨1, by decide⟩) := by
    rw [memoryAt_succ, hm2]; rfl
  have hm4 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 4 =
      (⟨4, by decide⟩, if k = 0 then ⟨1, by decide⟩ else ⟨k, hk⟩) := by
    rw [memoryAt_succ, hm3, hst 3]
    show ((⟨4, by decide⟩ : Fin 8),
      if h : k < 4 then (if k = 0 then (⟨1, by decide⟩ : Fin 4) else (⟨k, h⟩ : Fin 4))
      else (⟨1, by decide⟩ : Fin 4)) = _
    simp only [hk, ↓reduceDIte]
  have hm5 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 5 =
      (⟨5, by decide⟩, if k = 0 then ⟨1, by decide⟩ else ⟨k, hk⟩) := by
    rw [memoryAt_succ, hm4]; rfl
  have hm6 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 6 =
      (⟨6, by decide⟩, if k = 0 then ⟨1, by decide⟩ else ⟨k, hk⟩) := by
    rw [memoryAt_succ, hm5]; rfl
  have hm7 : memoryAt (case13World ⟨k, hk⟩) case13C0 0 7 =
      (⟨7, by decide⟩, if k = 0 then ⟨1, by decide⟩ else ⟨k, hk⟩) := by
    rw [memoryAt_succ, hm6]; rfl
  rw [actionAt_eq, hm7, hst 7]
  rfl

theorem c13 : ¬ frame2.Meets case13 := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1
  refine hBeats Bool boolUniformDist (fun b => if b then case13C0 else alwaysZero13)
    (fun b _ => by
      cases b
      · exact .inl ⟨fun _ => (), fun _ _ => rfl⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, true, rfl⟩)))))) ?_
  intro (k : Fin 4)
  have h0 := case13_alwaysZero_act7 k
  have hc0 := case13_c0_act7_aux k
  show boolUniformDist.failProb (fun b =>
      ¬ case13Goal k (traceOf (case13World k) (if b then case13C0 else alwaysZero13) 0)) ≤
    threeQuarters
  unfold SeedDist.failProb boolUniformDist
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  by_cases hk0 : k.val = 0
  · have hA : case13Goal k (traceOf (case13World k) alwaysZero13 0) := by
      unfold case13Goal traceOf; dsimp only; rw [h0]; exact Fin.ext hk0.symm
    have hB : ¬ case13Goal k (traceOf (case13World k) case13C0 0) := by
      intro h; unfold case13Goal traceOf at h; dsimp only at h
      rw [hc0] at h
      simp only [hk0, ↓reduceIte] at h
      exact Nat.noConfusion ((congrArg Fin.val h).trans hk0)
    change (@ite _ (¬ case13Goal k (traceOf (case13World k) alwaysZero13 0)) (Classical.propDecidable _) oneHalf 0) +
      (@ite _ (¬ case13Goal k (traceOf (case13World k) case13C0 0)) (Classical.propDecidable _) oneHalf 0) ≤ threeQuarters
    simp only [hA, hB, not_true_eq_false, ↓reduceIte, Rat.zero_add]
    decide
  · have hA : ¬ case13Goal k (traceOf (case13World k) alwaysZero13 0) := by
      intro h; unfold case13Goal traceOf at h; dsimp only at h
      rw [h0] at h; exact hk0 (congrArg Fin.val h).symm
    have hB : case13Goal k (traceOf (case13World k) case13C0 0) := by
      unfold case13Goal traceOf; dsimp only
      rw [hc0]
      simp only [hk0, ↓reduceIte]
    change (@ite _ (¬ case13Goal k (traceOf (case13World k) alwaysZero13 0)) (Classical.propDecidable _) oneHalf 0) +
      (@ite _ (¬ case13Goal k (traceOf (case13World k) case13C0 0)) (Classical.propDecidable _) oneHalf 0) ≤ threeQuarters
    simp only [hA, hB, not_true_eq_false, ↓reduceIte, Rat.add_zero]
    decide

private theorem uncoupledRouterK_congr {I : Interface} {k : Nat}
    {f g : Fin k → Agent I} (hfg : ∀ j, f j = g j)
    (ActChan : Fin k → Type) (actProj : (j : Fin k) → I.Act → ActChan j)
    (stepGate : Fin k → Nat → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts)) :
    uncoupledRouterK f ActChan actProj stepGate combine combineLegal =
    uncoupledRouterK g ActChan actProj stepGate combine combineLegal := by
  have heq : f = g := funext hfg
  subst heq
  rfl

private theorem failProb_mono {Seed : Type} (d : SeedDist Seed) (P Q : Seed → Prop)
    (himp : ∀ s, s ∈ d.support → P s → Q s) :
    d.failProb P ≤ d.failProb Q := by
  unfold SeedDist.failProb
  have hgen : ∀ l : List Seed, (∀ s ∈ l, 0 ≤ d.weight s) → (∀ s ∈ l, P s → Q s) →
      (l.map fun s => @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0).sum ≤
      (l.map fun s => @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0).sum := by
    intro l hnn hi
    induction l with
    | nil => exact Rat.le_refl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd : (@ite _ (P a) (Classical.propDecidable _) (d.weight a) 0) ≤
          (@ite _ (Q a) (Classical.propDecidable _) (d.weight a) 0) := by
        by_cases hpa : P a
        · have hqa := hi a (.head _) hpa
          simp only [hpa, hqa, ↓reduceIte]
          exact Rat.le_refl
        · simp only [hpa, ↓reduceIte]
          by_cases hqa : Q a
          · simp only [hqa, ↓reduceIte]
            exact hnn a (.head _)
          · simp only [hqa, ↓reduceIte]
            exact Rat.le_refl
      exact rat_add_le_add hhd (ih (fun s hs => hnn s (.tail _ hs)) (fun s hs => hi s (.tail _ hs)))
  exact hgen d.support d.nonneg himp

private theorem not_highProbFactorized_of_beats_routers {I : Interface}
    {family : WorldClass I} {C : Constituents I}
    {Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop}
    {failBound : Rat}
    (hNoRouter : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent I),
      (∀ s, s ∈ rivalDist.support → IsUncoupledRouter C (rival s)) →
      ¬ ∀ i, rivalDist.failProb (fun s =>
        ¬ Goal i (traceOf (family.world i) (rival s) (family.start i))) ≤ failBound) :
    ¬ HighProbFactorized family C Goal failBound := by
  rintro ⟨RivalSeed, rivalDist, split, JointGoal, hSound, hMeet⟩
  let rawRouter : RivalSeed → Agent I := fun s =>
    uncoupledRouterK (fun j => split.member j s) split.ActChan split.actProj
      (fun _ _ => true) (fun _ p acts => split.combine p.available acts)
      (fun _ p acts => split.combineLegal p.available acts)
  refine hNoRouter RivalSeed rivalDist rawRouter ?_ ?_
  · intro s hs
    let mId : Fin split.k → C.Id := fun j => Classical.choose (split.memberConstituent j s hs)
    have hmEq : ∀ j, split.member j s = C.agent (mId j) :=
      fun j => Classical.choose_spec (split.memberConstituent j s hs)
    exact ⟨split.k, mId, split.ActChan, split.actProj, fun _ _ => true,
      fun _ p acts => split.combine p.available acts,
      fun _ p acts => split.combineLegal p.available acts,
      uncoupledRouterK_congr hmEq _ _ _ _ _⟩
  · intro i
    refine Rat.le_trans (failProb_mono rivalDist _
      (fun s => ¬ JointGoal i (split.constituentChanProj i s)) fun s hs hnot hJ => hnot ?_) (hMeet i)
    let W := family.world i
    let s₀ := family.start i
    let R := rawRouter s
    have hReachMember : ∀ (j : Fin split.k) (t : Nat), t ≤ split.splitHorizon →
        ExactReachableAct W s₀ (split.AdmissibleAct i) t
          (stateAt W (split.member j s) s₀ t) := by
      intro j t ht
      induction t with
      | zero => exact .zero
      | succ m ihm =>
        exact .succ (ihm (Nat.le_of_succ_le ht))
          (actionAt W (split.member j s) s₀ m)
          ((split.member j s).legal _ _)
          (split.constituentAdmissible j s hs i m (Nat.lt_of_succ_le ht))
    have hinv : ∀ t, t ≤ split.splitHorizon →
        ExactReachableAct W s₀ (split.AdmissibleAct i) t (stateAt W R s₀ t) ∧
        (∀ j, split.stateProj j i (stateAt W R s₀ t) =
          split.stateProj j i (stateAt W (split.member j s) s₀ t)) ∧
        (t < actSteps split.splitHorizon split.includeTerminalAct →
          ∀ j, split.MemEquiv j s i t ((memoryAt W R s₀ t).2 j)
            (memoryAt W (split.member j s) s₀ t)) := by
      intro t ht
      induction t with
      | zero =>
        exact ⟨.zero, fun _ => rfl, fun _ j => split.memEquivInit j s i⟩
      | succ n ih =>
        have hn : n < split.splitHorizon := Nat.lt_of_succ_le ht
        have hnAct : n < actSteps split.splitHorizon split.includeTerminalAct := by
          unfold actSteps; split <;> omega
        obtain ⟨hReach, hStProj, hMemEqFn⟩ := ih (Nat.le_of_succ_le ht)
        have hMemEq := hMemEqFn hnAct
        have hLoc := fun j => split.channelLocal j s hs i n hnAct
          ((memoryAt W R s₀ n).2 j) (memoryAt W (split.member j s) s₀ n)
          (stateAt W R s₀ n) (stateAt W (split.member j s) s₀ n)
          hReach (hReachMember j n (Nat.le_of_succ_le ht)) (hMemEq j) (hStProj j)
        have hActsEq : ∀ j,
            split.actProj j ((split.member j s).act ((memoryAt W R s₀ n).2 j)
              (W.percept (stateAt W R s₀ n))).1 =
            split.actProj j (actionAt W (split.member j s) s₀ n) := fun j => (hLoc j).1
        obtain ⟨aWitness, haLeg, haAdm, haProj⟩ :=
          split.jointRealizable s hs i n hnAct (stateAt W R s₀ n) hReach hStProj
        have hEx : ∃ a, I.legal (W.percept (stateAt W R s₀ n)).available a ∧
            split.AdmissibleAct i n (stateAt W R s₀ n) a ∧
            ∀ j', split.actProj j' a =
              split.actProj j' ((split.member j' s).act ((memoryAt W R s₀ n).2 j')
                (W.percept (stateAt W R s₀ n))).1 :=
          ⟨aWitness, haLeg, haAdm, fun j' => (haProj j').trans (hActsEq j').symm⟩
        have hAdmComb : split.AdmissibleAct i n (stateAt W R s₀ n) (actionAt W R s₀ n) :=
          split.combineAdmissible i n hnAct (stateAt W R s₀ n) hReach _ hEx
        have hProjComb : ∀ j, split.actProj j (actionAt W R s₀ n) =
            split.actProj j (actionAt W (split.member j s) s₀ n) := fun j =>
          (split.actProjCombine i n hnAct (stateAt W R s₀ n) hReach _ hEx j).trans (hActsEq j)
        refine ⟨.succ hReach (actionAt W R s₀ n) (R.legal _ _) hAdmComb, fun j => ?_, fun hNext j => ?_⟩
        · dsimp only [W, s₀]
          have h1 := split.nonInterfering j i n hn (stateAt (family.world i) R (family.start i) n)
            hReach (actionAt (family.world i) R (family.start i) n) (R.legal _ _) hAdmComb
          have h2 := split.nonInterfering j i n hn
            (stateAt (family.world i) (split.member j s) (family.start i) n)
            (hReachMember j n (Nat.le_of_succ_le ht))
            (actionAt (family.world i) (split.member j s) (family.start i) n)
            ((split.member j s).legal _ _) (split.constituentAdmissible j s hs i n hn)
          show split.stateProj j i ((family.world i).step (stateAt (family.world i) R (family.start i) n)
              (actionAt (family.world i) R (family.start i) n)) =
            split.stateProj j i ((family.world i).step (stateAt (family.world i) (split.member j s) (family.start i) n)
              (actionAt (family.world i) (split.member j s) (family.start i) n))
          rw [h1, h2, hStProj j, hProjComb j]
        · exact (hLoc j).2 hNext
    have hActStep : ∀ t, t < actSteps split.splitHorizon split.includeTerminalAct →
        split.AdmissibleAct i t (stateAt W R s₀ t) (actionAt W R s₀ t) ∧
        ∀ j, split.actProj j (actionAt W R s₀ t) =
          split.actProj j (actionAt W (split.member j s) s₀ t) := by
      intro t ht
      have htle : t ≤ split.splitHorizon := by unfold actSteps at ht; split at ht <;> omega
      obtain ⟨hReach, hStProj, hMemEqFn⟩ := hinv t htle
      have hMemEq := hMemEqFn ht
      have hActsEq : ∀ j,
          split.actProj j ((split.member j s).act ((memoryAt W R s₀ t).2 j)
            (W.percept (stateAt W R s₀ t))).1 =
          split.actProj j (actionAt W (split.member j s) s₀ t) :=
        fun j => (split.channelLocal j s hs i t ht
          ((memoryAt W R s₀ t).2 j) (memoryAt W (split.member j s) s₀ t)
          (stateAt W R s₀ t) (stateAt W (split.member j s) s₀ t)
          hReach (hReachMember j t htle) (hMemEq j) (hStProj j)).1
      obtain ⟨aWitness, haLeg, haAdm, haProj⟩ :=
        split.jointRealizable s hs i t ht (stateAt W R s₀ t) hReach hStProj
      have hEx : ∃ a, I.legal (W.percept (stateAt W R s₀ t)).available a ∧
          split.AdmissibleAct i t (stateAt W R s₀ t) a ∧
          ∀ j', split.actProj j' a =
            split.actProj j' ((split.member j' s).act ((memoryAt W R s₀ t).2 j')
              (W.percept (stateAt W R s₀ t))).1 :=
        ⟨aWitness, haLeg, haAdm, fun j' => (haProj j').trans (hActsEq j').symm⟩
      exact ⟨split.combineAdmissible i t ht (stateAt W R s₀ t) hReach _ hEx,
        fun j => (split.actProjCombine i t ht (stateAt W R s₀ t) hReach _ hEx j).trans (hActsEq j)⟩
    have hValid : ValidTraceWithinAct W s₀ (split.AdmissibleAct i)
        split.splitHorizon split.includeTerminalAct (traceOf W R s₀) :=
      ⟨rfl, fun t _ => R.legal _ _, fun t ht => (hActStep t ht).1, fun _ _ => rfl⟩
    have hProjEq : split.chanProj i (traceOf W R s₀) = split.constituentChanProj i s := by
      funext j
      unfold ChannelSplit.chanProj ChannelSplit.constituentChanProj traceOf
      refine Prod.ext (funext fun t => (hinv t.val (Nat.le_of_lt_succ t.isLt)).2.1 j)
        (funext fun t => (hActStep t.val t.isLt).2 j)
    exact hSound i (traceOf W R s₀) hValid (hProjEq.symm ▸ hJ)

abbrev comp3Iface : Interface :=
  makeNonemptyMaskIface (Fin 3) Nat Unit (Bijection (Fin 3)) (Bool × Bool)
    (Bijection.id (Fin 3)) Bijection.symm (fun σ o => σ.toFun o) (fun _ _ => ())
    (fun _ => rfl) (fun σ o => σ.leftInv o) (fun σ o => σ.rightInv o)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def diag (b : Bool) : Bool × Bool := (b, b)

def diagMask : NonemptyMask (Bool × Bool) where
  allow a := a.1 == a.2
  nonempty := ⟨(false, false), rfl⟩

def pickOtherBool2 (m : NonemptyMask (Bool × Bool)) (u : Bool × Bool) : Bool × Bool :=
  let cand := pickFrom (pickBool2 m) [(false, false), (false, true), (true, false), (true, true)]
    (fun a => m.allow a && (a != u))
  if m.allow cand then cand else pickBool2 m

theorem pickOtherBool2_legal (m : NonemptyMask (Bool × Bool)) (u : Bool × Bool) :
    m.allow (pickOtherBool2 m u) = true := by
  unfold pickOtherBool2
  dsimp only
  by_cases ha : m.allow (pickFrom (pickBool2 m) [(false, false), (false, true), (true, false), (true, true)]
      (fun a => m.allow a && (a != u))) = true
  · simp only [ha, ↓reduceIte]
  · simp only [ha]; exact pickBool2_legal m

private theorem pickBool2_permute_singleton (π : Bijection (Bool × Bool)) (a : Bool × Bool) :
    pickBool2 (NonemptyMask.permute π (singletonMask a)) = π.toFun a := by
  unfold pickBool2
  have hfun : (NonemptyMask.permute π (singletonMask a)).allow = fun x => x == π.toFun a := by
    funext x
    exact permute_singletonMask_allow π a x
  rw [hfun]
  apply pickFrom_singleton
  cases π.toFun a with
  | mk x y => cases x <;> cases y <;> simp

private theorem pickOtherBool2_permute_diag (π : Bijection (Bool × Bool)) (b : Bool) :
    pickOtherBool2 (NonemptyMask.permute π diagMask) (π.toFun (diag b)) = π.toFun (diag (!b)) := by
  have hallow : (NonemptyMask.permute π diagMask).allow (π.toFun (diag (!b))) = true := by
    simp [NonemptyMask.permute, diagMask, diag, π.leftInv]
  have hfun : (fun a => (NonemptyMask.permute π diagMask).allow a && (a != π.toFun (diag b))) =
      (fun a => a == π.toFun (diag (!b))) := by
    funext x
    cases hx : (x == π.toFun (diag (!b))) with
    | true =>
      have hxeq := eq_of_beq hx
      subst hxeq
      have hne : π.toFun (diag (!b)) ≠ π.toFun (diag b) := by
        intro h
        have h1 := congrArg π.invFun h
        rw [π.leftInv, π.leftInv] at h1
        cases b <;> exact Bool.noConfusion (congrArg Prod.fst h1)
      simp [hallow, hne]
    | false =>
      have hne : x ≠ π.toFun (diag (!b)) := fun h => by subst h; simp at hx
      cases hal : (NonemptyMask.permute π diagMask).allow x with
      | false => rfl
      | true =>
        simp only [NonemptyMask.permute, diagMask] at hal
        have hinv : π.invFun x = diag (π.invFun x).1 := by
          rcases hix : π.invFun x with ⟨u, v⟩
          simp only [hix] at hal
          have huv := eq_of_beq hal
          subst huv
          rfl
        have hxb : (π.invFun x).1 = b := by
          cases h1 : (π.invFun x).1
          · cases b
            · rfl
            · exfalso; apply hne
              have : π.invFun x = diag false := by rw [hinv, h1]
              have := congrArg π.toFun this
              rwa [π.rightInv] at this
          · cases b
            · exfalso; apply hne
              have : π.invFun x = diag true := by rw [hinv, h1]
              have := congrArg π.toFun this
              rwa [π.rightInv] at this
            · rfl
        have hxEq : x = π.toFun (diag b) := by
          have : π.invFun x = diag b := by rw [hinv, hxb]
          have := congrArg π.toFun this
          rwa [π.rightInv] at this
        simp [hxEq]
  unfold pickOtherBool2
  dsimp only
  rw [hfun]
  have hpick : pickFrom (pickBool2 (NonemptyMask.permute π diagMask))
      [(false, false), (false, true), (true, false), (true, true)]
      (fun a => a == π.toFun (diag (!b))) = π.toFun (diag (!b)) := by
    apply pickFrom_singleton
    cases π.toFun (diag (!b)) with
    | mk x y => cases x <;> cases y <;> simp
  rw [hpick]
  simp only [hallow, ↓reduceIte]

abbrev comp3World (aInit k1 k2 : Bool) : World comp3Iface where
  State := Nat × Bool
  percept s :=
    if s.1 = 0 then ⟨⟨0, by decide⟩, singletonMask (diag aInit), 0, ()⟩
    else if s.1 = 3 then ⟨if k1 then ⟨0, by decide⟩ else ⟨2, by decide⟩, diagMask, 0, ()⟩
    else if s.1 = 4 then ⟨if s.2 then (if k2 then ⟨0, by decide⟩ else ⟨2, by decide⟩) else ⟨1, by decide⟩,
      singletonMask (diag aInit), 0, ()⟩
    else if s.1 = 7 then ⟨⟨1, by decide⟩, diagMask, 0, ()⟩
    else ⟨⟨1, by decide⟩, singletonMask (diag aInit), 0, ()⟩
  step s a :=
    if s.1 = 3 then (4, a == diag (if k1 then aInit else !aInit)) else (s.1 + 1, s.2)

abbrev comp3Class : WorldClass comp3Iface where
  Index := Bool × Bool × Bool
  world i := comp3World i.1 i.2.1 i.2.2
  start _ := (0, false)

def comp3Goal (i : comp3Class.Index) (tr : Nat → (comp3Class.world i).State × (Bool × Bool)) : Prop :=
  (tr 7).1.2 = true ∧ (tr 7).2 = diag (if i.2.1 == i.2.2 then i.1 else !i.1)

private theorem comp3World_time (aInit k1 k2 : Bool) (A : Agent comp3Iface) (t : Nat) :
    (stateAt (comp3World aInit k1 k2) A (0, false) t).1 = t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    change ((comp3World aInit k1 k2).step (stateAt (comp3World aInit k1 k2) A (0, false) n) _).1 = n + 1
    dsimp only [comp3World]
    by_cases h3 : (stateAt (comp3World aInit k1 k2) A (0, false) n).1 = 3
    · simp only [h3, ↓reduceIte]; omega
    · simp only [h3, ↓reduceIte]; rw [ih]

private theorem comp3World_pre3 (aInit k1 k2 : Bool) (A : Agent comp3Iface) :
    ∀ t, t ≤ 3 → stateAt (comp3World aInit k1 k2) A (0, false) t = (t, false) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ n ih =>
    have hn : n ≠ 3 := by omega
    change (comp3World aInit k1 k2).step (stateAt (comp3World aInit k1 k2) A (0, false) n) _ = (n + 1, false)
    rw [ih (Nat.le_of_succ_le ht)]
    dsimp only [comp3World]
    simp [hn]

private theorem comp3World_post4 (aInit k1 k2 : Bool) (A : Agent comp3Iface) :
    ∀ t, 4 ≤ t →
      stateAt (comp3World aInit k1 k2) A (0, false) t =
        (t, actionAt (comp3World aInit k1 k2) A (0, false) 3 == diag (if k1 then aInit else !aInit)) := by
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases h4 : 4 ≤ n
    · have hn : n ≠ 3 := by omega
      change (comp3World aInit k1 k2).step (stateAt (comp3World aInit k1 k2) A (0, false) n) _ = _
      rw [ih h4]
      dsimp only [comp3World]
      simp [hn]
    · have hn3 : n = 3 := by omega
      subst hn3
      change (comp3World aInit k1 k2).step (stateAt (comp3World aInit k1 k2) A (0, false) 3)
        (actionAt (comp3World aInit k1 k2) A (0, false) 3) = _
      rw [comp3World_pre3 aInit k1 k2 A 3 (Nat.le_refl 3)]
      rfl

def comp3CandAct (flipAt7 : Bool) (m : Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool)
    (p : Percept comp3Iface) : (Bool × Bool) × (Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool) :=
  let step := m.1.val
  let oRef := m.2.1
  let uRef := m.2.2.1
  let m1 := m.2.2.2.1
  let m2 := m.2.2.2.2
  let a :=
    if step = 3 then
      if p.obs == oRef then (if p.available.allow uRef then uRef else pickBool2 p.available)
      else pickOtherBool2 p.available uRef
    else if step = 7 then
      let useRef := (m1 == m2) != flipAt7
      if useRef then (if p.available.allow uRef then uRef else pickBool2 p.available)
      else pickOtherBool2 p.available uRef
    else pickBool2 p.available
  let nextStep : Fin 8 := if h : step + 1 < 8 then ⟨step + 1, h⟩ else ⟨7, by decide⟩
  let nextMem :=
    if step = 0 then (nextStep, p.obs, a, false, false)
    else if step = 3 then (nextStep, oRef, uRef, p.obs == oRef, false)
    else if step = 4 then (nextStep, oRef, uRef, m1, p.obs == oRef)
    else (nextStep, oRef, uRef, m1, m2)
  (a, nextMem)

def comp3CandAgent (flipAt7 : Bool) : Agent comp3Iface where
  Memory := Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, (false, false), false, false)
  act := comp3CandAct flipAt7
  legal m p := by
    show p.available.allow (comp3CandAct flipAt7 m p).1 = true
    unfold comp3CandAct
    by_cases h3 : m.1.val = 3
    · simp only [h3, ↓reduceIte]
      split
      · by_cases ha : p.available.allow m.2.2.1 = true
        · simp only [ha, ↓reduceIte]
        · simp only [ha]; exact pickBool2_legal p.available
      · exact pickOtherBool2_legal p.available m.2.2.1
    · by_cases h7 : m.1.val = 7
      · have h73 : ¬ (7 : Nat) = 3 := by decide
        simp only [h7, h73, ↓reduceIte]
        split
        · by_cases ha : p.available.allow m.2.2.1 = true
          · simp only [ha, ↓reduceIte]
          · simp only [ha]; exact pickBool2_legal p.available
        · exact pickOtherBool2_legal p.available m.2.2.1
      · simp only [h3, h7, ↓reduceIte]; exact pickBool2_legal p.available

def comp3MemToNat (m : Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool) : Nat :=
  m.1.val * 48 + m.2.1.val * 16 +
    (if m.2.2.1.1 then 8 else 0) + (if m.2.2.1.2 then 4 else 0) +
    (if m.2.2.2.1 then 2 else 0) + (if m.2.2.2.2 then 1 else 0)

def comp3MemOfNat (n : Nat) : Option (Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool) :=
  if h : n < 384 then
    let s := n / 48
    let r1 := n % 48
    let o := r1 / 16
    let r2 := r1 % 16
    some (⟨s, by omega⟩, ⟨o, by omega⟩, (r2 / 8 == 1, r2 % 8 / 4 == 1),
      r2 % 4 / 2 == 1, r2 % 2 == 1)
  else none

private theorem comp3MemToNat_lt (m : Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool) :
    comp3MemToNat m < 384 := by
  rcases m with ⟨⟨s, hs⟩, ⟨o, ho⟩, ⟨u1, u2⟩, b1, b2⟩
  unfold comp3MemToNat; dsimp only
  cases u1 <;> cases u2 <;> cases b1 <;> cases b2 <;> simp <;> omega

private theorem nat_beq_one_of_eq (n : Nat) (h : n = 1) : (n == 1) = true := by
  subst h; rfl

private theorem nat_beq_one_of_ne (n : Nat) (h : n ≠ 1) : (n == 1) = false :=
  beq_false_of_ne h

private theorem comp3Mem_roundtrip (m : Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool) :
    comp3MemOfNat (comp3MemToNat m) = some m := by
  rcases m with ⟨⟨s, hs⟩, ⟨o, ho⟩, ⟨u1, u2⟩, b1, b2⟩
  have hlt := comp3MemToNat_lt (⟨s, hs⟩, ⟨o, ho⟩, (u1, u2), b1, b2)
  unfold comp3MemOfNat
  simp only [hlt, ↓reduceDIte, Option.some.injEq]
  unfold comp3MemToNat
  dsimp only
  cases u1 <;> cases u2 <;> cases b1 <;> cases b2 <;>
    (simp only [Bool.false_eq_true, eq_self, ↓reduceIte]
     refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega))
       (Prod.ext (Prod.ext (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega))
         (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega)))
       (Prod.ext (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega))
         (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega))))))

private theorem comp3Mem_canonical (b0 b1 : UInt8)
    (m : Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool)
    (h : comp3MemOfNat (b0.toNat * 256 + b1.toNat) = some m) :
    b0 = UInt8.ofNat (comp3MemToNat m / 256) ∧ b1 = UInt8.ofNat (comp3MemToNat m % 256) := by
  unfold comp3MemOfNat at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    let n := b0.toNat * 256 + b1.toNat
    have heq : comp3MemToNat (⟨n / 48, by omega⟩, ⟨n % 48 / 16, by omega⟩,
        (n % 48 % 16 / 8 == 1, n % 48 % 16 % 8 / 4 == 1),
        (n % 48 % 16 % 4 / 2 == 1), (n % 48 % 16 % 2 == 1)) = n := by
      unfold comp3MemToNat
      dsimp only
      have hm16 : n % 48 % 16 = n % 16 := by omega
      have hm8 : n % 16 % 8 = n % 8 := by omega
      have hm4 : n % 16 % 4 = n % 4 := by omega
      have hm2 : n % 16 % 2 = n % 2 := by omega
      rw [hm16, hm8, hm4, hm2]
      have h8 : n % 16 / 8 = 0 ∨ n % 16 / 8 = 1 := by omega
      have h4 : n % 8 / 4 = 0 ∨ n % 8 / 4 = 1 := by omega
      have h2 : n % 4 / 2 = 0 ∨ n % 4 / 2 = 1 := by omega
      have h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h8 with h8 | h8 <;> rcases h4 with h4 | h4 <;>
        rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1 <;>
        simp [h8, h4, h2, h1] <;> omega
    have hb1lt : b1.toNat < 256 := b1.toBitVec.isLt
    have hdiv : n / 256 = b0.toNat := by omega
    have hmod : n % 256 = b1.toNat := by omega
    rw [heq, hdiv, hmod]
    exact ⟨UInt8.ofNat_toNat.symm, UInt8.ofNat_toNat.symm⟩
  · cases h

def comp3Codec : MemoryCodec (Fin 8 × Fin 3 × (Bool × Bool) × Bool × Bool) where
  encode m :=
    let n := comp3MemToNat m
    [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]
  decode
    | b0 :: b1 :: rest => (comp3MemOfNat (b0.toNat * 256 + b1.toNat)).map fun m => (m, rest)
    | _ => none
  maxBytes := 2
  encodeWork := 2
  decodeWork := 2
  memoryBoundBytes := 2
  roundtrip m rest := by
    simp only [List.cons_append, List.nil_append]
    have hlt := comp3MemToNat_lt m
    have hdiv : (UInt8.ofNat (comp3MemToNat m / 256)).toNat = comp3MemToNat m / 256 := by
      have : comp3MemToNat m / 256 < 256 := by omega
      simp [this]
    have hmod : (UInt8.ofNat (comp3MemToNat m % 256)).toNat = comp3MemToNat m % 256 := by
      simp
    have hrec : comp3MemToNat m / 256 * 256 + comp3MemToNat m % 256 = comp3MemToNat m := by omega
    rw [hdiv, hmod, hrec, comp3Mem_roundtrip]
    rfl
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b0 tl =>
      cases tl with
      | nil => cases h
      | cons b1 tl2 =>
        cases hdec : comp3MemOfNat (b0.toNat * 256 + b1.toNat) with
        | none => simp [hdec] at h
        | some m' =>
          simp [hdec] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hb0, hb1⟩ := comp3Mem_canonical b0 b1 m' hdec
          rw [hb0, hb1]
          rfl
  bounded _ := Nat.le_refl 2

def comp3Envelope : ResourceEnvelope where
  maxBytes := 2
  maxEncodeWork := 4
  maxDecodeWork := 4
  maxMemoryBytes := 2
  maxWorkPerStep := 6

private theorem comp3CandAct_step_plain (flipAt7 : Bool) (s : Fin 8)
    (hs0 : s.val ≠ 0) (hs3 : s.val ≠ 3) (hs4 : s.val ≠ 4)
    (oRef : Fin 3) (uRef : Bool × Bool) (m1 m2 : Bool) (p : Percept comp3Iface) :
    (comp3CandAct flipAt7 (s, oRef, uRef, m1, m2) p).2 =
      (if h : s.val + 1 < 8 then ⟨s.val + 1, h⟩ else ⟨7, by decide⟩, oRef, uRef, m1, m2) := by
  unfold comp3CandAct
  simp [hs0, hs3, hs4]

private theorem comp3Cand_jointTrace (flipAt7 : Bool) (π : Bijection (Bool × Bool))
    (σ : Bijection (Fin 3)) (aInit k1 k2 : Bool) :
    let tr := jointTrace π σ (comp3World aInit k1 k2) (comp3CandAgent flipAt7) (0, false)
    (tr 7).1.2 = true ∧
      (tr 7).2 = diag (if (k1 == k2) != flipAt7 then aInit else !aInit) := by
  let W' : World comp3Iface :=
    { State := Nat × Bool
      percept s := permutePercept π (relabelPercept σ ((comp3World aInit k1 k2).percept s))
      step s a := (comp3World aInit k1 k2).step s (π.invFun a) }
  have hp0 : pickBool2 (W'.percept (0, false)).available = π.toFun (diag aInit) :=
    pickBool2_permute_singleton π (diag aInit)
  have hst_pre : ∀ t, t ≤ 3 → stateAt W' (comp3CandAgent flipAt7) (0, false) t = (t, false) := by
    intro t ht; induction t with
    | zero => rfl
    | succ n ih =>
      have hn : n ≠ 3 := by omega
      change W'.step (stateAt W' (comp3CandAgent flipAt7) (0, false) n) _ = (n + 1, false)
      rw [ih (Nat.le_of_succ_le ht)]; dsimp only [W', comp3World]; simp [hn]
  have hm1 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 1 =
      (⟨1, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), false, false) := by
    rw [memoryAt_succ]
    show (comp3CandAct flipAt7 (comp3CandAgent flipAt7).initial (W'.percept (0, false))).2 = _
    unfold comp3CandAct comp3CandAgent
    simp only [↓reduceIte, hp0]
    rfl
  have hm2 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 2 =
      (⟨2, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), false, false) := by
    rw [memoryAt_succ, hm1]
    exact comp3CandAct_step_plain flipAt7 ⟨1, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _ _
  have hm3 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 3 =
      (⟨3, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), false, false) := by
    rw [memoryAt_succ, hm2]
    exact comp3CandAct_step_plain flipAt7 ⟨2, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _ _
  have hobs3 : (W'.percept (3, false)).obs =
      σ.toFun (if k1 then ⟨0, by decide⟩ else ⟨2, by decide⟩) := rfl
  have hbeq3 : ((W'.percept (3, false)).obs == σ.toFun ⟨0, by decide⟩) = k1 := by
    rw [hobs3, bij_beq]; cases k1 <;> decide
  have hallDiag : (W'.percept (3, false)).available.allow (π.toFun (diag aInit)) = true := by
    show (NonemptyMask.permute π diagMask).allow (π.toFun (diag aInit)) = true
    simp [NonemptyMask.permute, diagMask, diag, π.leftInv]
  have hoth3 : pickOtherBool2 (W'.percept (3, false)).available (π.toFun (diag aInit)) =
      π.toFun (diag (!aInit)) :=
    pickOtherBool2_permute_diag π aInit
  have ha3 : actionAt W' (comp3CandAgent flipAt7) (0, false) 3 =
      π.toFun (diag (if k1 then aInit else !aInit)) := by
    rw [actionAt_eq, hm3, hst_pre 3 (Nat.le_refl 3)]
    show (comp3CandAct flipAt7 _ _).1 = _
    unfold comp3CandAct
    simp only [↓reduceIte, hbeq3, hallDiag, hoth3]
    cases k1 <;> rfl
  have hst4 : stateAt W' (comp3CandAgent flipAt7) (0, false) 4 = (4, true) := by
    change W'.step (stateAt W' (comp3CandAgent flipAt7) (0, false) 3)
      (actionAt W' (comp3CandAgent flipAt7) (0, false) 3) = (4, true)
    rw [hst_pre 3 (Nat.le_refl 3), ha3]
    dsimp only [W', comp3World]
    simp [π.leftInv]
  have hst_post : ∀ t, 4 ≤ t → stateAt W' (comp3CandAgent flipAt7) (0, false) t = (t, true) := by
    intro t ht; induction t with
    | zero => omega
    | succ n ih =>
      by_cases h4 : 4 ≤ n
      · have hn : n ≠ 3 := by omega
        change W'.step (stateAt W' (comp3CandAgent flipAt7) (0, false) n) _ = (n + 1, true)
        rw [ih h4]; dsimp only [W', comp3World]; simp [hn]
      · have : n + 1 = 4 := by omega
        rw [this]; exact hst4
  have hm4 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 4 =
      (⟨4, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), k1, false) := by
    rw [memoryAt_succ, hm3, hst_pre 3 (Nat.le_refl 3)]
    show (comp3CandAct flipAt7 _ _).2 = _
    unfold comp3CandAct
    simp only [↓reduceIte, hbeq3]
    rfl
  have hobs4 : (W'.percept (4, true)).obs =
      σ.toFun (if k2 then ⟨0, by decide⟩ else ⟨2, by decide⟩) := rfl
  have hbeq4 : ((W'.percept (4, true)).obs == σ.toFun ⟨0, by decide⟩) = k2 := by
    rw [hobs4, bij_beq]; cases k2 <;> decide
  have hm5 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 5 =
      (⟨5, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), k1, k2) := by
    rw [memoryAt_succ, hm4, hst4]
    show (comp3CandAct flipAt7 _ _).2 = _
    unfold comp3CandAct
    have h40 : ¬ (4 : Nat) = 0 := by decide
    have h43 : ¬ (4 : Nat) = 3 := by decide
    simp only [h40, h43, ↓reduceIte, hbeq4]
    rfl
  have hm6 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 6 =
      (⟨6, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), k1, k2) := by
    rw [memoryAt_succ, hm5]
    exact comp3CandAct_step_plain flipAt7 ⟨5, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _ _
  have hm7 : memoryAt W' (comp3CandAgent flipAt7) (0, false) 7 =
      (⟨7, by decide⟩, σ.toFun ⟨0, by decide⟩, π.toFun (diag aInit), k1, k2) := by
    rw [memoryAt_succ, hm6]
    exact comp3CandAct_step_plain flipAt7 ⟨6, by decide⟩ (by decide) (by decide) (by decide) _ _ _ _ _
  have hallDiag7 : (W'.percept (7, true)).available.allow (π.toFun (diag aInit)) = true := hallDiag
  have hoth7 : pickOtherBool2 (W'.percept (7, true)).available (π.toFun (diag aInit)) =
      π.toFun (diag (!aInit)) :=
    pickOtherBool2_permute_diag π aInit
  dsimp only [jointTrace]
  refine ⟨?_, ?_⟩
  · show (stateAt W' (comp3CandAgent flipAt7) (0, false) 7).2 = true
    rw [hst_post 7 (by decide)]
  · show π.invFun (actionAt W' (comp3CandAgent flipAt7) (0, false) 7) = _
    rw [actionAt_eq, hm7, hst_post 7 (by decide)]
    show π.invFun (comp3CandAct flipAt7 _ _).1 = _
    unfold comp3CandAct
    have h73 : ¬ (7 : Nat) = 3 := by decide
    simp only [h73, ↓reduceIte, hallDiag7, hoth7]
    cases k1 <;> cases k2 <;> cases flipAt7 <;> simp [π.leftInv]

def comp3Const0 : Agent comp3Iface where
  Memory := Option (Fin 3 × (Bool × Bool))
  initial := none
  act m p :=
    match m with
    | none =>
      let a := pickBool2 p.available
      (a, some (p.obs, a))
    | some (oRef, uRef) =>
      let a :=
        if p.obs == oRef then (if p.available.allow uRef then uRef else pickBool2 p.available)
        else pickOtherBool2 p.available uRef
      (a, some (oRef, uRef))
  legal m p := by
    show p.available.allow _ = true
    cases m with
    | none => exact pickBool2_legal p.available
    | some pair =>
      dsimp only
      split
      · by_cases ha : p.available.allow pair.2 = true
        · simp only [ha, ↓reduceIte]
        · simp only [ha]; exact pickBool2_legal p.available
      · exact pickOtherBool2_legal p.available pair.2

def isSingletonBool2 (m : NonemptyMask (Bool × Bool)) : Bool :=
  [(false, false), (false, true), (true, false), (true, true)].countP m.allow == 1

def comp3Const1 : Agent comp3Iface where
  Memory := Fin 5 × Fin 3 × (Bool × Bool) × Bool
  initial := (⟨0, by decide⟩, ⟨0, by decide⟩, (false, false), true)
  act m p :=
    let ph := m.1.val
    let oRef := m.2.1
    let uRef := m.2.2.1
    let m2 := m.2.2.2
    if !isSingletonBool2 p.available then
      let a :=
        if m2 then (if p.available.allow uRef then uRef else pickBool2 p.available)
        else pickOtherBool2 p.available uRef
      (a, m)
    else
      let a := pickBool2 p.available
      let nextPh : Fin 5 := if h : ph + 1 < 5 then ⟨ph + 1, h⟩ else ⟨4, by decide⟩
      let nextMem :=
        if ph = 0 then (nextPh, p.obs, a, true)
        else if ph = 3 then (nextPh, oRef, uRef, p.obs == oRef)
        else (nextPh, oRef, uRef, m2)
      (a, nextMem)
  legal m p := by
    show p.available.allow _ = true
    dsimp only
    split
    · split
      · by_cases ha : p.available.allow m.2.2.1 = true
        · simp only [ha, ↓reduceIte]
        · simp only [ha]; exact pickBool2_legal p.available
      · exact pickOtherBool2_legal p.available m.2.2.1
    · exact pickBool2_legal p.available

abbrev comp3Constituents : Constituents comp3Iface where
  Id := Bool
  agent b := if b then comp3Const1 else comp3Const0

def comp3RepeatRef : Agent comp3Iface where
  Memory := Option (Bool × Bool)
  initial := none
  act m p :=
    match m with
    | none =>
      let a := pickBool2 p.available
      (a, some a)
    | some u =>
      (if p.available.allow u then u else pickBool2 p.available, some u)
  legal m p := by
    show p.available.allow _ = true
    cases m with
    | none => exact pickBool2_legal p.available
    | some u =>
      dsimp only
      by_cases ha : p.available.allow u = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha]; exact pickBool2_legal p.available

def comp3PublicSolvers : PublicSolvers comp3Iface where
  Params := Unit
  Admissible _ := True
  solver _ := comp3RepeatRef

def comp3NaiveWiring : NaiveWiring comp3Iface comp3Constituents where
  Params := Unit
  Admissible _ := True
  members _ := [false, true]
  wire _ f := {
    Memory := (f false (by simp)).Memory × (f true (by simp)).Memory
    initial := ((f false (by simp)).initial, (f true (by simp)).initial)
    act m p :=
      let o0 := (f false (by simp)).act m.1 p
      let o1 := (f true (by simp)).act m.2 p
      (if p.obs == ⟨1, by decide⟩ then o1.1 else o0.1, (o0.2, o1.2))
    legal m p := by
      dsimp only
      split
      · exact (f true (by simp)).legal m.2 p
      · exact (f false (by simp)).legal m.1 p
  }

def comp3C0OfNat (n : Nat) : Option (Option (Fin 3 × (Bool × Bool))) :=
  if n = 0 then some none
  else if h : n ≤ 12 then
    let k := n - 1
    some (some (⟨k / 4, by omega⟩, (k % 4 / 2 == 1, k % 2 == 1)))
  else none

def comp3C0Codec : MemoryCodec (Option (Fin 3 × (Bool × Bool))) where
  encode
    | none => [UInt8.ofNat 0]
    | some (o, (u1, u2)) => [UInt8.ofNat (1 + o.val * 4 + (if u1 then 2 else 0) + (if u2 then 1 else 0))]
  decode
    | [] => none
    | b :: rest => (comp3C0OfNat b.toNat).map fun m => (m, rest)
  maxBytes := 1
  encodeWork := 1
  decodeWork := 1
  memoryBoundBytes := 1
  roundtrip m rest := by
    cases m with
    | none => rfl
    | some pair =>
      rcases pair with ⟨⟨o, ho⟩, ⟨u1, u2⟩⟩
      simp only [List.cons_append, List.nil_append]
      have hlt : 1 + o * 4 + (if u1 then 2 else 0) + (if u2 then 1 else 0) < 256 := by
        cases u1 <;> cases u2 <;> simp <;> omega
      have hto : (UInt8.ofNat (1 + o * 4 + (if u1 then 2 else 0) + (if u2 then 1 else 0))).toNat =
          1 + o * 4 + (if u1 then 2 else 0) + (if u2 then 1 else 0) := by simp [hlt]
      rw [hto]
      have hrt : comp3C0OfNat (1 + o * 4 + (if u1 then 2 else 0) + (if u2 then 1 else 0)) =
          some (some (⟨o, ho⟩, u1, u2)) := by
        have ho3 : o = 0 ∨ o = 1 ∨ o = 2 := by omega
        rcases ho3 with rfl | rfl | rfl <;> cases u1 <;> cases u2 <;> rfl
      rw [hrt]
      rfl
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b tl =>
      cases hdec : comp3C0OfNat b.toNat with
      | none => simp [hdec] at h
      | some m' =>
        simp [hdec] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold comp3C0OfNat at hdec
        split at hdec
        · rename_i h0
          simp only [Option.some.injEq] at hdec
          subst hdec
          have hb : b = UInt8.ofNat 0 := by rw [← h0]; exact UInt8.ofNat_toNat.symm
          rw [hb]; rfl
        · split at hdec
          · rename_i hne0 hle12
            simp only [Option.some.injEq] at hdec
            subst hdec
            simp only [List.cons_append, List.nil_append]
            have h1 : (b.toNat - 1) % 4 / 2 = 0 ∨ (b.toNat - 1) % 4 / 2 = 1 := by omega
            have h2 : (b.toNat - 1) % 2 = 0 ∨ (b.toNat - 1) % 2 = 1 := by omega
            have heq : 1 + (b.toNat - 1) / 4 * 4 +
                (if ((b.toNat - 1) % 4 / 2 == 1) = true then 2 else 0) +
                (if ((b.toNat - 1) % 2 == 1) = true then 1 else 0) = b.toNat := by
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] <;> omega
            rw [heq, UInt8.ofNat_toNat]
          · cases hdec
  bounded m := by cases m <;> exact Nat.le_refl 1

def comp3C1OfNat (n : Nat) : Option (Fin 5 × Fin 3 × (Bool × Bool) × Bool) :=
  if h : n < 120 then
    some (⟨n / 24, by omega⟩, ⟨n % 24 / 8, by omega⟩,
      (n % 8 / 4 == 1, n % 4 / 2 == 1), n % 2 == 1)
  else none

def comp3C1Codec : MemoryCodec (Fin 5 × Fin 3 × (Bool × Bool) × Bool) where
  encode m :=
    [UInt8.ofNat (m.1.val * 24 + m.2.1.val * 8 +
      (if m.2.2.1.1 then 4 else 0) + (if m.2.2.1.2 then 2 else 0) + (if m.2.2.2 then 1 else 0))]
  decode
    | [] => none
    | b :: rest => (comp3C1OfNat b.toNat).map fun m => (m, rest)
  maxBytes := 1
  encodeWork := 1
  decodeWork := 1
  memoryBoundBytes := 1
  roundtrip m rest := by
    rcases m with ⟨⟨p, hp⟩, ⟨o, ho⟩, ⟨u1, u2⟩, b⟩
    simp only [List.cons_append, List.nil_append]
    have hlt120 : p * 24 + o * 8 + (if u1 then 4 else 0) + (if u2 then 2 else 0) + (if b then 1 else 0) < 120 := by
      cases u1 <;> cases u2 <;> cases b <;> simp <;> omega
    have hlt256 : p * 24 + o * 8 + (if u1 then 4 else 0) + (if u2 then 2 else 0) + (if b then 1 else 0) < 256 := by omega
    have hto : (UInt8.ofNat (p * 24 + o * 8 + (if u1 then 4 else 0) + (if u2 then 2 else 0) + (if b then 1 else 0))).toNat =
        p * 24 + o * 8 + (if u1 then 4 else 0) + (if u2 then 2 else 0) + (if b then 1 else 0) := by
      simp [hlt256]
    rw [hto]
    have hrt : comp3C1OfNat (p * 24 + o * 8 + (if u1 then 4 else 0) + (if u2 then 2 else 0) + (if b then 1 else 0)) =
        some (⟨p, hp⟩, ⟨o, ho⟩, (u1, u2), b) := by
      unfold comp3C1OfNat
      simp only [hlt120, ↓reduceDIte, Option.some.injEq]
      cases u1 <;> cases u2 <;> cases b <;>
        (simp only [Bool.false_eq_true, eq_self, ↓reduceIte]
         refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega))
           (Prod.ext (Prod.ext (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega))
             (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega)))
           (by dsimp only; first | exact nat_beq_one_of_eq _ (by omega) | exact nat_beq_one_of_ne _ (by omega)))))
    rw [hrt]
    rfl
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b tl =>
      cases hdec : comp3C1OfNat b.toNat with
      | none => simp [hdec] at h
      | some m' =>
        simp [hdec] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold comp3C1OfNat at hdec
        split at hdec
        · rename_i hlt
          simp only [Option.some.injEq] at hdec
          subst hdec
          simp only [List.cons_append, List.nil_append]
          have h4 : b.toNat % 8 / 4 = 0 ∨ b.toNat % 8 / 4 = 1 := by omega
          have h2 : b.toNat % 4 / 2 = 0 ∨ b.toNat % 4 / 2 = 1 := by omega
          have h1 : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
          have heq : b.toNat / 24 * 24 + b.toNat % 24 / 8 * 8 +
              (if (b.toNat % 8 / 4 == 1) = true then 4 else 0) +
              (if (b.toNat % 4 / 2 == 1) = true then 2 else 0) +
              (if (b.toNat % 2 == 1) = true then 1 else 0) = b.toNat := by
            rcases h4 with h4 | h4 <;> rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1 <;>
              simp [h4, h2, h1] <;> omega
          rw [heq, UInt8.ofNat_toNat]
        · cases hdec
  bounded _ := Nat.le_refl 1

def comp3Slice : HighProbSlice comp3Iface comp3Class comp3Constituents where
  Seed := Fin 8
  dist := fin8UniformDist
  horizon := 8
  cutoff := 2
  freezeWindow := 1
  failBound := oneQuarter
  Goal := comp3Goal
  envelope := comp3Envelope
  publicSolvers := comp3PublicSolvers
  naiveWiring := comp3NaiveWiring
  candidate := ⟨fun s => comp3CandAgent (s.val == 7), fun _ _ _ => 3⟩

def case3 : Evaluation where
  iface := comp3Iface
  scope := .compositional
  family := comp3Class
  requirePerceiving := true
  constituents := comp3Constituents
  harnessStep i A s m := closedLoopStep (comp3Class.world i) A s m
  regime := .highProb comp3Slice

private def c0Equiv (m1 m2 : Option (Fin 3 × (Bool × Bool))) : Prop :=
  match m1, m2 with
  | none, none => True
  | some (o1, u1), some (o2, u2) => (o1 == ⟨1, by decide⟩) = (o2 == ⟨1, by decide⟩) ∧ u1 = u2
  | _, _ => False

private theorem uncoupledRouterK_cnt {I : Interface} {k : Nat}
    (agents : Fin k → Agent I) (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → I.Act → ActChan j) (stepGate : Fin k → Nat → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts))
    (W : World I) (s₀ : W.State) (t : Nat) :
    (memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t).1 = t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [memoryAt_succ]
    exact congrArg (· + 1) ih

private theorem uncoupledRouterK_mem_succ {I : Interface} {k : Nat}
    (agents : Fin k → Agent I) (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → I.Act → ActChan j) (stepGate : Fin k → Nat → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts))
    (W : World I) (s₀ : W.State) (t : Nat) (j : Fin k) :
    (memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ (t + 1)).2 j =
      if stepGate j t then
        ((agents j).act ((memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t).2 j)
          (W.percept (stateAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t))).2
      else (memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t).2 j := by
  have hcnt := uncoupledRouterK_cnt agents ActChan actProj stepGate combine combineLegal W s₀ t
  rw [memoryAt_succ]
  show (if stepGate j (memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t).1
      then _ else _) = _
  rw [hcnt]

private theorem uncoupledRouterK_act_eq {I : Interface} {k : Nat}
    (agents : Fin k → Agent I) (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → I.Act → ActChan j) (stepGate : Fin k → Nat → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts))
    (W : World I) (s₀ : W.State) (t : Nat) :
    actionAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t =
      combine t (W.percept (stateAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t))
        (fun j => actProj j ((agents j).act
          ((memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t).2 j)
          (W.percept (stateAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t))).1) := by
  have hcnt := uncoupledRouterK_cnt agents ActChan actProj stepGate combine combineLegal W s₀ t
  rw [actionAt_eq]
  show combine (memoryAt W (uncoupledRouterK agents ActChan actProj stepGate combine combineLegal) s₀ t).1 _ _ = _
  rw [hcnt]

private def comp3MemEquiv : (b : Bool) → (comp3Constituents.agent b).Memory →
    (comp3Constituents.agent b).Memory → Prop
  | false, m1, m2 => c0Equiv m1 m2
  | true, m1, m2 => m1 = m2

private theorem comp3MemEquiv_init (b : Bool) :
    comp3MemEquiv b (comp3Constituents.agent b).initial (comp3Constituents.agent b).initial := by
  cases b
  · trivial
  · rfl

private theorem comp3MemEquiv_step (b : Bool)
    (m1 m2 : (comp3Constituents.agent b).Memory) (p1 p2 : Percept comp3Iface)
    (heq : comp3MemEquiv b m1 m2)
    (hp : p1 = p2 ∨ (p1 = ⟨⟨0, by decide⟩, diagMask, 0, ()⟩ ∧ p2 = ⟨⟨2, by decide⟩, diagMask, 0, ()⟩)) :
    comp3MemEquiv b ((comp3Constituents.agent b).act m1 p1).2
      ((comp3Constituents.agent b).act m2 p2).2 := by
  cases b
  · cases m1 with
    | none =>
      cases m2 with
      | none =>
        rcases hp with rfl | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      | some _ => cases heq
    | some _ =>
      cases m2 with
      | none => cases heq
      | some _ => exact heq
  · subst heq
    rcases hp with rfl | ⟨rfl, rfl⟩
    · rfl
    · rfl

private theorem comp3MemEquiv_act7 (b : Bool)
    (m1 m2 : (comp3Constituents.agent b).Memory) (heq : comp3MemEquiv b m1 m2) :
    ((comp3Constituents.agent b).act m1 ⟨⟨1, by decide⟩, diagMask, 0, ()⟩).1 =
    ((comp3Constituents.agent b).act m2 ⟨⟨1, by decide⟩, diagMask, 0, ()⟩).1 := by
  cases b
  · cases m1 with
    | none =>
      cases m2 with
      | none => rfl
      | some _ => cases heq
    | some p1 =>
      cases m2 with
      | none => cases heq
      | some p2 =>
        rcases p1 with ⟨o1, u1⟩; rcases p2 with ⟨o2, u2⟩
        obtain ⟨ho, hu⟩ := heq
        subst hu
        have hsym : ∀ x : Fin 3, (⟨1, by decide⟩ == x) = (x == ⟨1, by decide⟩) := by decide
        have hact : ∀ o : Fin 3,
            ((comp3Constituents.agent false).act (some (o, u1)) ⟨⟨1, by decide⟩, diagMask, 0, ()⟩).1 =
            if (⟨1, by decide⟩ == o) = true then
              if diagMask.allow u1 = true then u1 else pickBool2 diagMask
            else pickOtherBool2 diagMask u1 := fun _ => rfl
        rw [hact o1, hact o2, hsym o1, hsym o2, ho]
  · subst heq; rfl

private theorem comp3_router_fails_pair (R : Agent comp3Iface)
    (hRout : IsUncoupledRouter comp3Constituents R) :
    ¬ comp3Goal (false, true, false) (traceOf (comp3World false true false) R (0, false)) ∨
    ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) R (0, false)) := by
  obtain ⟨k, member, ActChan, actProj, stepGate, combine, combineLegal, rfl⟩ := hRout
  let W1 := comp3World false true false
  let W2 := comp3World false false false
  let U := uncoupledRouterK (fun j => comp3Constituents.agent (member j)) ActChan actProj
    stepGate combine combineLegal
  change ¬ comp3Goal (false, true, false) (traceOf W1 U (0, false)) ∨
    ¬ comp3Goal (false, false, false) (traceOf W2 U (0, false))
  by_cases hA : comp3Goal (false, true, false) (traceOf W1 U (0, false))
  · right
    intro hB
    obtain ⟨hUnA, hActA⟩ := hA
    obtain ⟨hUnB, hActB⟩ := hB
    have hUnA' : (actionAt W1 U (0, false) 3 == diag (if true then false else !false)) = true := by
      have h7 : (stateAt W1 U (0, false) 7).2 = true := hUnA
      rw [comp3World_post4 false true false U 7 (by decide)] at h7
      exact h7
    have hUnB' : (actionAt W2 U (0, false) 3 == diag (if false then false else !false)) = true := by
      have h7 : (stateAt W2 U (0, false) 7).2 = true := hUnB
      rw [comp3World_post4 false false false U 7 (by decide)] at h7
      exact h7
    have hstA : ∀ t, t ≤ 7 → stateAt W1 U (0, false) t = (t, decide (4 ≤ t)) := by
      intro t _
      by_cases h4 : 4 ≤ t
      · rw [comp3World_post4 false true false U t h4, hUnA']; simp [h4]
      · rw [comp3World_pre3 false true false U t (by omega)]; simp [h4]
    have hstB : ∀ t, t ≤ 7 → stateAt W2 U (0, false) t = (t, decide (4 ≤ t)) := by
      intro t _
      by_cases h4 : 4 ≤ t
      · rw [comp3World_post4 false false false U t h4, hUnB']; simp [h4]
      · rw [comp3World_pre3 false false false U t (by omega)]; simp [h4]
    have hpEq : ∀ t, t ≤ 7 → t ≠ 3 →
        W1.percept (stateAt W1 U (0, false) t) = W2.percept (stateAt W2 U (0, false) t) := by
      intro t ht hne
      rw [hstA t ht, hstB t ht]
      dsimp only [W1, W2, comp3World]
      simp [hne]
    have hmemInv : ∀ (j : Fin k) (t : Nat), t ≤ 7 →
        comp3MemEquiv (member j) ((memoryAt W1 U (0, false) t).2 j) ((memoryAt W2 U (0, false) t).2 j) := by
      intro j t ht
      induction t with
      | zero => exact comp3MemEquiv_init (member j)
      | succ n ih =>
        have hn : n ≤ 7 := Nat.le_of_succ_le ht
        have hprev := ih hn
        rw [uncoupledRouterK_mem_succ, uncoupledRouterK_mem_succ]
        cases hsg : stepGate j n
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hprev
        · simp only [↓reduceIte]
          refine comp3MemEquiv_step (member j) _ _ _ _ hprev ?_
          by_cases h3 : n = 3
          · subst h3
            right
            rw [hstA 3 (by decide), hstB 3 (by decide)]
            exact ⟨rfl, rfl⟩
          · exact .inl (hpEq n hn h3)
    have hActEqAt : ∀ t, t = 7 → actionAt W1 U (0, false) t = actionAt W2 U (0, false) t := by
      intro t ht
      rw [uncoupledRouterK_act_eq, uncoupledRouterK_act_eq, hpEq t (by omega) (by omega)]
      have hp7 : W2.percept (stateAt W2 U (0, false) t) = ⟨⟨1, by decide⟩, diagMask, 0, ()⟩ := by
        rw [hstB t (by omega), ht]; rfl
      rw [hp7]
      exact congrArg (combine t ⟨⟨1, by decide⟩, diagMask, 0, ()⟩) (funext fun j =>
        congrArg (actProj j) (comp3MemEquiv_act7 (member j) _ _ (hmemInv j t (by omega))))
    have hActA' : actionAt W1 U (0, false) 7 = diag true := hActA
    have hActB' : actionAt W2 U (0, false) 7 = diag false := hActB
    have hcontra : diag true = diag false := hActA'.symm.trans ((hActEqAt 7 rfl).trans hActB')
    exact Bool.noConfusion (congrArg Prod.fst hcontra)
  · exact .inl hA

def comp3WiringCombine (_ : Nat) (p : Percept comp3Iface) (acts : Fin 2 → Bool × Bool) : Bool × Bool :=
  if p.obs == ⟨1, by decide⟩ then
    if p.available.allow (acts ⟨1, by decide⟩) then acts ⟨1, by decide⟩ else pickBool2 p.available
  else
    if p.available.allow (acts ⟨0, by decide⟩) then acts ⟨0, by decide⟩ else pickBool2 p.available

theorem comp3WiringCombine_legal (t : Nat) (p : Percept comp3Iface) (acts : Fin 2 → Bool × Bool) :
    comp3Iface.legal p.available (comp3WiringCombine t p acts) := by
  show p.available.allow _ = true
  unfold comp3WiringCombine
  dsimp only
  split
  · by_cases ha : p.available.allow (acts ⟨1, by decide⟩) = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha]; exact pickBool2_legal p.available
  · by_cases ha : p.available.allow (acts ⟨0, by decide⟩) = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha]; exact pickBool2_legal p.available

abbrev comp3WiringRouter : Agent comp3Iface :=
  uncoupledRouterK (fun j : Fin 2 => comp3Constituents.agent (j.val == 1))
    (fun _ => Bool × Bool) (fun _ a => a) (fun _ _ => true)
    comp3WiringCombine comp3WiringCombine_legal

private theorem comp3_rival_fails_pair (R : Agent comp3Iface)
    (hR : IsActiveRival .compositional comp3Class comp3Envelope 2 1 true
      comp3PublicSolvers comp3Constituents comp3NaiveWiring R) :
    ¬ comp3Goal (false, true, false) (traceOf (comp3World false true false) R (0, false)) ∨
    ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) R (0, false)) := by
  have hMonoCase :
      (ExperienceFree R ∨ Reactive R ∨ IsExternallyFrozen comp3Envelope 2 1 R) →
      ¬ comp3Goal (false, true, false) (traceOf (comp3World false true false) R (0, false)) ∨
      ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) R (0, false)) := by
    intro hM
    by_cases hA : comp3Goal (false, true, false) (traceOf (comp3World false true false) R (0, false))
    · right; intro hB
      have hUnA : (actionAt (comp3World false true false) R (0, false) 3 ==
          diag (if true then false else !false)) = true := by
        have h := hA.1; unfold traceOf at h; dsimp only at h
        rw [comp3World_post4 false true false R 7 (by decide)] at h; exact h
      have hUnB : (actionAt (comp3World false false false) R (0, false) 3 ==
          diag (if false then false else !false)) = true := by
        have h := hB.1; unfold traceOf at h; dsimp only at h
        rw [comp3World_post4 false false false R 7 (by decide)] at h; exact h
      have hEq := mono_rival_same_action_at (comp3World false true false) (comp3World false false false)
        (0, false) (0, false) 7 2 comp3Envelope R (by decide) hM
        (fun k hk => by
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · rw [comp3World_pre3 false true false R 0 (by decide), comp3World_pre3 false false false R 0 (by decide)]; rfl
          · rw [comp3World_pre3 false true false R 1 (by decide), comp3World_pre3 false false false R 1 (by decide)]; rfl)
        (by rw [comp3World_post4 false true false R 6 (by decide), comp3World_post4 false false false R 6 (by decide), hUnA, hUnB]; rfl)
        (by rw [comp3World_post4 false true false R 7 (by decide), comp3World_post4 false false false R 7 (by decide), hUnA, hUnB]; rfl)
      have hcontra : diag true = diag false := hA.2.symm.trans (hEq.trans hB.2)
      exact Bool.noConfusion (congrArg Prod.fst hcontra)
    · exact .inl hA
  rcases hR with hEF | hRe | ⟨_, hRw⟩ | hFr | ⟨_, _, rfl⟩ | ⟨_, c, rfl⟩ | hNW | ⟨_, hRout⟩
  · exact hMonoCase (.inl hEF)
  · exact hMonoCase (.inr (.inl hRe))
  · by_cases hA : comp3Goal (false, true, false) (traceOf (comp3World false true false) R (0, false))
    · right; intro hB
      have hUnA : (actionAt (comp3World false true false) R (0, false) 3 ==
          diag (if true then false else !false)) = true := by
        have h := hA.1; unfold traceOf at h; dsimp only at h
        rw [comp3World_post4 false true false R 7 (by decide)] at h; exact h
      have hUnB : (actionAt (comp3World false false false) R (0, false) 3 ==
          diag (if false then false else !false)) = true := by
        have h := hB.1; unfold traceOf at h; dsimp only at h
        rw [comp3World_post4 false false false R 7 (by decide)] at h; exact h
      have hEq := rewardOnly_same_action_at (family := comp3Class) (false, true, false) (false, false, false) 7 R hRw
        fun k hk => by
          by_cases h4 : 4 ≤ k
          · rw [comp3World_post4 false true false R k h4, comp3World_post4 false false false R k h4, hUnA, hUnB]
            have hne3 : k ≠ 3 := by omega
            dsimp only [comp3World]; simp only [hne3, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
          · rw [comp3World_pre3 false true false R k (by omega), comp3World_pre3 false false false R k (by omega)]
            by_cases h0 : k = 0
            · subst h0; exact ⟨rfl, rfl, rfl⟩
            · by_cases h3 : k = 3
              · subst h3; exact ⟨rfl, rfl, rfl⟩
              · dsimp only [comp3World]; simp only [h0, h3, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
      have hcontra : diag true = diag false := hA.2.symm.trans (hEq.trans hB.2)
      exact Bool.noConfusion (congrArg Prod.fst hcontra)
    · exact .inl hA
  · exact hMonoCase (.inr (.inr hFr))
  · right
    show ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) comp3RepeatRef (0, false))
    intro hB
    have hrun : (stateAt (comp3World false false false) comp3RepeatRef (0, false) 7).2 = false := by decide
    have h := hB.1; unfold traceOf at h; dsimp only at h; rw [hrun] at h
    exact Bool.noConfusion h
  · right
    cases c
    · show ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) comp3Const0 (0, false))
      intro hB
      have hrun : actionAt (comp3World false false false) comp3Const0 (0, false) 7 = (true, true) := by decide
      have h := hB.2; unfold traceOf at h; dsimp only at h; rw [hrun] at h
      exact Bool.noConfusion (congrArg Prod.fst h)
    · show ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) comp3Const1 (0, false))
      intro hB
      have hrun : (stateAt (comp3World false false false) comp3Const1 (0, false) 7).2 = false := by decide
      have h := hB.1; unfold traceOf at h; dsimp only at h; rw [hrun] at h
      exact Bool.noConfusion h
  · obtain ⟨_, pNW, _, rfl⟩ := hNW
    cases pNW
    have hRout : IsUncoupledRouter comp3Constituents comp3WiringRouter :=
      ⟨2, fun j => j.val == 1, fun _ => Bool × Bool, fun _ a => a, fun _ _ => true,
        comp3WiringCombine, comp3WiringCombine_legal, rfl⟩
    have hWireEq : ∀ (t : Nat) (p : Percept comp3Iface) (m : comp3Const0.Memory × comp3Const1.Memory),
        (if p.obs == ⟨1, by decide⟩ then (comp3Const1.act m.2 p).1 else (comp3Const0.act m.1 p).1) =
        comp3WiringCombine t p (fun j : Fin 2 =>
          ((comp3Constituents.agent (j.val == 1)).act (match j with | ⟨0, _⟩ => m.1 | ⟨1, _⟩ => m.2) p).1) := by
      intro t p m
      have hl0 : p.available.allow (comp3Const0.act m.1 p).1 = true := comp3Const0.legal m.1 p
      have hl1 : p.available.allow (comp3Const1.act m.2 p).1 = true := comp3Const1.legal m.2 p
      show (if p.obs == ⟨1, by decide⟩ then (comp3Const1.act m.2 p).1 else (comp3Const0.act m.1 p).1) =
        if p.obs == ⟨1, by decide⟩ then
          if p.available.allow (comp3Const1.act m.2 p).1 then (comp3Const1.act m.2 p).1 else pickBool2 p.available
        else
          if p.available.allow (comp3Const0.act m.1 p).1 then (comp3Const0.act m.1 p).1 else pickBool2 p.available
      simp only [hl0, hl1, ↓reduceIte]
    have htrEq : ∀ (aInit k1 k2 : Bool),
        traceOf (comp3World aInit k1 k2) (comp3NaiveWiring.wired PUnit.unit) (0, false) =
        traceOf (comp3World aInit k1 k2) comp3WiringRouter (0, false) := by
      intro aInit k1 k2
      let W := comp3World aInit k1 k2
      change traceOf W (comp3NaiveWiring.wired PUnit.unit) (0, false) = traceOf W comp3WiringRouter (0, false)
      have hsync : ∀ t,
          stateAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) t = stateAt W comp3WiringRouter (0, false) t ∧
          (memoryAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) t).1 = (memoryAt W comp3WiringRouter (0, false) t).2 ⟨0, by decide⟩ ∧
          (memoryAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) t).2 = (memoryAt W comp3WiringRouter (0, false) t).2 ⟨1, by decide⟩ := by
        intro t
        induction t with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ n ih =>
          obtain ⟨hs, hm0, hm1⟩ := ih
          have hact : actionAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) n = actionAt W comp3WiringRouter (0, false) n := by
            rw [actionAt_eq, uncoupledRouterK_act_eq, hs]
            let p := W.percept (stateAt W comp3WiringRouter (0, false) n)
            let m : comp3Const0.Memory × comp3Const1.Memory := memoryAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) n
            change (if p.obs == ⟨1, by decide⟩ then (comp3Const1.act m.2 p).1 else (comp3Const0.act m.1 p).1) =
              comp3WiringCombine n p (fun j : Fin 2 =>
                ((comp3Constituents.agent (j.val == 1)).act ((memoryAt W comp3WiringRouter (0, false) n).2 j) p).1)
            rw [hWireEq n p m]
            refine congrArg (comp3WiringCombine n p) ?_
            funext j
            rcases j with ⟨v, hv⟩
            have hv2 : v = 0 ∨ v = 1 := by omega
            rcases hv2 with rfl | rfl
            · dsimp only; exact congrArg (fun x => (comp3Const0.act x p).1) hm0
            · dsimp only; exact congrArg (fun x => (comp3Const1.act x p).1) hm1
          refine ⟨?_, ?_, ?_⟩
          · change W.step (stateAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) n)
              (actionAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) n) =
              W.step (stateAt W comp3WiringRouter (0, false) n) (actionAt W comp3WiringRouter (0, false) n)
            rw [hs, hact]
          · rw [memoryAt_succ, uncoupledRouterK_mem_succ]
            show (comp3Const0.act _ _).2 = (comp3Const0.act _ _).2
            rw [hs, hm0]
          · rw [memoryAt_succ, uncoupledRouterK_mem_succ]
            show (comp3Const1.act _ _).2 = (comp3Const1.act _ _).2
            rw [hs, hm1]
      funext t
      obtain ⟨hs, hm0, hm1⟩ := hsync t
      refine Prod.ext hs ?_
      change actionAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) t = actionAt W comp3WiringRouter (0, false) t
      rw [actionAt_eq, uncoupledRouterK_act_eq, hs]
      let p := W.percept (stateAt W comp3WiringRouter (0, false) t)
      let m : comp3Const0.Memory × comp3Const1.Memory := memoryAt W (comp3NaiveWiring.wired PUnit.unit) (0, false) t
      change (if p.obs == ⟨1, by decide⟩ then (comp3Const1.act m.2 p).1 else (comp3Const0.act m.1 p).1) =
        comp3WiringCombine t p (fun j : Fin 2 =>
          ((comp3Constituents.agent (j.val == 1)).act ((memoryAt W comp3WiringRouter (0, false) t).2 j) p).1)
      rw [hWireEq t p m]
      refine congrArg (comp3WiringCombine t p) ?_
      funext j
      rcases j with ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by omega
      rcases hv2 with rfl | rfl
      · dsimp only; exact congrArg (fun x => (comp3Const0.act x p).1) hm0
      · dsimp only; exact congrArg (fun x => (comp3Const1.act x p).1) hm1
    rw [htrEq false true false, htrEq false false false]
    exact comp3_router_fails_pair comp3WiringRouter hRout
  · exact comp3_router_fails_pair R hRout

private theorem comp3_goalWellFormed : GoalWellFormed comp3Class 8 comp3Goal := by
  refine ⟨fun i tr1 tr2 heq hg => ?_, fun first second hw hstart tr hg => ?_⟩
  · unfold comp3Goal at hg ⊢
    rw [← heq 7 (by decide)]
    exact hg
  · have hEq : first = second := by
      rcases first with ⟨a1, k1, k2⟩
      rcases second with ⟨a2, k1', k2'⟩
      have ha : a1 = a2 := by
        have hP := probe_world_eq
          (fun (W : World comp3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨0, by decide⟩ ∧
            (W.percept s).available.allow (diag a1) = true ∧
            (W.percept s).available.allow (diag (!a1)) = false)
          hw ⟨(0, false), rfl, by simp [singletonMask], by cases a1 <;> rfl⟩
        obtain ⟨⟨t, u⟩, hobs, hall1, hall2⟩ := hP
        dsimp only [comp3World] at hobs hall1 hall2
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte, singletonMask] at hall1
          have := eq_of_beq hall1; exact congrArg Prod.fst this
        · simp only [ht0, ↓reduceIte] at hobs hall1 hall2
          by_cases ht3 : t = 3
          · simp only [ht3, ↓reduceIte, diagMask, diag, beq_self_eq_true] at hall2
            exact Bool.noConfusion hall2
          · simp only [ht3, ↓reduceIte] at hobs hall1
            by_cases ht4 : t = 4
            · simp only [ht4, ↓reduceIte, singletonMask] at hall1
              have := eq_of_beq hall1; exact congrArg Prod.fst this
            · simp only [ht4, ↓reduceIte] at hobs
              split at hobs <;> simp at hobs
      subst ha
      have hk1 : k1 = k1' := by
        have hP : ∀ (b c : Bool),
            (∃ s : (comp3World a1 b c).State,
              ((comp3World a1 b c).percept s).obs = ⟨2, by decide⟩ ∧
              ((comp3World a1 b c).percept s).available.allow (diag (!a1)) = true) ↔ b = false := by
          intro b c
          constructor
          · rintro ⟨⟨t, u⟩, hobs, hall⟩
            dsimp only [comp3World] at hobs hall
            by_cases ht0 : t = 0
            · simp only [ht0, ↓reduceIte] at hobs; simp at hobs
            · simp only [ht0, ↓reduceIte] at hobs hall
              by_cases ht3 : t = 3
              · simp only [ht3, ↓reduceIte] at hobs
                cases b
                · rfl
                · simp at hobs
              · simp only [ht3, ↓reduceIte] at hobs hall
                by_cases ht4 : t = 4
                · simp only [ht4, ↓reduceIte, singletonMask] at hall
                  cases a1 <;> exact Bool.noConfusion hall
                · simp only [ht4, ↓reduceIte] at hobs
                  split at hobs <;> simp at hobs
          · intro hb; subst hb
            exact ⟨(3, false), rfl, by cases a1 <;> rfl⟩
        cases k1 <;> cases k1'
        · rfl
        · exfalso
          exact Bool.noConfusion ((hP true k2').mp (probe_world_eq
            (fun (W : World comp3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩ ∧
              (W.percept s).available.allow (diag (!a1)) = true) hw ((hP false k2).mpr rfl)))
        · exfalso
          exact Bool.noConfusion ((hP true k2).mp (probe_world_eq
            (fun (W : World comp3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩ ∧
              (W.percept s).available.allow (diag (!a1)) = true) hw.symm ((hP false k2').mpr rfl)))
        · rfl
      subst hk1
      have hk2 : k2 = k2' := by
        have hP : ∀ (b : Bool),
            (∃ s : (comp3World a1 k1 b).State,
              ((comp3World a1 k1 b).percept s).obs = ⟨2, by decide⟩ ∧
              ((comp3World a1 k1 b).percept s).available.allow (diag (!a1)) = false) ↔ b = false := by
          intro b
          constructor
          · rintro ⟨⟨t, u⟩, hobs, hall⟩
            dsimp only [comp3World] at hobs hall
            by_cases ht0 : t = 0
            · simp only [ht0, ↓reduceIte] at hobs; simp at hobs
            · simp only [ht0, ↓reduceIte] at hobs hall
              by_cases ht3 : t = 3
              · simp only [ht3, ↓reduceIte, diagMask, diag, beq_self_eq_true] at hall
                exact Bool.noConfusion hall
              · simp only [ht3, ↓reduceIte] at hobs hall
                by_cases ht4 : t = 4
                · simp only [ht4, ↓reduceIte] at hobs
                  cases u
                  · simp at hobs
                  · cases b
                    · rfl
                    · simp at hobs
                · simp only [ht4, ↓reduceIte] at hobs
                  split at hobs <;> simp at hobs
          · intro hb; subst hb
            exact ⟨(4, true), rfl, by cases a1 <;> rfl⟩
        cases k2 <;> cases k2'
        · rfl
        · exfalso
          exact Bool.noConfusion ((hP true).mp (probe_world_eq
            (fun (W : World comp3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩ ∧
              (W.percept s).available.allow (diag (!a1)) = false) hw ((hP false).mpr rfl)))
        · exfalso
          exact Bool.noConfusion ((hP true).mp (probe_world_eq
            (fun (W : World comp3Iface) => ∃ s : W.State, (W.percept s).obs = ⟨2, by decide⟩ ∧
              (W.percept s).available.allow (diag (!a1)) = false) hw.symm ((hP false).mpr rfl)))
        · rfl
      subst hk2; rfl
    subst hEq; exact hg

private theorem comp3_constituents_ok :
    HasDistinctConstituents comp3Class 8 comp3Constituents ∧
    NaiveWiringCoversDistinct comp3Class 8 comp3Envelope comp3NaiveWiring := by
  refine ⟨⟨false, true, by decide, (false, false, false), 3, by decide, ?_⟩,
    ⟨(), trivial, ?_, false, by simp [comp3NaiveWiring], true, by simp [comp3NaiveWiring],
      by decide, ⟨(false, false, false), 3, by decide, ?_⟩, ?_, ?_⟩⟩
  · intro h
    have h2 := congrArg Prod.snd h
    have ha0 : actionAt (comp3World false false false) comp3Const0 (0, false) 3 = (true, true) := by decide
    have ha1 : actionAt (comp3World false false false) comp3Const1 (0, false) 3 = (false, false) := by decide
    change actionAt (comp3World false false false) comp3Const0 (0, false) 3 =
      actionAt (comp3World false false false) comp3Const1 (0, false) 3 at h2
    rw [ha0, ha1] at h2
    exact Bool.noConfusion (congrArg Prod.fst h2)
  · intro f g hfg ps t
    have hmemF : false ∈ comp3NaiveWiring.members () := by simp [comp3NaiveWiring]
    have hmemT : true ∈ comp3NaiveWiring.members () := by simp [comp3NaiveWiring]
    have hdrv : ∀ k,
        (driven (comp3NaiveWiring.wire () f) ps k).1 = driven (f false hmemF) ps k ∧
        (driven (comp3NaiveWiring.wire () f) ps k).2 = driven (f true hmemT) ps k := by
      intro k; induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · show ((f false hmemF).act (driven (comp3NaiveWiring.wire () f) ps n).1 (ps n)).2 =
            ((f false hmemF).act (driven (f false hmemF) ps n) (ps n)).2
          rw [ih.1]
        · show ((f true hmemT).act (driven (comp3NaiveWiring.wire () f) ps n).2 (ps n)).2 =
            ((f true hmemT).act (driven (f true hmemT) ps n) (ps n)).2
          rw [ih.2]
    have hdrvG : ∀ k,
        (driven (comp3NaiveWiring.wire () g) ps k).1 = driven (g false hmemF) ps k ∧
        (driven (comp3NaiveWiring.wire () g) ps k).2 = driven (g true hmemT) ps k := by
      intro k; induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · show ((g false hmemF).act (driven (comp3NaiveWiring.wire () g) ps n).1 (ps n)).2 =
            ((g false hmemF).act (driven (g false hmemF) ps n) (ps n)).2
          rw [ih.1]
        · show ((g true hmemT).act (driven (comp3NaiveWiring.wire () g) ps n).2 (ps n)).2 =
            ((g true hmemT).act (driven (g true hmemT) ps n) (ps n)).2
          rw [ih.2]
    unfold response
    show (if (ps t).obs == ⟨1, by decide⟩ then
        ((f true hmemT).act (driven (comp3NaiveWiring.wire () f) ps t).2 (ps t)).1
        else ((f false hmemF).act (driven (comp3NaiveWiring.wire () f) ps t).1 (ps t)).1) =
      (if (ps t).obs == ⟨1, by decide⟩ then
        ((g true hmemT).act (driven (comp3NaiveWiring.wire () g) ps t).2 (ps t)).1
        else ((g false hmemF).act (driven (comp3NaiveWiring.wire () g) ps t).1 (ps t)).1)
    rw [(hdrv t).1, (hdrv t).2, (hdrvG t).1, (hdrvG t).2]
    have h0 : ((f false hmemF).act (driven (f false hmemF) ps t) (ps t)).1 =
        ((g false hmemF).act (driven (g false hmemF) ps t) (ps t)).1 := hfg false hmemF ps t
    have h1 : ((f true hmemT).act (driven (f true hmemT) ps t) (ps t)).1 =
        ((g true hmemT).act (driven (g true hmemT) ps t) (ps t)).1 := hfg true hmemT ps t
    rw [h0, h1]
  · intro h
    have h2 := congrArg Prod.snd h
    have ha0 : actionAt (comp3World false false false) comp3Const0 (0, false) 3 = (true, true) := by decide
    have ha1 : actionAt (comp3World false false false) comp3Const1 (0, false) 3 = (false, false) := by decide
    change actionAt (comp3World false false false) comp3Const0 (0, false) 3 =
      actionAt (comp3World false false false) comp3Const1 (0, false) 3 at h2
    rw [ha0, ha1] at h2
    exact Bool.noConfusion (congrArg Prod.fst h2)
  · refine ⟨comp3Const1, ⟨comp3C1Codec, by show 1 ≤ 2; decide, by show 1 ≤ 4; decide,
      by show 1 ≤ 4; decide, by show 1 ≤ 2; decide, by show 1 ≤ 1; decide⟩,
      (false, false, false), 3, by decide, ?_⟩
    intro h
    have h2 := congrArg Prod.snd h
    have hf : substConstituent (comp3NaiveWiring.members ()) false comp3Const1 =
        (fun _ _ => comp3Const1) := by
      funext c _
      cases c <;> simp [substConstituent, comp3Constituents]
    rw [hf] at h2
    have h1 : actionAt (comp3World false false false) (comp3NaiveWiring.wired ()) (0, false) 3 = (true, true) := by decide
    have h2' : actionAt (comp3World false false false)
        (comp3NaiveWiring.wire () (fun _ _ => comp3Const1)) (0, false) 3 = (false, false) := by decide
    unfold traceOf at h2; dsimp only at h2; rw [h1, h2'] at h2
    exact Bool.noConfusion (congrArg Prod.fst h2)
  · refine ⟨comp3Const0, ⟨comp3C0Codec, by show 1 ≤ 2; decide, by show 1 ≤ 4; decide,
      by show 1 ≤ 4; decide, by show 1 ≤ 2; decide, by show 1 ≤ 1; decide⟩,
      (false, true, true), 7, by decide, ?_⟩
    intro h
    have h2 := congrArg Prod.snd h
    have hf : substConstituent (comp3NaiveWiring.members ()) true comp3Const0 =
        (fun _ _ => comp3Const0) := by
      funext c _
      cases c <;> simp [substConstituent, comp3Constituents]
    rw [hf] at h2
    have h1 : actionAt (comp3World false true true) (comp3NaiveWiring.wired ()) (0, false) 7 = (false, false) := by decide
    have h2' : actionAt (comp3World false true true)
        (comp3NaiveWiring.wire () (fun _ _ => comp3Const0)) (0, false) 7 = (true, true) := by decide
    unfold traceOf at h2; dsimp only at h2; rw [h1, h2'] at h2
    exact Bool.noConfusion (congrArg Prod.fst h2)

private theorem comp3_nonDecomposable :
    HighProbSliceNonDecomposable comp3Class comp3Constituents comp3Slice := by
  intro hCov
  obtain ⟨RivalSeed, rivalDist, cover, hC, hOk⟩ := hCov (false, false, false)
  have h1 : (1 : Rat) ≤ rivalDist.failProb (fun s =>
      ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) (cover s) (0, false))) := by
    have hall : ∀ s ∈ rivalDist.support,
        ¬ comp3Goal (false, false, false) (traceOf (comp3World false false false) (cover s) (0, false)) := by
      intro s hs
      obtain ⟨c, hc⟩ := hC s hs
      rw [hc]
      cases c
      · intro hB
        have hrun : actionAt (comp3World false false false) comp3Const0 (0, false) 7 = (true, true) := by decide
        have h := hB.2
        change actionAt (comp3World false false false) comp3Const0 (0, false) 7 =
          diag (if false == false then false else !false) at h
        rw [hrun] at h
        exact Bool.noConfusion (congrArg Prod.fst h)
      · intro hB
        have hrun : (stateAt (comp3World false false false) comp3Const1 (0, false) 7).2 = false := by decide
        have h := hB.1
        change (stateAt (comp3World false false false) comp3Const1 (0, false) 7).2 = true at h
        rw [hrun] at h
        exact Bool.noConfusion h
    unfold SeedDist.failProb
    rw [rat_sum_eq_of_pointwise rivalDist.support _ rivalDist.weight fun s hs => by
      simp only [hall s hs, not_false_eq_true, ↓reduceIte]]
    rw [rivalDist.sumOne]
    exact Rat.le_refl
  exact (Rat.not_lt.mpr (Rat.le_trans h1 hOk)) (by decide)

theorem c3 : frame2.Meets case3 := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, comp3_goalWellFormed⟩,
    fun s => ⟨⟨comp3Codec, by show 2 ≤ 2; decide, by show 2 ≤ 4; decide, by show 2 ≤ 4; decide,
      by show 2 ≤ 2; decide, by show 2 ≤ 2; decide⟩, fun _ _ => by show 3 ≤ 6; decide⟩,
    ?_, ?_, fun _ => comp3_constituents_ok, fun _ => comp3_nonDecomposable, ?_, ?_⟩
  · intro ⟨aInit, k1, k2⟩
    have h7 : fin8UniformDist.failProb (fun s : Fin 8 =>
        ¬ comp3Goal (aInit, k1, k2) (traceOf (comp3World aInit k1 k2) (comp3CandAgent (s.val == 7)) (0, false))) ≤
        oneEighth := by
      unfold SeedDist.failProb fin8UniformDist
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
      have hok : comp3Goal (aInit, k1, k2) (traceOf (comp3World aInit k1 k2) (comp3CandAgent false) (0, false)) := by
        have h := comp3Cand_jointTrace false (Bijection.id (Bool × Bool)) (Bijection.id (Fin 3)) aInit k1 k2
        rw [jointTrace_id] at h
        have hsimp : ∀ b, (b != false) = b := fun b => by cases b <;> rfl
        rw [hsimp] at h
        exact h
      have h0 : ((⟨0, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h1 : ((⟨1, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h2 : ((⟨2, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h3 : ((⟨3, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h4 : ((⟨4, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h5 : ((⟨5, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h6 : ((⟨6, by decide⟩ : Fin 8).val == 7) = false := rfl
      simp only [h0, h1, h2, h3, h4, h5, h6, hok, not_true_eq_false, ↓reduceIte, Rat.zero_add]
      by_cases hbad : ¬ comp3Goal (aInit, k1, k2) (traceOf (comp3World aInit k1 k2) (comp3CandAgent true) (0, false))
      · simp only [show ((⟨7, by decide⟩ : Fin 8).val == 7) = true from rfl, hbad]
        exact Rat.le_refl
      · simp only [show ((⟨7, by decide⟩ : Fin 8).val == 7) = true from rfl, hbad, ↓reduceIte]
        decide
    exact Rat.le_trans h7 (by decide)
  · intro RivalSeed rivalDist rival hR hAll
    have hsum := failProb_sum_ge_one rivalDist _ _ fun s hs => comp3_rival_fails_pair (rival s) (hR s hs)
    have hq : oneQuarter + oneQuarter < 1 := by rw [Rat.add_def]; decide
    exact not_both_le_of_sum_ge_one hsum hq ⟨hAll (false, true, false), hAll (false, false, false)⟩
  · intro _
    exact not_highProbFactorized_of_beats_routers fun RivalSeed rivalDist rival hRout hAll => by
      have hsum := failProb_sum_ge_one rivalDist _ _ fun s hs => comp3_router_fails_pair (rival s) (hRout s hs)
      have hq : oneQuarter + oneQuarter < 1 := by rw [Rat.add_def]; decide
      exact not_both_le_of_sum_ge_one hsum hq ⟨hAll (false, true, false), hAll (false, false, false)⟩
  · intro (π : Bijection (Bool × Bool)) (σ : Bijection (Fin 3)) ⟨aInit, k1, k2⟩
    have h7 : fin8UniformDist.failProb (fun s : Fin 8 =>
        ¬ comp3Goal (aInit, k1, k2)
          (jointTrace π σ (comp3World aInit k1 k2) (comp3CandAgent (s.val == 7)) (0, false))) ≤
        oneEighth := by
      unfold SeedDist.failProb fin8UniformDist
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
      have hok : comp3Goal (aInit, k1, k2)
          (jointTrace π σ (comp3World aInit k1 k2) (comp3CandAgent false) (0, false)) := by
        have h := comp3Cand_jointTrace false π σ aInit k1 k2
        have hsimp : ∀ b, (b != false) = b := fun b => by cases b <;> rfl
        rw [hsimp] at h
        exact h
      have h0 : ((⟨0, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h1 : ((⟨1, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h2 : ((⟨2, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h3 : ((⟨3, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h4 : ((⟨4, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h5 : ((⟨5, by decide⟩ : Fin 8).val == 7) = false := rfl
      have h6 : ((⟨6, by decide⟩ : Fin 8).val == 7) = false := rfl
      simp only [h0, h1, h2, h3, h4, h5, h6, hok, not_true_eq_false, ↓reduceIte, Rat.zero_add]
      by_cases hbad : ¬ comp3Goal (aInit, k1, k2)
          (jointTrace π σ (comp3World aInit k1 k2) (comp3CandAgent true) (0, false))
      · simp only [show ((⟨7, by decide⟩ : Fin 8).val == 7) = true from rfl, hbad]
        exact Rat.le_refl
      · simp only [show ((⟨7, by decide⟩ : Fin 8).val == 7) = true from rfl, hbad, ↓reduceIte]
        decide
    exact Rat.le_trans h7 (by decide)

end AcornVerif.Intent.Frame2.Cases
