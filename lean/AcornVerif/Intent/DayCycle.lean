module

public import AcornContractsVerif.LeanIntentBridge

@[expose] public section

namespace AcornVerif.Intent.DayCycle

open LeanIntent

structure DayWorld (Ctx Act Obs E : Type) where
  length : Nat
  night : Nat → Bool
  cost : Nat → Ctx → Act → E
  sees : Nat → Ctx → Obs

abbrev NightHalf (length start t : Nat) : Prop := (t + start) % length < length / 2

def quarter (length start t : Nat) : Nat := (t + start) % length * 4 / length

def halves (Ctx Act Obs E : Type) : Clause (DayWorld Ctx Act Obs E) :=
  ⟨"each day has a daytime half and a night half of equal length", fun w =>
    0 < w.length ∧ w.length % 2 = 0 ∧
      ∃ start, ∀ t, w.night t = true ↔ NightHalf w.length start t⟩

def nightCostsMore (Ctx Act Obs E : Type) [LT E] : Clause (DayWorld Ctx Act Obs E) :=
  ⟨"at night every action costs more energy", fun w =>
    ∀ c a t t', w.night t = true → w.night t' = false → w.cost t' c a < w.cost t c a⟩

def tellsDayFromNight (Ctx Act Obs E : Type) : Clause (DayWorld Ctx Act Obs E) :=
  ⟨"the agent can always tell day from night", fun w =>
    ∀ t t' c c', w.sees t c = w.sees t' c' → w.night t = w.night t'⟩

def seesQuarter (Ctx Act Obs E : Type) : Clause (DayWorld Ctx Act Obs E) :=
  ⟨"the agent can always see where in the day it is, at least to a quarter of the day", fun w =>
    ∃ start, ∀ t t' c c', w.sees t c = w.sees t' c' →
      quarter w.length start t = quarter w.length start t'⟩

def dayCycleFor (Ctx Act Obs E : Type) [LT E] : IntentRecord (DayWorld Ctx Act Obs E) where
  shape := .bundle (fun w => w.length) ⟨"night", Nat, Bool, fun w => w.night⟩
    [⟨"cost", Nat × Ctx × Act, E, fun w p => w.cost p.1 p.2.1 p.2.2⟩,
      ⟨"sees", Nat × Ctx, Obs, fun w p => w.sees p.1 p.2⟩]
  dom := []
  props := [halves Ctx Act Obs E, nightCostsMore Ctx Act Obs E, tellsDayFromNight Ctx Act Obs E,
    seesQuarter Ctx Act Obs E]
  vocab := [⟨"night half", Nat × Nat × Nat, fun p => NightHalf p.1 p.2.1 p.2.2⟩,
    ⟨"costs less", E × E, fun p => p.1 < p.2⟩,
    ⟨"in quarter", Nat × Nat × Nat × Nat, fun p => quarter p.1 p.2.1 p.2.2.1 = p.2.2.2⟩]

theorem exists_tick {length : Nat} (start k : Nat) (hk : k < length) :
    ∃ t, (t + start) % length = k := by
  refine ⟨k + (length - start % length), ?_⟩
  have hd := Nat.div_add_mod start length
  have hm := Nat.mod_lt start (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
  have e : k + (length - start % length) + start = k + length * (start / length + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

theorem exists_night_and_day {Ctx Act Obs E : Type} {w : DayWorld Ctx Act Obs E}
    (h : (halves Ctx Act Obs E).holds w) :
    ∃ t t', w.night t = true ∧ w.night t' = false := by
  obtain ⟨hpos, heven, s, hs⟩ := h
  obtain ⟨t, ht⟩ := exists_tick (length := w.length) s 0 hpos
  obtain ⟨t', ht'⟩ := exists_tick (length := w.length) s (w.length / 2) (by omega)
  refine ⟨t, t', (hs t).mpr ?_, ?_⟩
  · show (t + s) % w.length < w.length / 2
    omega
  · have : ¬ w.night t' = true := fun hn => by
      have : (t' + s) % w.length < w.length / 2 := (hs t').mp hn
      omega
    simpa using this

variable {Ctx Act Obs E : Type} [LT E]

theorem dayCycle_meets {w : DayWorld Ctx Act Obs E} :
    (dayCycleFor Ctx Act Obs E).Meets w ↔
      (0 < w.length ∧ w.length % 2 = 0 ∧
        ∃ start, ∀ t, w.night t = true ↔ NightHalf w.length start t) ∧
      (∀ c a t t', w.night t = true → w.night t' = false → w.cost t' c a < w.cost t c a) ∧
      (∀ t t' c c', w.sees t c = w.sees t' c' → w.night t = w.night t') ∧
      (∃ start, ∀ t t' c c', w.sees t c = w.sees t' c' →
        quarter w.length start t = quarter w.length start t') := by
  constructor
  · intro h
    exact ⟨h.2 _ (List.mem_cons_self ..),
      h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
      h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨(fun d hd => nomatch hd), fun p hp => ?_⟩
    simp only [dayCycleFor, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

theorem quarter_lt {length : Nat} (hpos : 0 < length) (start t : Nat) :
    quarter length start t < 4 := by
  unfold quarter
  rw [Nat.div_lt_iff_lt_mul hpos]
  have := Nat.mod_lt (t + start) hpos
  omega

theorem nightHalf_iff_quarter {length : Nat} (hpos : 0 < length) (heven : length % 2 = 0)
    (start t : Nat) : NightHalf length start t ↔ quarter length start t < 2 := by
  unfold NightHalf quarter
  rw [Nat.div_lt_iff_lt_mul hpos]
  omega

def quarterIndex (length start t : Nat) : Fin 4 := ⟨min (quarter length start t) 3, by omega⟩

def clockWorld (length start : Nat) (lo hi : E) (sight : Fin 4 → Obs) : DayWorld Ctx Act Obs E where
  length := length
  night t := decide (NightHalf length start t)
  cost t _ _ := if NightHalf length start t then hi else lo
  sees t _ := sight (quarterIndex length start t)

theorem clockWorld_meets {length start : Nat} {lo hi : E} {sight : Fin 4 → Obs}
    (hpos : 0 < length) (heven : length % 2 = 0) (hlt : lo < hi)
    (hsight : ∀ i j, sight i = sight j → i = j) :
    (dayCycleFor Ctx Act Obs E).Meets (clockWorld length start lo hi sight) := by
  have hq : ∀ t t', sight (quarterIndex length start t) = sight (quarterIndex length start t') →
      quarter length start t = quarter length start t' := by
    intro t t' h
    have h0 := congrArg Fin.val (hsight _ _ h)
    simp only [quarterIndex] at h0
    have h1 := quarter_lt hpos start t
    have h2 := quarter_lt hpos start t'
    omega
  refine dayCycle_meets.mpr ⟨⟨hpos, heven, start, fun t => decide_eq_true_iff⟩,
    fun c a t t' ht ht' => ?_, fun t t' c c' h => ?_, start, fun t t' c c' h => hq t t' h⟩
  · have hn : NightHalf length start t :=
      of_decide_eq_true (show decide (NightHalf length start t) = true from ht)
    have hd : ¬ NightHalf length start t' :=
      of_decide_eq_false (show decide (NightHalf length start t') = false from ht')
    show (if NightHalf length start t' then hi else lo) <
      (if NightHalf length start t then hi else lo)
    rw [ite_eq_right hd, ite_eq_left hn]
    exact hlt
  · show decide (NightHalf length start t) = decide (NightHalf length start t')
    rw [decide_eq_decide, nightHalf_iff_quarter hpos heven, nightHalf_iff_quarter hpos heven,
      hq t t' h]

def dayOrNightOnly (lo hi : E) (o₁ o₂ : Obs) : DayWorld Ctx Act Obs E :=
  { clockWorld (Ctx := Ctx) (Act := Act) 4 0 lo hi (fun _ => o₁) with
    sees := fun t _ => if NightHalf 4 0 t then o₁ else o₂ }

theorem dayCycle_refutes_dayOrNightOnly (c : Ctx) (lo hi : E) (o₁ o₂ : Obs) :
    ¬ (dayCycleFor Ctx Act Obs E).Meets (dayOrNightOnly lo hi o₁ o₂) := by
  intro h
  obtain ⟨-, -, -, s, hs⟩ := dayCycle_meets.mp h
  have n0 : NightHalf 4 0 0 := by decide
  have n1 : NightHalf 4 0 1 := by decide
  have same : (dayOrNightOnly (Ctx := Ctx) (Act := Act) lo hi o₁ o₂).sees 0 c =
      (dayOrNightOnly (Ctx := Ctx) (Act := Act) lo hi o₁ o₂).sees 1 c := by
    show (if NightHalf 4 0 0 then o₁ else o₂) = (if NightHalf 4 0 1 then o₁ else o₂)
    rw [ite_eq_left n0, ite_eq_left n1]
  have := hs 0 1 c c same
  simp only [dayOrNightOnly, clockWorld, quarter] at this
  omega

theorem dayCycle_o2 {lo hi : E} (hlt : lo < hi) (sight : Fin 4 → Obs) :
    O2 (dayCycleFor Ctx Act Obs E) := by
  refine (o2_correct _).mpr ⟨⟨clockWorld 2 0 lo hi sight, fun _ h => nomatch h⟩, ?_⟩
  intro p hp
  simp only [dayCycleFor, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨(2, 0, 0), show (0 + 0) % 2 < 2 / 2 by decide⟩
  · exact ⟨(lo, hi), hlt⟩
  · exact ⟨(4, 0, 0, 0), show quarter 4 0 0 = 0 by decide⟩

theorem dayCycle_o2Run {lo hi : E} (hlt : lo < hi) {sight : Fin 4 → Obs}
    (hsight : ∀ i j, sight i = sight j → i = j) : O2Run (dayCycleFor Ctx Act Obs E) :=
  o2Run_of_meets (clockWorld_meets (length := 2) (start := 0) (by decide) (by decide) hlt hsight)

theorem dayCycle_o3 (c : Ctx) (a : Act) {lo hi : E} (hirr : ¬ lo < lo) (sight : Fin 4 → Obs) :
    O3 (dayCycleFor Ctx Act Obs E) := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [dayCycleFor, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨{ clockWorld (Ctx := Ctx) (Act := Act) 2 0 lo hi sight with length := 0 },
      fun h => Nat.lt_irrefl 0 h.1⟩
  · exact ⟨{ clockWorld (Ctx := Ctx) (Act := Act) 2 0 lo hi sight with
      cost := fun _ _ _ => lo }, fun h => hirr (h c a 0 1 rfl rfl)⟩
  · exact ⟨{ clockWorld (Ctx := Ctx) (Act := Act) 2 0 lo hi sight with
      sees := fun _ _ => sight 0 }, fun h => Bool.noConfusion (h 0 1 c c rfl)⟩
  · refine ⟨{ clockWorld (Ctx := Ctx) (Act := Act) 2 0 lo hi sight with
      sees := fun _ _ => sight 0 }, fun ⟨s, hs⟩ => ?_⟩
    have := hs 0 1 c c rfl
    change (0 + s) % 2 * 4 / 2 = (1 + s) % 2 * 4 / 2 at this
    omega

theorem dayCycle_o4 (c : Ctx) (a : Act) (e : E) (o : Obs) (hirr : ∀ x : E, ¬ x < x) :
    O4 (dayCycleFor Ctx Act Obs E) := by
  refine o4_of_idle _ ⟨?_, ?_⟩ ?_
  · rintro ⟨l, n, co, se⟩ ⟨l', n', co', se'⟩ hl h
    have hn := h ⟨"night", Nat, Bool, fun w => w.night⟩ (List.mem_cons_self ..)
    have hc := h ⟨"cost", Nat × Ctx × Act, E, fun w p => w.cost p.1 p.2.1 p.2.2⟩
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs := h ⟨"sees", Nat × Ctx, Obs, fun w p => w.sees p.1 p.2⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    cases hl
    cases hn
    have hc' : co = co' := funext fun t => funext fun x => funext fun y =>
      congrFun hc (t, x, y)
    have hs' : se = se' := funext fun t => funext fun x => congrFun hs (t, x)
    subst hc' hs'
    rfl
  · intro m hm f
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨⟨0, f, fun _ _ _ => e, fun _ _ => o⟩, rfl⟩
    · exact ⟨⟨0, fun _ => false, fun t x y => f (t, x, y), fun _ _ => o⟩, rfl⟩
    · exact ⟨⟨0, fun _ => false, fun _ _ _ => e, fun t x => f (t, x)⟩, rfl⟩
  · rintro w ⟨m, hm, hig⟩ hw
    obtain ⟨h1, h2, h3, -⟩ := dayCycle_meets.mp hw
    obtain ⟨t, t', hn, hd⟩ := exists_night_and_day h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have : w.night t = w.night t' := hig t t'
      rw [hn, hd] at this
      exact Bool.noConfusion this
    · have : w.cost t c a = w.cost t' c a := hig (t, c, a) (t', c, a)
      have hlt := h2 c a t t' hn hd
      rw [this] at hlt
      exact hirr _ hlt
    · have : w.night t = w.night t' := h3 t t' c c (hig (t, c) (t', c))
      rw [hn, hd] at this
      exact Bool.noConfusion this

theorem dayCycle_not_o4_without_a_situation : ¬ O4 (dayCycleFor Empty Unit (Fin 4) Nat) :=
  not_o4_of_idle (w := clockWorld 2 0 0 1 id)
    ⟨⟨"cost", Nat × Empty × Unit, Nat, fun w p => w.cost p.1 p.2.1 p.2.2⟩,
      List.mem_cons_of_mem _ (List.mem_cons_self ..), fun x => nomatch x.2.1⟩
    (clockWorld_meets (by decide) (by decide) (by decide) fun _ _ h => h)

theorem dayCycle_not_o5_eq {lo hi : E} (hlt : lo < hi) {sight : Fin 4 → Obs}
    (hsight : ∀ i j, sight i = sight j → i = j) : ¬ O5 (dayCycleFor Ctx Act Obs E) .eq :=
  not_o5_eq (clockWorld_meets (length := 2) (start := 0) (by decide) (by decide) hlt hsight)
    (clockWorld_meets (length := 4) (start := 0) (by decide) (by decide) hlt hsight)
    (fun h => absurd (congrArg DayWorld.length h) (show (2 : Nat) ≠ 4 by decide))

theorem dayCycle_o5_widest : O5 (dayCycleFor Ctx Act Obs E) .widest := o5_widest _

end AcornVerif.Intent.DayCycle
