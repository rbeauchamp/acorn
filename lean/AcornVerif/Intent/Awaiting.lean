module

public import AcornContractsVerif.LeanIntentBridge

@[expose] public section

namespace AcornVerif.Intent

open LeanIntent LeanIntent.Implementation

def onlyAwaiting (awaiting : List Lean.Name) (fs : List Finding) : Bool :=
  fs.all (fun f => awaiting.any fun d => f == .unimplemented d) &&
    awaiting.all fun d => fs.contains (.unimplemented d)

theorem onlyAwaiting_iff {awaiting : List Lean.Name} {fs : List Finding} :
    onlyAwaiting awaiting fs = true ↔
      (∀ f ∈ fs, ∃ d ∈ awaiting, f = .unimplemented d) ∧
        ∀ d ∈ awaiting, Finding.unimplemented d ∈ fs := by
  simp [onlyAwaiting]

theorem implemented_of_onlyAwaiting {awaiting ds : List Lean.Name} {vs : List Entry}
    {as : List AwaitingEntry} (h : onlyAwaiting awaiting (findings ds vs as) = true)
    (hno : (report ds vs as).awaiting = []) :
    as = [] ∧ ds ≠ [] ∧ (∀ d ∈ awaiting, d ∈ ds ∧ ∀ v ∈ vs, v.deliverable ≠ some d) ∧
      (∀ d ∈ ds, d ∉ awaiting → ∃ v, implementing vs d = [v]) ∧
      ∀ v ∈ vs, (∃ d ∈ ds, v.deliverable = some d) ∧ v.subject.isSome = true := by
  obtain ⟨hall, hlisted⟩ := onlyAwaiting_iff.mp h
  have mem_of_deliverable {d : Lean.Name} (hd : d ∈ ds) {f : Finding}
      (hf : f ∈ deliverableFindings vs as d) : f ∈ findings ds vs as := by
    unfold findings
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, hf⟩)))
  have mem_of_entry {v : Entry} (hv : v ∈ vs) {f : Finding} (hf : f ∈ entryFindings ds v) :
      f ∈ findings ds vs as := by
    unfold findings
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hf⟩))
  have mem_of_awaiting {a : AwaitingEntry} (ha : a ∈ as) {f : Finding}
      (hf : f ∈ awaitingFindings ds a) : f ∈ findings ds vs as := by
    unfold findings
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hf⟩)
  have deliverable_nil {d : Lean.Name} (hd : d ∈ ds) (hna : d ∉ awaiting) :
      deliverableFindings vs as d = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun f hf => by
      obtain ⟨d', hd', heq⟩ := hall f (mem_of_deliverable hd hf)
      subst heq
      unfold deliverableFindings at hf
      simp only [List.mem_append] at hf
      rcases hf with ((hf | hf) | hf) | hf <;> split at hf
      · rw [List.mem_singleton] at hf
        cases hf
        exact hna hd'
      · exact List.not_mem_nil hf
      · exact Finding.noConfusion (List.mem_singleton.mp hf)
      · exact List.not_mem_nil hf
      · exact Finding.noConfusion (List.mem_singleton.mp hf)
      · exact List.not_mem_nil hf
      · exact Finding.noConfusion (List.mem_singleton.mp hf)
      · exact List.not_mem_nil hf
  have has : as = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
    have ha_nil : awaitingFindings ds a = [] := List.eq_nil_iff_forall_not_mem.mpr fun f hf => by
      obtain ⟨_, _, heq⟩ := hall f (mem_of_awaiting ha hf)
      subst heq
      unfold awaitingFindings at hf
      split at hf <;> simp at hf
    obtain ⟨d, hd, had⟩ := awaitingFindings_eq_nil_iff.mp ha_nil
    have hna : d ∉ awaiting := fun hda => (findings_sound (hlisted d hda)).2.2 a ha had
    have hone := deliverableFindings_eq_nil_iff.mp (deliverable_nil hd hna)
    have hpos : 0 < (awaitingFor as d).length :=
      List.length_pos_of_mem (mem_awaitingFor.mpr ⟨ha, had⟩)
    obtain ⟨a', ha'⟩ := List.length_eq_one_iff.mp (by omega : (awaitingFor as d).length = 1)
    have hrep : (d, a'.name, a'.reason) ∈ (report ds vs as).awaiting :=
      mem_awaiting.mpr ⟨hd, a', ha', rfl, rfl⟩
    rw [hno] at hrep
    exact List.not_mem_nil hrep
  refine ⟨has, fun hnil => ?_, fun d hd => ?_, fun d hd hna => ?_, fun v hv => ?_⟩
  · have hf : Finding.noDeliverable ∈ findings ds vs as := by
      unfold findings
      simp [hnil]
    obtain ⟨_, _, heq⟩ := hall _ hf
    exact Finding.noConfusion heq
  · have hs := findings_sound (hlisted d hd)
    exact ⟨hs.1, hs.2.1⟩
  · have hone := deliverableFindings_eq_nil_iff.mp (deliverable_nil hd hna)
    subst has
    simp only [awaitingFor, List.filter_nil, List.length_nil, Nat.add_zero] at hone
    exact List.length_eq_one_iff.mp hone
  · refine entryFindings_eq_nil_iff.mp (List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_)
    obtain ⟨_, _, heq⟩ := hall f (mem_of_entry hv hf)
    subst heq
    unfold entryFindings at hf
    split at hf <;> split at hf <;> simp at hf

def expectedAwaiting (allowed : List (Lean.Name × String))
    (actual : List (Lean.Name × Lean.Name × String)) : Bool :=
  actual.all (fun p => allowed.contains (p.1, p.2.2)) &&
    allowed.all fun p => actual.any fun q => q.1 == p.1 && q.2.2 == p.2

theorem expectedAwaiting_iff {allowed : List (Lean.Name × String)}
    {actual : List (Lean.Name × Lean.Name × String)} :
    expectedAwaiting allowed actual = true ↔
      (∀ d n r, (d, n, r) ∈ actual → (d, r) ∈ allowed) ∧
        ∀ d r, (d, r) ∈ allowed → ∃ n, (d, n, r) ∈ actual := by
  simp only [expectedAwaiting, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq, Prod.forall, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun d n r h => h1 d n r h, fun d r h => ?_⟩
    obtain ⟨d', n, r', hmem, rfl, rfl⟩ := h2 d r h
    exact ⟨n, hmem⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun d n r h => h1 d n r h, fun d r h => ?_⟩
    obtain ⟨n, hmem⟩ := h2 d r h
    exact ⟨d, n, r, hmem, rfl, rfl⟩

theorem accounted_of_expectedAwaiting {allowed : List (Lean.Name × String)}
    {ds : List Lean.Name} {vs : List Entry} {as : List AwaitingEntry}
    (hf : findings ds vs as = [])
    (h : expectedAwaiting allowed (report ds vs as).awaiting = true) :
    ds ≠ [] ∧
      (∀ d r, (d, r) ∈ allowed →
        d ∈ ds ∧ (∃ a, awaitingFor as d = [a] ∧ a.reason = r) ∧
          ∀ v ∈ vs, v.deliverable ≠ some d) ∧
      (∀ a ∈ as, ∃ d ∈ ds, a.deliverable = some d ∧ (d, a.reason) ∈ allowed) ∧
      (∀ d ∈ ds, (∀ r, (d, r) ∉ allowed) →
        ∃ v c, implementing vs d = [v] ∧ v.subject = some c ∧
          ∀ a ∈ as, a.deliverable ≠ some d) ∧
      ∀ v ∈ vs, (∃ d ∈ ds, v.deliverable = some d) ∧ v.subject.isSome = true := by
  obtain ⟨hact, hall⟩ := expectedAwaiting_iff.mp h
  obtain ⟨hne, hcount, hv, ha⟩ := findings_eq_nil_iff.mp hf
  refine ⟨hne, ?_, ?_, ?_, hv⟩
  · intro d r hmem
    obtain ⟨n, hn⟩ := hall d r hmem
    obtain ⟨hd, a, haw, _, har⟩ := mem_awaiting.mp hn
    refine ⟨hd, ⟨a, haw, har⟩, fun v hvv hvd => ?_⟩
    have hpos_i : 0 < (implementing vs d).length :=
      List.length_pos_of_mem (mem_implementing.mpr ⟨hvv, hvd⟩)
    have hpos_a : (awaitingFor as d).length = 1 := by simp [haw]
    rw [length_implementing] at hpos_i
    rw [length_awaitingFor] at hpos_a
    rcases hcount d hd with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
  · intro a has
    obtain ⟨d, hd, had⟩ := ha a has
    have hpos_a : 0 < (awaitingFor as d).length :=
      List.length_pos_of_mem (mem_awaitingFor.mpr ⟨has, had⟩)
    rw [length_awaitingFor] at hpos_a
    have hone_a : (awaitingFor as d).length = 1 := by
      rw [length_awaitingFor]
      rcases hcount d hd with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
    obtain ⟨a', ha'⟩ := List.length_eq_one_iff.mp hone_a
    have ha_eq : a = a' := by
      have : a ∈ awaitingFor as d := mem_awaitingFor.mpr ⟨has, had⟩
      rw [ha', List.mem_singleton] at this
      exact this
    subst ha_eq
    have hrep : (d, a.name, a.reason) ∈ (report ds vs as).awaiting :=
      mem_awaiting.mpr ⟨hd, a, ha', rfl, rfl⟩
    exact ⟨d, hd, had, hact d a.name a.reason hrep⟩
  · intro d hd hna
    rcases listed_of_nil hf hd with
        ⟨_, c, _, _, _, hrep, hnoa⟩ | ⟨a, _, _, hrep, _⟩
    · obtain ⟨v', hv', _, hv'c⟩ := (mem_implementations.mp hrep).2
      exact ⟨v', c, hv', hv'c, hnoa⟩
    · exact absurd (hact d a.name a.reason hrep) (hna a.reason)

end AcornVerif.Intent
