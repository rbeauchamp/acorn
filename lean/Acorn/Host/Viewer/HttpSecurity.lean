module

public import Acorn.Host.Viewer.BrowserStore
public import Acorn.Host.Viewer.ControlRequest
public import Acorn.Host.Viewer.Html
public import Acorn.Host.Viewer.HttpServer

@[expose] public section

namespace Acorn.Host.Viewer.HttpSecurity
open Acorn.Host.Viewer
open Std.Http

private theorem string_toList_eq_iff (a b : String) : a = b ↔ a.toList = b.toList :=
  ⟨fun h => congrArg String.toList h, fun h => by
    have := congrArg String.ofList h
    simpa [String.ofList_toList] using this⟩

private theorem char_toLower_eq_self_of_not_upper {c : Char}
    (hNotUpper : ¬ (65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90)) : c.toLower = c := by
  unfold Char.toLower
  split
  · rename_i hUpper
    have hGe : 65 ≤ c.val.toNat := hUpper.1
    have hLe : c.val.toNat ≤ 90 := hUpper.2
    exact False.elim (hNotUpper ⟨hGe, hLe⟩)
  · rfl

private theorem list_map_toLower_eq_self :
    ∀ (cs : List Char), (∀ c ∈ cs, ¬ (65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90)) →
      cs.map Char.toLower = cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨char_toLower_eq_self_of_not_upper (h c (List.mem_cons_self ..)),
      list_map_toLower_eq_self cs (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem toLower_eq_self_of_not_upper (s : String)
    (h : ∀ c ∈ s.toList, ¬ (65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90)) : s.toLower = s := by
  rw [string_toList_eq_iff]
  change (s.map Char.toLower).toList = s.toList
  rw [String.toList_map]
  exact list_map_toLower_eq_self s.toList h

private theorem toLower_append (a b : String) : (a ++ b).toLower = a.toLower ++ b.toLower := by
  rw [string_toList_eq_iff]
  change ((a ++ b).map Char.toLower).toList = (a.map Char.toLower ++ b.map Char.toLower).toList
  simp [String.toList_append, String.toList_map, List.map_append]

private theorem nat_repr_inj {m n : Nat} (h : Nat.repr m = Nat.repr n) : m = n := by
  have hList : Nat.toDigits 10 m = Nat.toDigits 10 n := by
    have := (string_toList_eq_iff (Nat.repr m) (Nat.repr n)).mp h
    simpa [Nat.toList_repr] using this
  have hEval := congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hList
  simpa [Nat.ofDigitChars_ten_toDigits] using hEval

private theorem uint16_toString_eq_repr (p : UInt16) : toString p = Nat.repr p.toNat := by
  rfl

private theorem uint16_toString_inj {p₁ p₂ : UInt16}
    (h : toString p₁ = toString p₂) : p₁ = p₂ := by
  have hNat : p₁.toNat = p₂.toNat := nat_repr_inj (by simpa [uint16_toString_eq_repr] using h)
  cases p₁ with
  | ofBitVec b₁ =>
    cases p₂ with
    | ofBitVec b₂ =>
      exact congrArg UInt16.ofBitVec (BitVec.eq_of_toNat_eq hNat)

private theorem uint16_toString_toLower (p : UInt16) : (toString p).toLower = toString p := by
  refine toLower_eq_self_of_not_upper (toString p) fun c hc => ?_
  have hc' : c ∈ Nat.toDigits 10 p.toNat := by
    simpa [uint16_toString_eq_repr, Nat.toList_repr] using hc
  have hDig : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hDig
  have hHi : c.val.toNat ≤ 57 := hDig.2
  omega

private theorem eq_of_append_colon {a b c d : List Char}
    (ha : ':' ∉ a) (hb : ':' ∉ b) (h : a ++ ':' :: c = b ++ ':' :: d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (hb (h.1 ▸ List.mem_cons_self ..))
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact False.elim (ha (h.1.symm ▸ List.mem_cons_self ..))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hTail⟩ := h
      have ⟨hEq1, hEq2⟩ := ih (fun hm => ha (List.mem_cons_of_mem _ hm))
        (fun hm => hb (List.mem_cons_of_mem _ hm)) hTail
      exact ⟨congrArg (x :: ·) hEq1, hEq2⟩

private theorem char_toLower_ne_of_ne_upper {c target : Char}
    (hTarget : ¬ (97 ≤ target.val.toNat ∧ target.val.toNat ≤ 122))
    (hNe : c ≠ target) : c.toLower ≠ target := by
  intro hEq
  unfold Char.toLower at hEq
  split at hEq
  · rename_i hUpper
    have hVal : c.val + 32 = target.val := by
      have := congrArg Char.val hEq
      simpa [Char.ofNat] using this
    have hNat := congrArg UInt32.toNat hVal
    have hGe : 65 ≤ c.val.toNat := hUpper.1
    have hLe : c.val.toNat ≤ 90 := hUpper.2
    rw [UInt32.toNat_add] at hNat
    change (c.val.toNat + 32) % 4294967296 = target.val.toNat at hNat
    exact hTarget (by omega)
  · exact hNe hEq

private theorem not_mem_toLower_of_not_mem {s : String} {target : Char}
    (hTarget : ¬ (97 ≤ target.val.toNat ∧ target.val.toNat ≤ 122))
    (hNotMem : target ∉ s.toList) : target ∉ s.toLower.toList := by
  intro hMem
  change target ∈ (s.map Char.toLower).toList at hMem
  rw [String.toList_map, List.mem_map] at hMem
  obtain ⟨c, hcMem, hcEq⟩ := hMem
  have hNe : c ≠ target := fun hEq => hNotMem (hEq ▸ hcMem)
  exact char_toLower_ne_of_ne_upper hTarget hNe hcEq

theorem allowedLoopbackHosts_zero : allowedLoopbackHosts 0 = [] := by
  rfl

theorem allowedLoopbackHosts_mem_iff (port : UInt16) (s : String) :
    s ∈ allowedLoopbackHosts port ↔
      port ≠ 0 ∧
      (s = "127.0.0.1:" ++ toString port ∨
       s = "localhost:" ++ toString port ∨
       s = "[::1]:" ++ toString port) := by
  unfold allowedLoopbackHosts
  by_cases hZero : port = 0
  · subst hZero
    simp
  · have hBeq : (port == 0) = false := beq_false_of_ne hZero
    simp [hBeq, hZero]

theorem hostAllowed_iff (port : UInt16) (host : HeaderPresence) :
    hostAllowed port host = true ↔
      port ≠ 0 ∧
      ∃ raw, host = .single raw ∧
        (raw.toLower = "127.0.0.1:" ++ toString port ∨
         raw.toLower = "localhost:" ++ toString port ∨
         raw.toLower = "[::1]:" ++ toString port) := by
  cases host with
  | absent => simp [hostAllowed]
  | duplicate => simp [hostAllowed]
  | single raw =>
    simp only [hostAllowed, List.contains_iff_mem]
    constructor
    · intro hMem
      obtain ⟨hPort, hDisj⟩ := (allowedLoopbackHosts_mem_iff port raw.toLower).mp hMem
      exact ⟨hPort, raw, rfl, hDisj⟩
    · rintro ⟨hPort, _, hEq, hDisj⟩
      cases hEq
      exact (allowedLoopbackHosts_mem_iff port raw.toLower).mpr ⟨hPort, hDisj⟩

theorem hostAllowed_absent (port : UInt16) : hostAllowed port .absent = false := rfl

theorem hostAllowed_duplicate (port : UInt16) : hostAllowed port .duplicate = false := rfl

theorem hostAllowed_port_zero (host : HeaderPresence) : hostAllowed 0 host = false := by
  cases host <;> rfl

theorem hostAllowed_accepts_ipv4 (port : UInt16) (hPort : port ≠ 0) :
    hostAllowed port (.single ("127.0.0.1:" ++ toString port)) = true := by
  rw [hostAllowed_iff]
  refine ⟨hPort, _, rfl, Or.inl ?_⟩
  rw [toLower_append, uint16_toString_toLower, toLower_eq_self_of_not_upper "127.0.0.1:" (by decide)]

theorem hostAllowed_accepts_localhost (port : UInt16) (hPort : port ≠ 0) :
    hostAllowed port (.single ("localhost:" ++ toString port)) = true := by
  rw [hostAllowed_iff]
  refine ⟨hPort, _, rfl, Or.inr (Or.inl ?_)⟩
  rw [toLower_append, uint16_toString_toLower, toLower_eq_self_of_not_upper "localhost:" (by decide)]

theorem hostAllowed_accepts_ipv6 (port : UInt16) (hPort : port ≠ 0) :
    hostAllowed port (.single ("[::1]:" ++ toString port)) = true := by
  rw [hostAllowed_iff]
  refine ⟨hPort, _, rfl, Or.inr (Or.inr ?_)⟩
  rw [toLower_append, uint16_toString_toLower, toLower_eq_self_of_not_upper "[::1]:" (by decide)]

theorem hostAllowed_rejects_non_loopback (port : UInt16) (raw : String)
    (hIpv4 : raw.toLower ≠ "127.0.0.1:" ++ toString port)
    (hLocalhost : raw.toLower ≠ "localhost:" ++ toString port)
    (hIpv6 : raw.toLower ≠ "[::1]:" ++ toString port) :
    hostAllowed port (.single raw) = false := by
  cases h : hostAllowed port (.single raw) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, hEq, hDisj⟩ := (hostAllowed_iff port (.single raw)).mp h
    cases hEq
    rcases hDisj with h1 | h2 | h3
    · exact hIpv4 h1
    · exact hLocalhost h2
    · exact hIpv6 h3

theorem hostAllowed_rejects_bare_host (port : UInt16) (raw : String)
    (hNoColon : ':' ∉ raw.toList) :
    hostAllowed port (.single raw) = false := by
  have hNoColonLower : ':' ∉ raw.toLower.toList :=
    not_mem_toLower_of_not_mem (by decide) hNoColon
  refine hostAllowed_rejects_non_loopback port raw ?_ ?_ ?_
  · intro hEq
    apply hNoColonLower
    rw [hEq, String.toList_append]
    exact List.mem_append_left _ (by decide)
  · intro hEq
    apply hNoColonLower
    rw [hEq, String.toList_append]
    exact List.mem_append_left _ (by decide)
  · intro hEq
    apply hNoColonLower
    rw [hEq, String.toList_append]
    exact List.mem_append_left _ (by decide)

theorem hostAllowed_rejects_external_hostname (port : UInt16) (hostName suffix : String)
    (hNoColon : ':' ∉ hostName.toList)
    (hNoBracket : '[' ∉ hostName.toList)
    (hNotIpv4 : hostName.toLower ≠ "127.0.0.1")
    (hNotLocalhost : hostName.toLower ≠ "localhost") :
    hostAllowed port (.single (hostName ++ ":" ++ suffix)) = false := by
  have hLowerEq : (hostName ++ ":" ++ suffix).toLower.toList =
      hostName.toLower.toList ++ ':' :: suffix.toLower.toList := by
    rw [toLower_append, toLower_append, toLower_eq_self_of_not_upper ":" (by decide)]
    simp [String.toList_append]
  have hNoColonLower : ':' ∉ hostName.toLower.toList :=
    not_mem_toLower_of_not_mem (by decide) hNoColon
  have hNoBracketLower : '[' ∉ hostName.toLower.toList :=
    not_mem_toLower_of_not_mem (by decide) hNoBracket
  refine hostAllowed_rejects_non_loopback port (hostName ++ ":" ++ suffix) ?_ ?_ ?_
  · intro hEq
    have hList := congrArg String.toList hEq
    rw [hLowerEq] at hList
    have hRhs : ("127.0.0.1:" ++ toString port).toList =
        "127.0.0.1".toList ++ ':' :: (toString port).toList := by
      simp [String.toList_append]
    rw [hRhs] at hList
    have ⟨hPre, _⟩ := eq_of_append_colon hNoColonLower (by decide) hList
    exact hNotIpv4 ((string_toList_eq_iff _ _).mpr hPre)
  · intro hEq
    have hList := congrArg String.toList hEq
    rw [hLowerEq] at hList
    have hRhs : ("localhost:" ++ toString port).toList =
        "localhost".toList ++ ':' :: (toString port).toList := by
      simp [String.toList_append]
    rw [hRhs] at hList
    have ⟨hPre, _⟩ := eq_of_append_colon hNoColonLower (by decide) hList
    exact hNotLocalhost ((string_toList_eq_iff _ _).mpr hPre)
  · intro hEq
    have hList := congrArg String.toList hEq
    rw [hLowerEq] at hList
    have hRhs : ("[::1]:" ++ toString port).toList =
        '[' :: ':' :: ':' :: '1' :: ']' :: ':' :: (toString port).toList := by
      simp [String.toList_append]
    rw [hRhs] at hList
    cases hHost : hostName.toLower.toList with
    | nil =>
      rw [hHost] at hList
      simp at hList
    | cons c cs =>
      rw [hHost] at hList
      simp only [List.cons_append, List.cons.injEq] at hList
      exact hNoBracketLower (hHost ▸ hList.1 ▸ List.mem_cons_self ..)

theorem hostAllowed_rejects_mismatched_port (p₁ p₂ : UInt16) (raw : String)
    (hNe : p₁ ≠ p₂) (hMem : raw ∈ allowedLoopbackHosts p₁) :
    hostAllowed p₂ (.single raw) = false := by
  obtain ⟨_, hDisj⟩ := (allowedLoopbackHosts_mem_iff p₁ raw).mp hMem
  have hStrNe : toString p₁ ≠ toString p₂ := fun hEq => hNe (uint16_toString_inj hEq)
  have hLower : raw.toLower = raw := by
    rcases hDisj with rfl | rfl | rfl
    · rw [toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "127.0.0.1:" (by decide)]
    · rw [toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "localhost:" (by decide)]
    · rw [toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "[::1]:" (by decide)]
  refine hostAllowed_rejects_non_loopback p₂ raw ?_ ?_ ?_ <;>
    (rw [hLower]; intro hEq; apply hStrNe;
     have hList := congrArg String.toList hEq;
     rcases hDisj with rfl | rfl | rfl <;>
     simp [String.toList_append] at hList <;>
     exact (string_toList_eq_iff _ _).mpr hList)

theorem secFetchSiteAllowed_iff (header : HeaderPresence) :
    secFetchSiteAllowed header = true ↔
      header = .absent ∨
      ∃ raw, header = .single raw ∧ (raw.toLower = "same-origin" ∨ raw.toLower = "none") := by
  cases header with
  | absent => simp [secFetchSiteAllowed]
  | duplicate => simp [secFetchSiteAllowed]
  | single raw => simp [secFetchSiteAllowed]

theorem secFetchSiteAllowed_absent : secFetchSiteAllowed .absent = true := rfl

theorem secFetchSiteAllowed_duplicate : secFetchSiteAllowed .duplicate = false := rfl

theorem secFetchSiteAllowed_rejects_cross_site :
    secFetchSiteAllowed (.single "cross-site") = false := by
  simp only [secFetchSiteAllowed, toLower_eq_self_of_not_upper "cross-site" (by decide)]
  decide

theorem secFetchSiteAllowed_rejects_same_site :
    secFetchSiteAllowed (.single "same-site") = false := by
  simp only [secFetchSiteAllowed, toLower_eq_self_of_not_upper "same-site" (by decide)]
  decide

theorem originAllowed_iff (port : UInt16) (header : HeaderPresence) :
    originAllowed port header = true ↔
      header = .absent ∨
      (port ≠ 0 ∧ ∃ raw, header = .single raw ∧
        (raw.toLower = "http://127.0.0.1:" ++ toString port ∨
         raw.toLower = "http://localhost:" ++ toString port ∨
         raw.toLower = "http://[::1]:" ++ toString port)) := by
  cases header with
  | absent => simp [originAllowed]
  | duplicate => simp [originAllowed]
  | single raw =>
    simp only [originAllowed, allowedLoopbackOrigins, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨h, hMem, hEq⟩
      obtain ⟨hPort, hDisj⟩ := (allowedLoopbackHosts_mem_iff port h).mp hMem
      right
      refine ⟨hPort, raw, rfl, ?_⟩
      rw [← hEq]
      rcases hDisj with rfl | rfl | rfl
      · exact Or.inl (by rw [← String.append_assoc]; rfl)
      · exact Or.inr (Or.inl (by rw [← String.append_assoc]; rfl))
      · exact Or.inr (Or.inr (by rw [← String.append_assoc]; rfl))
    · rintro (hAbs | ⟨hPort, _, hEq, hDisj⟩)
      · cases hAbs
      · cases hEq
        rcases hDisj with h1 | h2 | h3
        · refine ⟨"127.0.0.1:" ++ toString port,
            (allowedLoopbackHosts_mem_iff port _).mpr ⟨hPort, Or.inl rfl⟩, ?_⟩
          rw [← String.append_assoc]
          exact h1.symm
        · refine ⟨"localhost:" ++ toString port,
            (allowedLoopbackHosts_mem_iff port _).mpr ⟨hPort, Or.inr (Or.inl rfl)⟩, ?_⟩
          rw [← String.append_assoc]
          exact h2.symm
        · refine ⟨"[::1]:" ++ toString port,
            (allowedLoopbackHosts_mem_iff port _).mpr ⟨hPort, Or.inr (Or.inr rfl)⟩, ?_⟩
          rw [← String.append_assoc]
          exact h3.symm

theorem originAllowed_absent (port : UInt16) : originAllowed port .absent = true := rfl

theorem originAllowed_duplicate (port : UInt16) : originAllowed port .duplicate = false := rfl

theorem originAllowed_port_zero_present (raw : String) :
    originAllowed 0 (.single raw) = false := rfl

theorem originAllowed_rejects_null (port : UInt16) :
    originAllowed port (.single "null") = false := by
  cases h : originAllowed port (.single "null") with
  | false => rfl
  | true =>
    exfalso
    rcases (originAllowed_iff port (.single "null")).mp h with hAbs | ⟨_, _, hEq, hDisj⟩
    · cases hAbs
    · cases hEq
      rw [toLower_eq_self_of_not_upper "null" (by decide)] at hDisj
      rcases hDisj with hEq' | hEq' | hEq' <;>
        (have hList := congrArg String.toList hEq'; simp [String.toList_append] at hList)

theorem originAllowed_rejects_https (port : UInt16) (rest : String) :
    originAllowed port (.single ("https://" ++ rest)) = false := by
  cases h : originAllowed port (.single ("https://" ++ rest)) with
  | false => rfl
  | true =>
    exfalso
    rcases (originAllowed_iff port (.single ("https://" ++ rest))).mp h with hAbs | ⟨_, _, hEq, hDisj⟩
    · cases hAbs
    · cases hEq
      rw [toLower_append, toLower_eq_self_of_not_upper "https://" (by decide)] at hDisj
      rcases hDisj with hEq' | hEq' | hEq' <;>
        (have hList := congrArg String.toList hEq'; simp [String.toList_append] at hList)

theorem originAllowed_rejects_non_loopback (port : UInt16) (raw : String)
    (hIpv4 : raw.toLower ≠ "http://127.0.0.1:" ++ toString port)
    (hLocalhost : raw.toLower ≠ "http://localhost:" ++ toString port)
    (hIpv6 : raw.toLower ≠ "http://[::1]:" ++ toString port) :
    originAllowed port (.single raw) = false := by
  cases h : originAllowed port (.single raw) with
  | false => rfl
  | true =>
    exfalso
    rcases (originAllowed_iff port (.single raw)).mp h with hAbs | ⟨_, _, hEq, hDisj⟩
    · cases hAbs
    · cases hEq
      rcases hDisj with h1 | h2 | h3
      · exact hIpv4 h1
      · exact hLocalhost h2
      · exact hIpv6 h3

theorem originAllowed_rejects_mismatched_port (p₁ p₂ : UInt16) (raw : String)
    (hNe : p₁ ≠ p₂) (hMem : raw ∈ allowedLoopbackOrigins p₁) :
    originAllowed p₂ (.single raw) = false := by
  simp only [allowedLoopbackOrigins, List.mem_map] at hMem
  obtain ⟨hostStr, hHostMem, rfl⟩ := hMem
  obtain ⟨_, hDisj⟩ := (allowedLoopbackHosts_mem_iff p₁ hostStr).mp hHostMem
  have hStrNe : toString p₁ ≠ toString p₂ := fun hEq => hNe (uint16_toString_inj hEq)
  have hLower : ("http://" ++ hostStr).toLower = "http://" ++ hostStr := by
    rw [toLower_append, toLower_eq_self_of_not_upper "http://" (by decide)]
    rcases hDisj with rfl | rfl | rfl
    · rw [toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "127.0.0.1:" (by decide)]
    · rw [toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "localhost:" (by decide)]
    · rw [toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "[::1]:" (by decide)]
  refine originAllowed_rejects_non_loopback p₂ ("http://" ++ hostStr) ?_ ?_ ?_ <;>
    (rw [hLower]; intro hEq; apply hStrNe;
     have hList := congrArg String.toList hEq;
     rcases hDisj with rfl | rfl | rfl <;>
     simp [String.toList_append] at hList <;>
     exact (string_toList_eq_iff _ _).mpr hList)

theorem originMatchesHost_iff (host origin : HeaderPresence) :
    originMatchesHost host origin = true ↔
      origin = .absent ∨
      ∃ hostRaw originRaw, host = .single hostRaw ∧ origin = .single originRaw ∧
        originRaw.toLower = "http://" ++ hostRaw.toLower := by
  cases host <;> cases origin <;> simp [originMatchesHost]

theorem sameOriginBrowserAllowed_iff (port : UInt16)
    (host secFetchSite origin : HeaderPresence) :
    sameOriginBrowserAllowed port host secFetchSite origin = true ↔
      secFetchSiteAllowed secFetchSite = true ∧
      originAllowed port origin = true ∧
      originMatchesHost host origin = true := by
  simp [sameOriginBrowserAllowed, Bool.and_eq_true, and_assoc]

theorem sameOriginBrowserAllowed_rejects_cross_origin_host_alias (port : UInt16) :
    sameOriginBrowserAllowed port
      (.single ("127.0.0.1:" ++ toString port))
      .absent
      (.single ("http://localhost:" ++ toString port)) = false := by
  cases h : sameOriginBrowserAllowed port
      (.single ("127.0.0.1:" ++ toString port))
      .absent
      (.single ("http://localhost:" ++ toString port)) with
  | false => rfl
  | true =>
    exfalso
    have hMatch := ((sameOriginBrowserAllowed_iff port _ _ _).mp h).2.2
    rcases (originMatchesHost_iff _ _).mp hMatch with hAbs | ⟨_, _, hHostEq, hOrigEq, hEq⟩
    · cases hAbs
    · cases hHostEq
      cases hOrigEq
      rw [toLower_append, toLower_append, uint16_toString_toLower,
        toLower_eq_self_of_not_upper "http://localhost:" (by decide),
        toLower_eq_self_of_not_upper "127.0.0.1:" (by decide)] at hEq
      have hList := congrArg String.toList hEq
      simp [String.toList_append] at hList

theorem requestTargetAllowed_disallowed (port : UInt16) (host : HeaderPresence) :
    requestTargetAllowed port host .disallowed = false := rfl

theorem requestTargetAllowed_absolute_mismatch (port : UInt16)
    (hostRaw authority : String) (hNe : authority.toLower ≠ hostRaw.toLower) :
    requestTargetAllowed port (.single hostRaw) (.absoluteHttp authority) = false := by
  simp [requestTargetAllowed, beq_false_of_ne hNe]

theorem admitViewerRequest_forbiddenHost_of_invalid_host (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hBadHost : hostAllowed port host = false) :
    admitViewerRequest port route method target host secFetchSite origin = .forbiddenHost := by
  simp [admitViewerRequest, hBadHost]

theorem admitViewerRequest_forbiddenHost_of_invalid_target (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hBadTarget : requestTargetAllowed port host target = false) :
    admitViewerRequest port route method target host secFetchSite origin = .forbiddenHost := by
  simp [admitViewerRequest, hBadTarget]

theorem admitViewerRequest_allow_implies_hostAllowed (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hAllow : admitViewerRequest port route method target host secFetchSite origin = .allow) :
    hostAllowed port host = true ∧ requestTargetAllowed port host target = true := by
  unfold admitViewerRequest at hAllow
  split at hAllow
  · cases hAllow
  · rename_i hNotBad
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hNotBad
    exact hNotBad

theorem admitViewerRequest_allow_implies_sameOrigin (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hAllow : admitViewerRequest port route method target host secFetchSite origin = .allow)
    (hProtected : route.requiresSameOrigin = true) :
    sameOriginBrowserAllowed port host secFetchSite origin = true := by
  unfold admitViewerRequest at hAllow
  split at hAllow
  · cases hAllow
  · split at hAllow
    · cases hAllow
    · rename_i hNotCross
      simp only [hProtected, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hNotCross
      exact hNotCross

theorem admitViewerRequest_rejects_cross_origin_protected (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hHost : hostAllowed port host = true)
    (hTarget : requestTargetAllowed port host target = true)
    (hProtected : route.requiresSameOrigin = true)
    (hCross : sameOriginBrowserAllowed port host secFetchSite origin = false) :
    admitViewerRequest port route method target host secFetchSite origin = .forbiddenCrossOrigin := by
  simp [admitViewerRequest, hHost, hTarget, hProtected, hCross]

theorem admitViewerRequest_allow_implies_read_method (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hAllow : admitViewerRequest port route method target host secFetchSite origin = .allow)
    (hRead : route.isReadRoute = true) :
    method = "GET" ∨ method = "HEAD" := by
  unfold admitViewerRequest at hAllow
  split at hAllow
  · cases hAllow
  · split at hAllow
    · cases hAllow
    · split at hAllow
      · cases hAllow
      · rename_i hNotBadMethod
        simp only [hRead, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false,
          readMethodAllowed, Bool.or_eq_true, beq_iff_eq] at hNotBadMethod
        exact hNotBadMethod

theorem admitViewerRequest_read_non_get_head_405 (port : UInt16)
    (route : ViewerRoute) (method : String) (target : RequestTargetKind)
    (host secFetchSite origin : HeaderPresence)
    (hHost : hostAllowed port host = true)
    (hTarget : requestTargetAllowed port host target = true)
    (hBrowser : route.requiresSameOrigin = false ∨
      sameOriginBrowserAllowed port host secFetchSite origin = true)
    (hRead : route.isReadRoute = true)
    (hNotGet : method ≠ "GET")
    (hNotHead : method ≠ "HEAD") :
    admitViewerRequest port route method target host secFetchSite origin = .methodNotAllowed := by
  have hMethodFalse : readMethodAllowed method = false := by
    simp [readMethodAllowed, beq_false_of_ne hNotGet, beq_false_of_ne hNotHead]
  rcases hBrowser with hNoSO | hSO
  · simp [admitViewerRequest, hHost, hTarget, hNoSO, hRead, hMethodFalse]
  · simp [admitViewerRequest, hHost, hTarget, hSO, hRead, hMethodFalse]

theorem viewerRoute_read_routes_complete :
    (ViewerRoute.ofPath "/").isReadRoute = true ∧
    (ViewerRoute.ofPath "/index.html").isReadRoute = true ∧
    (ViewerRoute.ofPath "/style.css").isReadRoute = true ∧
    (ViewerRoute.ofPath "/stage.bmp").isReadRoute = true ∧
    (ViewerRoute.ofPath "/stream/stage.bmp").isReadRoute = true ∧
    (ViewerRoute.ofPath "/favicon.ico").isReadRoute = true := by
  decide

theorem viewerRoute_sameOrigin_routes_complete :
    (ViewerRoute.ofPath "/control").requiresSameOrigin = true ∧
    (ViewerRoute.ofPath "/control/form").requiresSameOrigin = true ∧
    (ViewerRoute.ofPath "/stage.bmp").requiresSameOrigin = true ∧
    (ViewerRoute.ofPath "/stream/stage.bmp").requiresSameOrigin = true := by
  decide

theorem securityResponseHeaders_corp :
    (.mk "cross-origin-resource-policy", .mk "same-origin") ∈ securityResponseHeaders := by
  simp [securityResponseHeaders]

theorem securityResponseHeaders_xfo :
    (.mk "x-frame-options", .mk "DENY") ∈ securityResponseHeaders := by
  simp [securityResponseHeaders]

theorem securityResponseHeaders_nosniff :
    (.mk "x-content-type-options", .mk "nosniff") ∈ securityResponseHeaders := by
  simp [securityResponseHeaders]

theorem securityResponseHeaders_referrer :
    (.mk "referrer-policy", .mk "same-origin") ∈ securityResponseHeaders := by
  simp [securityResponseHeaders]

theorem securityResponseHeaders_cache_control :
    (.mk "cache-control", .mk "no-store") ∈ securityResponseHeaders := by
  simp [securityResponseHeaders]

theorem securityResponseHeaders_nodup :
    (securityResponseHeaders.map fun p => p.1.value).Nodup := by
  decide

theorem htmlSecurityResponseHeaders_csp :
    (.mk "content-security-policy", cspHeaderValue) ∈ htmlSecurityResponseHeaders := by
  simp [htmlSecurityResponseHeaders, securityResponseHeaders]

theorem htmlSecurityResponseHeaders_includes_all_security :
    ∀ pair ∈ securityResponseHeaders, pair ∈ htmlSecurityResponseHeaders := by
  intro pair hMem
  exact List.mem_append_left _ hMem

theorem htmlSecurityResponseHeaders_nodup :
    (htmlSecurityResponseHeaders.map fun p => p.1.value).Nodup := by
  decide

theorem cspHeaderValue_eq :
    cspHeaderValue.value = Html.contentSecurityPolicy := rfl

set_option maxRecDepth 4096 in
theorem csp_preserves_script_none_and_frame_ancestors_none :
    (∃ a b : String, Html.contentSecurityPolicy = a ++ "script-src 'none'" ++ b) ∧
    (∃ a b : String, Html.contentSecurityPolicy = a ++ "frame-ancestors 'none'" ++ b) := by
  constructor
  · exact ⟨"default-src 'self'; ",
      "; style-src 'self'; img-src 'self'; object-src 'none'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'",
      by decide⟩
  · exact ⟨"default-src 'self'; script-src 'none'; style-src 'self'; img-src 'self'; object-src 'none'; base-uri 'none'; form-action 'self'; ",
      "",
      by decide⟩

theorem viewer_html_no_script (doc : Html.Document) :
    ¬ Html.ContainsScriptTag doc.render.toList :=
  Html.Document.render_no_script doc

theorem viewer_attr_no_event_handler (attrName : Html.AttrName) :
    ¬(['o', 'n'].isPrefixOf (attrName.render.toList.map Char.toLower)) :=
  Html.AttrName.no_event_handler attrName

theorem timeout_bounds_positive :
    0 < httpWriteTimeoutMs ∧
    0 < controlBodyTimeoutMs ∧
    0 < streamHeartbeatMs ∧
    0 < streamSendTimeoutMs ∧
    0 < streamIdleTimeoutMs ∧
    0 < permitReleaseTimeoutMs := by
  decide

theorem stream_heartbeat_under_idle_timeout :
    streamHeartbeatMs + BrowserConstant.readPace.value < streamIdleTimeoutMs := by
  decide

theorem stream_send_under_idle_timeout :
    streamSendTimeoutMs < streamIdleTimeoutMs := by
  decide

theorem stream_heartbeat_under_lingering_timeout :
    Int.ofNat streamHeartbeatMs < viewerHttpConfig.lingeringTimeout.toInt := by
  decide

theorem streamIdleExpired_iff (lastProgressMs nowMs idleTimeoutMs : Nat) :
    streamIdleExpired lastProgressMs nowMs idleTimeoutMs = true ↔
      idleTimeoutMs ≤ nowMs - lastProgressMs := by
  simp [streamIdleExpired]

theorem streamIdleExpired_triggers (lastProgressMs nowMs : Nat)
    (hElapsed : lastProgressMs + streamIdleTimeoutMs ≤ nowMs) :
    streamIdleExpired lastProgressMs nowMs streamIdleTimeoutMs = true := by
  rw [streamIdleExpired_iff]
  omega

theorem viewer_maxConnections_bound :
    viewerHttpConfig.maxConnections = 32 := by
  decide

end Acorn.Host.Viewer.HttpSecurity
