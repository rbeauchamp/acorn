module

public import AcornContracts.Digits

@[expose] public section

namespace Acorn.Json

inductive Value where
  | null
  | bool (value : Bool)
  | number (spelling : String)
  | string (value : String)
  | array (values : List Value)
  | object (fields : List (String × Value))

private def ws (cs : List Char) : List Char :=
  cs.dropWhile fun c => c == ' ' || c == '\r' || c == '\n' || c == '\t'

private def require (c : Char) : List Char → Except String (List Char)
  | x :: xs => if x == c then .ok xs else .error s!"expected {c}"
  | [] => .error s!"expected {c}"

private def quad (cs : List Char) : Except String (Nat × List Char) := do
  let mut rest := cs
  let mut n := 0
  for _ in [:4] do
    let c :: tail := rest | throw "incomplete Unicode escape"
    let d := if c.isDigit then c.toNat - 48
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
      else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55 else 16
    unless d < 16 do throw "invalid Unicode escape"
    n := n * 16 + d
    rest := tail
  return (n, rest)

private def unicode (cs : List Char) : Except String (Char × List Char) := do
  let (first, rest) ← quad cs
  if 0xd800 ≤ first && first ≤ 0xdbff then
    let rest ← require '\\' rest >>= require 'u'
    let (second, rest) ← quad rest
    unless 0xdc00 ≤ second && second ≤ 0xdfff do throw "high surrogate without low surrogate"
    return (Char.ofNat (0x10000 + (first - 0xd800) * 1024 + second - 0xdc00), rest)
  if 0xdc00 ≤ first && first ≤ 0xdfff then throw "invalid Unicode scalar"
  return (Char.ofNat first, rest)

private def stringBody : Nat → List Char → String → Except String (String × List Char)
  | 0, _, _ => .error "unterminated JSON string"
  | fuel + 1, cs, out => do
    match cs with
    | [] => throw "unterminated JSON string"
    | '"' :: rest => return (out, rest)
    | '\\' :: c :: rest =>
      let (decoded, rest) ← match c with
        | '"' | '\\' | '/' => pure (c, rest)
        | 'b' => pure (Char.ofNat 8, rest)
        | 'f' => pure (Char.ofNat 12, rest)
        | 'n' => pure ('\n', rest)
        | 'r' => pure ('\r', rest)
        | 't' => pure ('\t', rest)
        | 'u' => unicode rest
        | _ => throw "invalid JSON escape"
      stringBody fuel rest (out.push decoded)
    | ['\\'] => throw "unterminated JSON escape"
    | c :: rest =>
      if c.toNat < 32 then throw "unescaped JSON control character"
      stringBody fuel rest (out.push c)

private def stringValue (cs : List Char) : Except String (String × List Char) := do
  let rest ← require '"' cs
  stringBody cs.length rest ""

structure Exponent where
  upper : Bool
  sign : Option Bool
  digits : List Char
  deriving DecidableEq

structure Numeral where
  negative : Bool
  whole : List Char
  fraction : Option (List Char)
  exponent : Option Exponent
  deriving DecidableEq

def Exponent.signChars : Option Bool → List Char
  | none => []
  | some false => ['+']
  | some true => ['-']

def Exponent.chars (exponent : Exponent) : List Char :=
  (if exponent.upper then 'E' else 'e') ::
    (Exponent.signChars exponent.sign ++ exponent.digits)

def Numeral.fractionChars : Option (List Char) → List Char
  | none => []
  | some digits => '.' :: digits

def Numeral.exponentChars : Option Exponent → List Char
  | none => []
  | some exponent => exponent.chars

def Numeral.chars (numeral : Numeral) : List Char :=
  (if numeral.negative then ['-'] else []) ++ numeral.whole ++
    Numeral.fractionChars numeral.fraction ++ Numeral.exponentChars numeral.exponent

def Numeral.Digit (c : Char) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem Numeral.digit_iff (c : Char) : c.isDigit = true ↔ Numeral.Digit c := by
  unfold Char.isDigit Numeral.Digit
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact Iff.rfl

structure Numeral.Formed (numeral : Numeral) : Prop where
  whole : numeral.whole = ['0'] ∨
    (numeral.whole ≠ [] ∧ (∀ c ∈ numeral.whole, Numeral.Digit c) ∧
      numeral.whole.head? ≠ some '0')
  fraction : ∀ digits, numeral.fraction = some digits →
    digits ≠ [] ∧ ∀ c ∈ digits, Numeral.Digit c
  exponent : ∀ exponent, numeral.exponent = some exponent →
    exponent.digits ≠ [] ∧ ∀ c ∈ exponent.digits, Numeral.Digit c

def Numeral.run (cs : List Char) : Option (List Char × List Char) :=
  if (cs.takeWhile Char.isDigit).isEmpty then none
  else some (cs.takeWhile Char.isDigit, cs.dropWhile Char.isDigit)

def Numeral.scanWhole : List Char → Option (List Char × List Char)
  | [] => none
  | head :: tail => if head = '0' then some (['0'], tail) else Numeral.run (head :: tail)

def Numeral.scanFraction : List Char → Option (Option (List Char) × List Char)
  | [] => some (none, [])
  | head :: tail =>
    if head = '.' then (Numeral.run tail).map fun found => (some found.1, found.2)
    else some (none, head :: tail)

def Numeral.scanSign : List Char → Option Bool × List Char
  | [] => (none, [])
  | head :: tail =>
    if head = '+' then (some false, tail)
    else if head = '-' then (some true, tail)
    else (none, head :: tail)

def Numeral.scanPower (upper : Bool) (tail : List Char) :
    Option (Option Exponent × List Char) :=
  (Numeral.run (Numeral.scanSign tail).2).map fun found =>
    (some ⟨upper, (Numeral.scanSign tail).1, found.1⟩, found.2)

def Numeral.scanExponent : List Char → Option (Option Exponent × List Char)
  | [] => some (none, [])
  | head :: tail =>
    if head = 'e' then Numeral.scanPower false tail
    else if head = 'E' then Numeral.scanPower true tail
    else some (none, head :: tail)

def Numeral.scanMinus : List Char → Bool × List Char
  | [] => (false, [])
  | head :: tail => if head = '-' then (true, tail) else (false, head :: tail)

def Numeral.scan (cs : List Char) : Option (Numeral × List Char) :=
  (Numeral.scanWhole (Numeral.scanMinus cs).2).bind fun whole =>
    (Numeral.scanFraction whole.2).bind fun fraction =>
      (Numeral.scanExponent fraction.2).map fun exponent =>
        (⟨(Numeral.scanMinus cs).1, whole.1, fraction.1, exponent.1⟩, exponent.2)

private theorem Numeral.run_taken (digits rest : List Char)
    (all : ∀ c ∈ digits, c.isDigit = true)
    (stop : ∀ c, rest.head? = some c → c.isDigit = false) :
    (digits ++ rest).takeWhile Char.isDigit = digits ∧
      (digits ++ rest).dropWhile Char.isDigit = rest := by
  induction digits with
  | nil =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons head tail =>
      have other := stop head rfl
      constructor
      · simp only [List.nil_append, List.takeWhile_cons, other, Bool.false_eq_true, ↓reduceIte]
      · simp only [List.nil_append, List.dropWhile_cons, other, Bool.false_eq_true, ↓reduceIte]
  | cons head tail hold =>
    have digit := all head List.mem_cons_self
    have inner := hold fun c member => all c (List.mem_cons_of_mem _ member)
    constructor
    · simp only [List.cons_append, List.takeWhile_cons, digit, ↓reduceIte, inner.1]
    · simp only [List.cons_append, List.dropWhile_cons, digit, ↓reduceIte, inner.2]

private theorem Numeral.taken_digits (cs : List Char) :
    ∀ c ∈ cs.takeWhile Char.isDigit, c.isDigit = true := by
  induction cs with
  | nil => exact fun c member => nomatch member
  | cons head tail hold =>
    intro c member
    rw [List.takeWhile_cons] at member
    split at member
    · rename_i digit
      rcases List.mem_cons.mp member with same | inside
      · rw [same]
        exact digit
      · exact hold c inside
    · exact nomatch member

private theorem Numeral.run_append (digits rest : List Char) (nonempty : digits ≠ [])
    (all : ∀ c ∈ digits, c.isDigit = true)
    (stop : ∀ c, rest.head? = some c → c.isDigit = false) :
    Numeral.run (digits ++ rest) = some (digits, rest) := by
  obtain ⟨taken, dropped⟩ := Numeral.run_taken digits rest all stop
  unfold Numeral.run
  rw [taken, dropped]
  cases digits with
  | nil => exact absurd rfl nonempty
  | cons head tail => rfl

private theorem Numeral.run_some {cs digits rest : List Char}
    (found : Numeral.run cs = some (digits, rest)) :
    digits ≠ [] ∧ (∀ c ∈ digits, c.isDigit = true) ∧ cs = digits ++ rest := by
  unfold Numeral.run at found
  split at found
  · exact nomatch found
  · rename_i nonempty
    obtain ⟨taken, dropped⟩ := Prod.mk.inj (Option.some.inj found)
    subst taken dropped
    refine ⟨fun empty => nonempty (by rw [empty]; rfl),
      Numeral.taken_digits cs,
      (List.takeWhile_append_dropWhile ..).symm⟩

private theorem Numeral.scanMinus_chars (cs : List Char) :
    cs = (if (Numeral.scanMinus cs).1 then ['-'] else []) ++ (Numeral.scanMinus cs).2 := by
  cases cs with
  | nil => rfl
  | cons head tail =>
    by_cases minus : head = '-'
    · simp only [Numeral.scanMinus, minus, ↓reduceIte, List.singleton_append]
    · simp only [Numeral.scanMinus, minus, ↓reduceIte, Bool.false_eq_true, List.nil_append]

private theorem Numeral.scanSign_chars (cs : List Char) :
    cs = Exponent.signChars (Numeral.scanSign cs).1 ++ (Numeral.scanSign cs).2 := by
  cases cs with
  | nil => rfl
  | cons head tail =>
    by_cases plus : head = '+'
    · simp only [Numeral.scanSign, plus, ↓reduceIte]
      rfl
    · by_cases minus : head = '-'
      · have other : ¬('-' = '+') := by decide
        simp only [Numeral.scanSign, minus, other, ↓reduceIte]
        rfl
      · simp only [Numeral.scanSign, plus, minus, ↓reduceIte]
        rfl

private theorem Numeral.scanWhole_some {cs whole rest : List Char}
    (found : Numeral.scanWhole cs = some (whole, rest)) :
    (whole = ['0'] ∨
        (whole ≠ [] ∧ (∀ c ∈ whole, c.isDigit = true) ∧ whole.head? ≠ some '0')) ∧
      cs = whole ++ rest := by
  cases cs with
  | nil => exact nomatch found
  | cons head tail =>
    by_cases zero : head = '0'
    · simp only [Numeral.scanWhole, zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨same, after⟩ := found
      subst same after zero
      exact ⟨Or.inl rfl, rfl⟩
    · simp only [Numeral.scanWhole, zero, ↓reduceIte] at found
      obtain ⟨nonempty, all, parts⟩ := Numeral.run_some found
      refine ⟨Or.inr ⟨nonempty, all, fun leading => ?_⟩, parts⟩
      cases whole with
      | nil => exact nomatch leading
      | cons first others =>
        have same : first = '0' := Option.some.inj leading
        exact zero ((List.cons.inj parts).1.trans same)

private theorem Numeral.scanFraction_some {cs rest : List Char} {fraction : Option (List Char)}
    (found : Numeral.scanFraction cs = some (fraction, rest)) :
    (∀ digits, fraction = some digits → digits ≠ [] ∧ ∀ c ∈ digits, c.isDigit = true) ∧
      cs = Numeral.fractionChars fraction ++ rest := by
  cases cs with
  | nil =>
    obtain ⟨same, after⟩ := Prod.mk.inj (Option.some.inj found)
    subst same after
    exact ⟨fun _ wrong => (nomatch wrong), rfl⟩
  | cons head tail =>
    by_cases point : head = '.'
    · simp only [Numeral.scanFraction, point, ↓reduceIte] at found
      cases ran : Numeral.run tail with
      | none =>
        rw [ran] at found
        exact nomatch found
      | some pair =>
        rw [ran] at found
        obtain ⟨same, after⟩ := Prod.mk.inj (Option.some.inj found)
        subst same after point
        obtain ⟨nonempty, all, parts⟩ := Numeral.run_some ran
        refine ⟨fun digits same => ?_, ?_⟩
        · cases Option.some.inj same
          exact ⟨nonempty, all⟩
        · rw [parts]
          rfl
    · simp only [Numeral.scanFraction, point, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at found
      obtain ⟨same, after⟩ := found
      subst same after
      exact ⟨fun _ wrong => (nomatch wrong), rfl⟩

private theorem Numeral.scanPower_some {tail rest : List Char} {upper : Bool}
    {exponent : Option Exponent}
    (found : Numeral.scanPower upper tail = some (exponent, rest)) :
    ∃ part, exponent = some part ∧ part.upper = upper ∧ part.digits ≠ [] ∧
      (∀ c ∈ part.digits, c.isDigit = true) ∧
      tail = Exponent.signChars part.sign ++ part.digits ++ rest := by
  unfold Numeral.scanPower at found
  cases ran : Numeral.run (Numeral.scanSign tail).2 with
  | none =>
    rw [ran] at found
    exact nomatch found
  | some pair =>
    rw [ran] at found
    obtain ⟨same, after⟩ := Prod.mk.inj (Option.some.inj found)
    subst same after
    obtain ⟨nonempty, all, parts⟩ := Numeral.run_some ran
    refine ⟨_, rfl, rfl, nonempty, all, ?_⟩
    have signed := Numeral.scanSign_chars tail
    rw [parts, ← List.append_assoc] at signed
    exact signed

private theorem Numeral.scanExponent_some {cs rest : List Char} {exponent : Option Exponent}
    (found : Numeral.scanExponent cs = some (exponent, rest)) :
    (∀ part, exponent = some part →
        part.digits ≠ [] ∧ ∀ c ∈ part.digits, c.isDigit = true) ∧
      cs = Numeral.exponentChars exponent ++ rest := by
  cases cs with
  | nil =>
    obtain ⟨same, after⟩ := Prod.mk.inj (Option.some.inj found)
    subst same after
    exact ⟨fun _ wrong => (nomatch wrong), rfl⟩
  | cons head tail =>
    by_cases lower : head = 'e'
    · simp only [Numeral.scanExponent, lower, ↓reduceIte] at found
      obtain ⟨part, same, mark, nonempty, all, parts⟩ := Numeral.scanPower_some found
      subst same lower
      refine ⟨fun other equal => ?_, ?_⟩
      · cases Option.some.inj equal
        exact ⟨nonempty, all⟩
      · show 'e' :: tail = part.chars ++ rest
        unfold Exponent.chars
        rw [mark, parts]
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.append_assoc]
    · by_cases upper : head = 'E'
      · simp only [Numeral.scanExponent, upper, ↓reduceIte] at found
        have distinct : ¬('E' = 'e') := by decide
        simp only [distinct, ↓reduceIte] at found
        obtain ⟨part, same, mark, nonempty, all, parts⟩ := Numeral.scanPower_some found
        subst same upper
        refine ⟨fun other equal => ?_, ?_⟩
        · cases Option.some.inj equal
          exact ⟨nonempty, all⟩
        · show 'E' :: tail = part.chars ++ rest
          unfold Exponent.chars
          rw [mark, parts]
          simp only [↓reduceIte, List.cons_append, List.append_assoc]
      · simp only [Numeral.scanExponent, lower, upper, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at found
        obtain ⟨same, after⟩ := found
        subst same after
        exact ⟨fun _ wrong => (nomatch wrong), rfl⟩

theorem Numeral.scan_formed {cs rest : List Char} {numeral : Numeral}
    (found : Numeral.scan cs = some (numeral, rest)) :
    numeral.Formed ∧ cs = numeral.chars ++ rest := by
  unfold Numeral.scan at found
  cases whole : Numeral.scanWhole (Numeral.scanMinus cs).2 with
  | none =>
    rw [whole] at found
    exact nomatch found
  | some wholePair =>
    rw [whole] at found
    cases fraction : Numeral.scanFraction wholePair.2 with
    | none =>
      rw [Option.bind_some, fraction] at found
      exact nomatch found
    | some fractionPair =>
      rw [Option.bind_some, fraction] at found
      cases exponent : Numeral.scanExponent fractionPair.2 with
      | none =>
        rw [Option.bind_some, exponent] at found
        exact nomatch found
      | some exponentPair =>
        rw [Option.bind_some, exponent] at found
        obtain ⟨same, after⟩ := Prod.mk.inj (Option.some.inj found)
        subst same after
        obtain ⟨wholeFormed, wholeParts⟩ := Numeral.scanWhole_some whole
        obtain ⟨fractionFormed, fractionParts⟩ := Numeral.scanFraction_some fraction
        obtain ⟨exponentFormed, exponentParts⟩ := Numeral.scanExponent_some exponent
        refine ⟨⟨wholeFormed.imp id fun run =>
            ⟨run.1, fun c member => (Numeral.digit_iff c).mp (run.2.1 c member), run.2.2⟩,
          fun digits same => ⟨(fractionFormed digits same).1, fun c member =>
            (Numeral.digit_iff c).mp ((fractionFormed digits same).2 c member)⟩,
          fun part same => ⟨(exponentFormed part same).1, fun c member =>
            (Numeral.digit_iff c).mp ((exponentFormed part same).2 c member)⟩⟩, ?_⟩
        have minus := Numeral.scanMinus_chars cs
        rw [wholeParts, fractionParts, exponentParts] at minus
        unfold Numeral.chars
        simp only [List.append_assoc] at minus ⊢
        exact minus

private theorem Numeral.digit_other {c : Char} (digit : c.isDigit = true) :
    c ≠ '-' ∧ c ≠ '+' ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro same <;> rw [same] at digit <;>
    exact absurd digit (by decide)

private theorem Numeral.exponentChars_head (exponent : Option Exponent) (c : Char)
    (first : (Numeral.exponentChars exponent).head? = some c) :
    c.isDigit = false ∧ c ≠ '.' := by
  cases exponent with
  | none => exact nomatch first
  | some part =>
    have mark : c = if part.upper then 'E' else 'e' := (Option.some.inj first).symm
    cases upper : part.upper <;> rw [upper] at mark <;> subst mark <;> decide

private theorem Numeral.scanMinus_append (negative : Bool) (tail : List Char)
    (plain : ∀ c, tail.head? = some c → c ≠ '-') :
    Numeral.scanMinus ((if negative then ['-'] else []) ++ tail) = (negative, tail) := by
  cases negative with
  | true => simp only [↓reduceIte, List.singleton_append, Numeral.scanMinus]
  | false =>
    cases tail with
    | nil => rfl
    | cons head others =>
      have other := plain head rfl
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, Numeral.scanMinus, other]

private theorem Numeral.scanWhole_append (whole rest : List Char)
    (formed : whole = ['0'] ∨
      (whole ≠ [] ∧ (∀ c ∈ whole, c.isDigit = true) ∧ whole.head? ≠ some '0'))
    (stop : ∀ c, rest.head? = some c → c.isDigit = false) :
    Numeral.scanWhole (whole ++ rest) = some (whole, rest) := by
  rcases formed with zero | ⟨nonempty, all, leading⟩
  · subst zero
    simp only [List.singleton_append, Numeral.scanWhole, ↓reduceIte]
  · cases whole with
    | nil => exact absurd rfl nonempty
    | cons head others =>
      have other : head ≠ '0' := fun same => leading (congrArg some same)
      simp only [List.cons_append, Numeral.scanWhole, other, ↓reduceIte]
      exact Numeral.run_append (head :: others) rest nonempty all stop

private theorem Numeral.scanFraction_append (fraction : Option (List Char)) (rest : List Char)
    (formed : ∀ digits, fraction = some digits →
      digits ≠ [] ∧ ∀ c ∈ digits, c.isDigit = true)
    (stop : ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ '.') :
    Numeral.scanFraction (Numeral.fractionChars fraction ++ rest) = some (fraction, rest) := by
  cases fraction with
  | none =>
    cases rest with
    | nil => rfl
    | cons head others =>
      have other := (stop head rfl).2
      simp only [Numeral.fractionChars, List.nil_append, Numeral.scanFraction, other,
        ↓reduceIte]
  | some digits =>
    obtain ⟨nonempty, all⟩ := formed digits rfl
    simp only [Numeral.fractionChars, List.cons_append, Numeral.scanFraction, ↓reduceIte,
      Numeral.run_append digits rest nonempty all fun c first => (stop c first).1,
      Option.map_some]

private theorem Numeral.scanSign_append (sign : Option Bool) (digits : List Char)
    (nonempty : digits ≠ []) (all : ∀ c ∈ digits, c.isDigit = true) :
    Numeral.scanSign (Exponent.signChars sign ++ digits) = (sign, digits) := by
  cases sign with
  | none =>
    cases digits with
    | nil => exact absurd rfl nonempty
    | cons head others =>
      obtain ⟨minus, plus, _⟩ := Numeral.digit_other (all head List.mem_cons_self)
      simp only [Exponent.signChars, List.nil_append, Numeral.scanSign, plus, minus,
        ↓reduceIte]
  | some negative =>
    cases negative with
    | false => simp only [Exponent.signChars, List.singleton_append, Numeral.scanSign,
        ↓reduceIte]
    | true =>
      have other : ¬('-' = '+') := by decide
      simp only [Exponent.signChars, List.singleton_append, Numeral.scanSign, other,
        ↓reduceIte]

private theorem Numeral.scanExponent_chars (exponent : Option Exponent)
    (formed : ∀ part, exponent = some part →
      part.digits ≠ [] ∧ ∀ c ∈ part.digits, c.isDigit = true) :
    Numeral.scanExponent (Numeral.exponentChars exponent) = some (exponent, []) := by
  cases exponent with
  | none => rfl
  | some part =>
    obtain ⟨nonempty, all⟩ := formed part rfl
    have signed := Numeral.scanSign_append part.sign part.digits nonempty all
    have ran := Numeral.run_append part.digits [] nonempty all fun c first => nomatch first
    rw [List.append_nil] at ran
    cases part with
    | mk upper sign digits =>
      cases upper with
      | false =>
        simp only [Numeral.exponentChars, Exponent.chars, Bool.false_eq_true, ↓reduceIte,
          Numeral.scanExponent, Numeral.scanPower, signed, ran, Option.map_some]
      | true =>
        have other : ¬('E' = 'e') := by decide
        simp only [Numeral.exponentChars, Exponent.chars, ↓reduceIte, Numeral.scanExponent,
          other, Numeral.scanPower, signed, ran, Option.map_some]

theorem Numeral.scan_chars (numeral : Numeral) (formed : numeral.Formed) :
    Numeral.scan numeral.chars = some (numeral, []) := by
  have wholeChecked : numeral.whole = ['0'] ∨
      (numeral.whole ≠ [] ∧ (∀ c ∈ numeral.whole, c.isDigit = true) ∧
        numeral.whole.head? ≠ some '0') :=
    formed.whole.imp id fun run =>
      ⟨run.1, fun c member => (Numeral.digit_iff c).mpr (run.2.1 c member), run.2.2⟩
  have fractionChecked : ∀ digits, numeral.fraction = some digits →
      digits ≠ [] ∧ ∀ c ∈ digits, c.isDigit = true := fun digits same =>
    ⟨(formed.fraction digits same).1, fun c member =>
      (Numeral.digit_iff c).mpr ((formed.fraction digits same).2 c member)⟩
  have exponentChecked : ∀ part, numeral.exponent = some part →
      part.digits ≠ [] ∧ ∀ c ∈ part.digits, c.isDigit = true := fun part same =>
    ⟨(formed.exponent part same).1, fun c member =>
      (Numeral.digit_iff c).mpr ((formed.exponent part same).2 c member)⟩
  have exponent := Numeral.scanExponent_chars numeral.exponent exponentChecked
  have fraction := Numeral.scanFraction_append numeral.fraction
    (Numeral.exponentChars numeral.exponent) fractionChecked
    (Numeral.exponentChars_head numeral.exponent)
  have fractionStop : ∀ c,
      (Numeral.fractionChars numeral.fraction ++
        Numeral.exponentChars numeral.exponent).head? = some c → c.isDigit = false := by
    intro c first
    cases present : numeral.fraction with
    | none =>
      rw [present] at first
      exact (Numeral.exponentChars_head numeral.exponent c first).1
    | some digits =>
      rw [present] at first
      have point : c = '.' := (Option.some.inj first).symm
      subst point
      decide
  have whole := Numeral.scanWhole_append numeral.whole
    (Numeral.fractionChars numeral.fraction ++ Numeral.exponentChars numeral.exponent)
    wholeChecked fractionStop
  have plain : ∀ c, (numeral.whole ++ (Numeral.fractionChars numeral.fraction ++
      Numeral.exponentChars numeral.exponent)).head? = some c → c ≠ '-' := by
    intro c first
    rcases wholeChecked with zero | ⟨nonempty, all, _⟩
    · rw [zero] at first
      have same : c = '0' := (Option.some.inj first).symm
      subst same
      decide
    · cases shape : numeral.whole with
      | nil => exact absurd shape nonempty
      | cons head others =>
        rw [shape] at first all
        have same : c = head := (Option.some.inj first).symm
        subst same
        exact (Numeral.digit_other (all c List.mem_cons_self)).1
  have minus := Numeral.scanMinus_append numeral.negative
    (numeral.whole ++ (Numeral.fractionChars numeral.fraction ++
      Numeral.exponentChars numeral.exponent)) plain
  unfold Numeral.scan Numeral.chars
  rw [List.append_assoc, List.append_assoc, minus]
  simp only [whole, Option.bind_some, fraction, exponent, Option.map_some]

private def number (cs : List Char) : Except String (Value × List Char) :=
  match Numeral.scan cs with
  | some (numeral, rest) => .ok (.number (String.ofList numeral.chars), rest)
  | none => .error "missing JSON number digits"

private theorem string_compare_eq_iff (a b : String) : compare a b = .eq ↔ a = b :=
  ⟨Std.LawfulEqOrd.eq_of_compare, fun same => same ▸ Std.ReflOrd.compare_self⟩

private theorem string_compare_gt_iff_lt (a b : String) :
    compare a b = .gt ↔ compare b a = .lt := by
  have swap := Std.OrientedOrd.eq_swap (a := a) (b := b)
  cases h : compare b a <;> simp [swap, h]

private theorem string_compare_lt_trans {a b c : String}
    (ab : compare a b = .lt) (bc : compare b c = .lt) : compare a c = .lt := by
  have leAC := Std.TransOrd.isLE_trans (a := a) (b := b) (c := c) (by simp [ab]) (by simp [bc])
  cases h : compare a c with
  | lt => rfl
  | gt => simp [h] at leAC
  | eq =>
    have eqAC := (string_compare_eq_iff a c).mp h
    subst eqAC
    have swap := Std.OrientedOrd.eq_swap (a := a) (b := b)
    rw [ab, bc] at swap
    cases swap

inductive KeyColor where
  | red
  | black
  deriving DecidableEq

inductive KeySet where
  | leaf
  | node (color : KeyColor) (left : KeySet) (key : String) (right : KeySet)

def KeySet.cmp (a b : String) : Ordering :=
  if a < b then .lt else if a == b then .eq else .gt

private theorem string_lt_iff_compare_lt (a b : String) : a < b ↔ compare a b = .lt := by
  rw [Std.LawfulOrderLT.lt_iff, ← Std.LawfulOrderOrd.isLE_compare,
    ← Std.LawfulOrderOrd.isGE_compare]
  cases compare a b <;> decide

private theorem KeySet.cmp_eq_compare (a b : String) : KeySet.cmp a b = compare a b := by
  unfold KeySet.cmp
  by_cases hlt : a < b
  · simp [hlt, (string_lt_iff_compare_lt a b).mp hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : a = b
    · subst heq
      simp [Std.ReflOrd.compare_self]
    · have hbeq : (a == b) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hc : compare a b with
      | lt => exact absurd ((string_lt_iff_compare_lt a b).mpr hc) hlt
      | eq => exact absurd ((string_compare_eq_iff a b).mp hc) heq
      | gt => rfl

def KeySet.contains (set : KeySet) (target : String) : Bool :=
  match set with
  | .leaf => false
  | .node _ left key right =>
    match KeySet.cmp target key with
    | .lt => left.contains target
    | .eq => true
    | .gt => right.contains target

def KeySet.balance : KeyColor → KeySet → String → KeySet → KeySet
  | .black, .node .red (.node .red a x b) y c, z, d =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | .black, .node .red a x (.node .red b y c), z, d =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red (.node .red b y c) z d =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red b y (.node .red c z d) =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | color, left, key, right => .node color left key right

def KeySet.insertAux (target : String) : KeySet → KeySet
  | .leaf => .node .red .leaf target .leaf
  | .node color left key right =>
    match KeySet.cmp target key with
    | .lt => balance color (insertAux target left) key right
    | .eq => .node color left key right
    | .gt => balance color left key (insertAux target right)

def KeySet.makeBlack : KeySet → KeySet
  | .leaf => .leaf
  | .node _ left key right => .node .black left key right

def KeySet.insert (set : KeySet) (target : String) : KeySet :=
  (insertAux target set).makeBlack

def KeySet.InSet (target : String) : KeySet → Prop
  | .leaf => False
  | .node _ left key right => InSet target left ∨ target = key ∨ InSet target right

def KeySet.Ordered : KeySet → Prop
  | .leaf => True
  | .node _ left key right =>
    Ordered left ∧ Ordered right ∧
      (∀ x, InSet x left → compare x key = .lt) ∧
      (∀ x, InSet x right → compare key x = .lt)

def KeySet.size : KeySet → Nat
  | .leaf => 0
  | .node _ left _ right => 1 + left.size + right.size

def KeySet.height : KeySet → Nat
  | .leaf => 0
  | .node _ left _ right => 1 + max left.height right.height

def KeySet.IsBlack : KeySet → Prop
  | .leaf => True
  | .node .black _ _ _ => True
  | .node .red _ _ _ => False

def KeySet.RedBlack : Nat → KeySet → Prop
  | bh, .leaf => bh = 0
  | bh, .node .black left _ right =>
    ∃ bh', bh = bh' + 1 ∧ RedBlack bh' left ∧ RedBlack bh' right
  | bh, .node .red left _ right =>
    RedBlack bh left ∧ RedBlack bh right ∧ IsBlack left ∧ IsBlack right

def KeySet.AlmostRedBlack : Nat → KeySet → Prop
  | bh, .leaf => bh = 0
  | bh, .node .black left _ right =>
    ∃ bh', bh = bh' + 1 ∧ RedBlack bh' left ∧ RedBlack bh' right
  | bh, .node .red left _ right =>
    RedBlack bh left ∧ RedBlack bh right

private theorem KeySet.balance_mem (c : KeyColor) (l : KeySet) (k : String) (r : KeySet)
    (x : String) :
    InSet x (balance c l k r) ↔ InSet x l ∨ x = k ∨ InSet x r := by
  unfold balance
  split <;> simp only [InSet]
  · constructor
    · rintro ((ha | rfl | hb) | rfl | (hc | rfl | hd))
      · exact .inl (.inl (.inl ha))
      · exact .inl (.inl (.inr (.inl rfl)))
      · exact .inl (.inl (.inr (.inr hb)))
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr hc))
      · exact .inr (.inl rfl)
      · exact .inr (.inr hd)
    · rintro (((ha | rfl | hb) | rfl | hc) | rfl | hd)
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr hb))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr hd)))
  · constructor
    · rintro ((ha | rfl | hb) | rfl | (hc | rfl | hd))
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr (.inl hb)))
      · exact .inl (.inr (.inr (.inr (.inl rfl))))
      · exact .inl (.inr (.inr (.inr (.inr hc))))
      · exact .inr (.inl rfl)
      · exact .inr (.inr hd)
    · rintro ((ha | rfl | (hb | rfl | hc)) | rfl | hd)
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr hb))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr hd)))
  · constructor
    · rintro ((ha | rfl | hb) | rfl | (hc | rfl | hd))
      · exact .inl ha
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl (.inl hb)))
      · exact .inr (.inr (.inl (.inr (.inl rfl))))
      · exact .inr (.inr (.inl (.inr (.inr hc))))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr hd)))
    · rintro (ha | rfl | ((hb | rfl | hc) | rfl | hd))
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr hb))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr hd)))
  · constructor
    · rintro ((ha | rfl | hb) | rfl | (hc | rfl | hd))
      · exact .inl ha
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hb))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl hc))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hd)))))
    · rintro (ha | rfl | (hb | rfl | (hc | rfl | hd)))
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr hb))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr hd)))

private theorem KeySet.balance_ordered (c : KeyColor) (l : KeySet) (k : String) (r : KeySet)
    (ol : Ordered l) (or' : Ordered r)
    (hl : ∀ x, InSet x l → compare x k = .lt)
    (hr : ∀ x, InSet x r → compare k x = .lt) :
    Ordered (balance c l k r) := by
  unfold balance
  split
  · rename_i a x b y c'
    rcases ol with ⟨⟨oa, ob, hax, hxb⟩, oc', hxy, hyc⟩
    refine ⟨⟨oa, ob, hax, hxb⟩, ⟨oc', or', ?_, hr⟩, ?_, ?_⟩
    · exact fun u hu => hl u (.inr (.inr hu))
    · intro u hu
      exact hxy u hu
    · intro u hu
      rcases hu with hc' | rfl | hd
      · exact hyc u hc'
      · exact hl y (.inr (.inl rfl))
      · exact string_compare_lt_trans (hl y (.inr (.inl rfl))) (hr u hd)
  · rename_i a x b y c' _
    rcases ol with ⟨oa, ⟨ob, oc', hby, hyc⟩, hxa, hxb⟩
    refine ⟨⟨oa, ob, hxa, fun u hu => hxb u (.inl hu)⟩,
      ⟨oc', or', fun u hu => hl u (.inr (.inr (.inr (.inr hu)))), hr⟩, ?_, ?_⟩
    · intro u hu
      rcases hu with ha | rfl | hb
      · exact string_compare_lt_trans (hxa u ha) (hxb y (.inr (.inl rfl)))
      · exact hxb y (.inr (.inl rfl))
      · exact hby u hb
    · intro u hu
      rcases hu with hc' | rfl | hd
      · exact hyc u hc'
      · exact hl y (.inr (.inr (.inr (.inl rfl))))
      · exact string_compare_lt_trans (hl y (.inr (.inr (.inr (.inl rfl))))) (hr u hd)
  · rename_i b y c' z d _ _
    rcases or' with ⟨⟨ob, oc', hby, hyc⟩, od, hzb, hzd⟩
    refine ⟨⟨ol, ob, hl, fun u hu => hr u (.inl (.inl hu))⟩,
      ⟨oc', od, fun u hu => hzb u (.inr (.inr hu)), hzd⟩, ?_, ?_⟩
    · intro u hu
      rcases hu with ha | rfl | hb
      · exact string_compare_lt_trans (hl u ha) (hr y (.inl (.inr (.inl rfl))))
      · exact hr y (.inl (.inr (.inl rfl)))
      · exact hby u hb
    · intro u hu
      rcases hu with hc' | rfl | hd
      · exact hyc u hc'
      · exact hzb y (.inr (.inl rfl))
      · exact string_compare_lt_trans (hzb y (.inr (.inl rfl))) (hzd u hd)
  · rename_i b y c' z d _ _ _
    rcases or' with ⟨ob, ⟨oc', od, hcz, hzd⟩, hyb, hyc⟩
    refine ⟨⟨ol, ob, hl, fun u hu => hr u (.inl hu)⟩, ⟨oc', od, hcz, hzd⟩, ?_, ?_⟩
    · intro u hu
      rcases hu with ha | rfl | hb
      · exact string_compare_lt_trans (hl u ha) (hr y (.inr (.inl rfl)))
      · exact hr y (.inr (.inl rfl))
      · exact hyb u hb
    · intro u hu
      exact hyc u hu
  · exact ⟨ol, or', hl, hr⟩

private theorem KeySet.insertAux_mem (target : String) (set : KeySet) (x : String) :
    InSet x (insertAux target set) ↔ x = target ∨ InSet x set := by
  induction set with
  | leaf =>
    simp [insertAux, InSet]
  | node color left key right ihl ihr =>
    unfold insertAux
    rw [cmp_eq_compare]
    cases h : compare target key with
    | lt =>
      rw [balance_mem, ihl]
      simp only [InSet]
      constructor
      · rintro ((rfl | hl) | rfl | hr)
        · exact .inl rfl
        · exact .inr (.inl hl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr hr))
      · rintro (rfl | (hl | rfl | hr))
        · exact .inl (.inl rfl)
        · exact .inl (.inr hl)
        · exact .inr (.inl rfl)
        · exact .inr (.inr hr)
    | eq =>
      have same := (string_compare_eq_iff target key).mp h
      subst same
      simp only [InSet]
      constructor
      · exact fun mem => .inr mem
      · rintro (rfl | mem)
        · exact .inr (.inl rfl)
        · exact mem
    | gt =>
      rw [balance_mem, ihr]
      simp only [InSet]
      constructor
      · rintro (hl | rfl | (rfl | hr))
        · exact .inr (.inl hl)
        · exact .inr (.inr (.inl rfl))
        · exact .inl rfl
        · exact .inr (.inr (.inr hr))
      · rintro (rfl | (hl | rfl | hr))
        · exact .inr (.inr (.inl rfl))
        · exact .inl hl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr hr))

private theorem KeySet.makeBlack_mem (set : KeySet) (x : String) :
    InSet x set.makeBlack ↔ InSet x set := by
  cases set <;> simp [makeBlack, InSet]

theorem KeySet.insert_mem (set : KeySet) (target x : String) :
    InSet x (set.insert target) ↔ x = target ∨ InSet x set :=
  (makeBlack_mem _ x).trans (insertAux_mem target set x)

private theorem KeySet.insertAux_ordered (target : String) (set : KeySet) (ord : Ordered set) :
    Ordered (insertAux target set) := by
  induction set with
  | leaf =>
    exact ⟨trivial, trivial, fun _ h => False.elim h, fun _ h => False.elim h⟩
  | node color left key right ihl ihr =>
    rcases ord with ⟨ol, or', hl, hr⟩
    unfold insertAux
    rw [cmp_eq_compare]
    cases h : compare target key with
    | lt =>
      refine balance_ordered color _ key right (ihl ol) or' (fun x hx => ?_) hr
      rcases (insertAux_mem target left x).mp hx with rfl | old
      · exact h
      · exact hl x old
    | eq =>
      exact ⟨ol, or', hl, hr⟩
    | gt =>
      refine balance_ordered color left key _ ol (ihr or') hl (fun x hx => ?_)
      rcases (insertAux_mem target right x).mp hx with rfl | old
      · exact (string_compare_gt_iff_lt x key).mp h
      · exact hr x old

private theorem KeySet.makeBlack_ordered (set : KeySet) (ord : Ordered set) :
    Ordered set.makeBlack := by
  cases set <;> exact ord

theorem KeySet.insert_ordered (set : KeySet) (target : String) (ord : Ordered set) :
    Ordered (set.insert target) :=
  makeBlack_ordered _ (insertAux_ordered target set ord)

theorem KeySet.contains_iff (set : KeySet) (ord : Ordered set) (target : String) :
    set.contains target = true ↔ InSet target set := by
  induction set with
  | leaf => simp [contains, InSet]
  | node color left key right ihl ihr =>
    rcases ord with ⟨ol, or', hl, hr⟩
    unfold contains InSet
    rw [cmp_eq_compare]
    cases h : compare target key with
    | lt =>
      rw [ihl ol]
      constructor
      · exact fun mem => .inl mem
      · rintro (mem | rfl | mem)
        · exact mem
        · rw [Std.ReflOrd.compare_self] at h; cases h
        · have lt' := string_compare_lt_trans h (hr target mem)
          rw [Std.ReflOrd.compare_self] at lt'; cases lt'
    | eq =>
      have same := (string_compare_eq_iff target key).mp h
      simp [same]
    | gt =>
      rw [ihr or']
      have ltKey := (string_compare_gt_iff_lt target key).mp h
      constructor
      · exact fun mem => .inr (.inr mem)
      · rintro (mem | rfl | mem)
        · have lt' := string_compare_lt_trans ltKey (hl target mem)
          rw [Std.ReflOrd.compare_self] at lt'; cases lt'
        · rw [Std.ReflOrd.compare_self] at h; cases h
        · exact mem

private theorem KeySet.redBlack_almost {bh : Nat} {set : KeySet} (rb : RedBlack bh set) :
    AlmostRedBlack bh set := by
  cases set with
  | leaf => exact rb
  | node color left key right =>
    cases color with
    | black => exact rb
    | red => exact ⟨rb.1, rb.2.1⟩

private theorem KeySet.balance_black_left {bh : Nat} {l r : KeySet} {k : String}
    (hl : AlmostRedBlack bh l) (hr : RedBlack bh r) :
    RedBlack (bh + 1) (balance .black l k r) := by
  unfold balance
  split
  · rcases hl with ⟨hll, hlr⟩
    exact ⟨⟨bh, rfl, hll.1, hll.2.1⟩, ⟨bh, rfl, hlr, hr⟩, trivial, trivial⟩
  · rcases hl with ⟨hll, hlr⟩
    exact ⟨⟨bh, rfl, hll, hlr.1⟩, ⟨bh, rfl, hlr.2.1, hr⟩, trivial, trivial⟩
  · exact False.elim hr.2.2.1
  · exact False.elim hr.2.2.2
  · rename_i l' _ r' _ _ _ _ no1 no2 _ _
    refine ⟨bh, rfl, ?_, hr⟩
    cases l' with
    | leaf => exact hl
    | node cl ll lk lr =>
      cases cl with
      | black => exact hl
      | red =>
        rcases hl with ⟨hll, hlr⟩
        refine ⟨hll, hlr, ?_, ?_⟩
        · cases ll with
          | leaf => trivial
          | node cll lll llk llr =>
            cases cll with
            | black => trivial
            | red => exact False.elim (no1 lll llk llr lk lr rfl rfl)
        · cases lr with
          | leaf => trivial
          | node clr lrl lrk lrr =>
            cases clr with
            | black => trivial
            | red => exact False.elim (no2 ll lk lrl lrk lrr rfl rfl)

private theorem KeySet.balance_black_right {bh : Nat} {l r : KeySet} {k : String}
    (hl : RedBlack bh l) (hr : AlmostRedBlack bh r) :
    RedBlack (bh + 1) (balance .black l k r) := by
  unfold balance
  split
  · exact False.elim hl.2.2.1
  · exact False.elim hl.2.2.2
  · rcases hr with ⟨hbc, hd⟩
    exact ⟨⟨bh, rfl, hl, hbc.1⟩, ⟨bh, rfl, hbc.2.1, hd⟩, trivial, trivial⟩
  · rcases hr with ⟨hb, hcd⟩
    exact ⟨⟨bh, rfl, hl, hb⟩, ⟨bh, rfl, hcd.1, hcd.2.1⟩, trivial, trivial⟩
  · rename_i l' _ r' _ _ _ _ _ _ no3 no4
    refine ⟨bh, rfl, hl, ?_⟩
    cases r' with
    | leaf => exact hr
    | node cr rl rk rr =>
      cases cr with
      | black => exact hr
      | red =>
        rcases hr with ⟨hrl, hrr⟩
        refine ⟨hrl, hrr, ?_, ?_⟩
        · cases rl with
          | leaf => trivial
          | node crl rll rlk rlr =>
            cases crl with
            | black => trivial
            | red => exact False.elim (no3 rll rlk rlr rk rr rfl rfl)
        · cases rr with
          | leaf => trivial
          | node crr rrl rrk rrr =>
            cases crr with
            | black => trivial
            | red => exact False.elim (no4 rl rk rrl rrk rrr rfl rfl)

private theorem KeySet.insertAux_redBlack (target : String) :
    ∀ {bh : Nat} (set : KeySet), RedBlack bh set →
      AlmostRedBlack bh (insertAux target set) ∧
        (IsBlack set → RedBlack bh (insertAux target set)) := by
  intro bh set
  induction set generalizing bh with
  | leaf =>
    intro rb
    cases rb
    exact ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, trivial, trivial⟩⟩
  | node color left key right ihl ihr =>
    intro rb
    cases color with
    | black =>
      rcases rb with ⟨bh', rfl, hl, hr⟩
      have step : RedBlack (bh' + 1) (insertAux target (.node .black left key right)) := by
        unfold insertAux
        rw [cmp_eq_compare]
        cases compare target key with
        | lt => exact balance_black_left (ihl hl).1 hr
        | eq => exact ⟨bh', rfl, hl, hr⟩
        | gt => exact balance_black_right hl (ihr hr).1
      exact ⟨redBlack_almost step, fun _ => step⟩
    | red =>
      rcases rb with ⟨hl, hr, hbl, hbr⟩
      refine ⟨?_, fun h => False.elim h⟩
      unfold insertAux
      rw [cmp_eq_compare]
      cases compare target key with
      | lt =>
        show AlmostRedBlack bh (.node .red (insertAux target left) key right)
        exact ⟨(ihl hl).2 hbl, hr⟩
      | eq => exact ⟨hl, hr⟩
      | gt =>
        show AlmostRedBlack bh (.node .red left key (insertAux target right))
        exact ⟨hl, (ihr hr).2 hbr⟩

theorem KeySet.insert_redBlack {bh : Nat} (set : KeySet) (target : String) (rb : RedBlack bh set) :
    ∃ bh', RedBlack bh' (set.insert target) ∧ IsBlack (set.insert target) := by
  have almost := (insertAux_redBlack target set rb).1
  unfold insert makeBlack
  cases h : insertAux target set with
  | leaf =>
    rw [h] at almost
    exact ⟨0, rfl, trivial⟩
  | node color left key right =>
    rw [h] at almost
    cases color with
    | black =>
      rcases almost with ⟨bh', rfl, hl, hr⟩
      exact ⟨bh' + 1, ⟨bh', rfl, hl, hr⟩, trivial⟩
    | red =>
      rcases almost with ⟨hl, hr⟩
      exact ⟨bh + 1, ⟨bh, rfl, hl, hr⟩, trivial⟩

private theorem KeySet.redBlack_height_aux :
    ∀ {bh : Nat} (set : KeySet), RedBlack bh set →
      (IsBlack set → set.height ≤ 2 * bh) ∧ set.height ≤ 2 * bh + 1 := by
  intro bh set
  induction set generalizing bh with
  | leaf =>
    intro rb
    cases rb
    simp [height]
  | node color left key right ihl ihr =>
    intro rb
    cases color with
    | black =>
      rcases rb with ⟨bh', rfl, hl, hr⟩
      have bl := (ihl hl).2
      have br := (ihr hr).2
      simp only [height]
      constructor
      · intro _
        omega
      · omega
    | red =>
      rcases rb with ⟨hl, hr, hbl, hbr⟩
      have bl := (ihl hl).1 hbl
      have br := (ihr hr).1 hbr
      simp only [height]
      exact ⟨fun h => False.elim h, by omega⟩

theorem KeySet.redBlack_height_le {bh : Nat} (set : KeySet) (rb : RedBlack bh set)
    (black : IsBlack set) : set.height ≤ 2 * bh :=
  (redBlack_height_aux set rb).1 black

theorem KeySet.redBlack_size_ge :
    ∀ {bh : Nat} (set : KeySet), RedBlack bh set → 2 ^ bh ≤ set.size + 1 := by
  intro bh set
  induction set generalizing bh with
  | leaf =>
    intro rb
    cases rb
    simp [size]
  | node color left key right ihl ihr =>
    intro rb
    cases color with
    | black =>
      rcases rb with ⟨bh', rfl, hl, hr⟩
      have sl := ihl hl
      have sr := ihr hr
      have powStep : 2 ^ (bh' + 1) = 2 ^ bh' + 2 ^ bh' := by
        rw [Nat.pow_succ]
        omega
      simp only [size, powStep]
      omega
    | red =>
      rcases rb with ⟨hl, hr, _, _⟩
      have sl := ihl hl
      simp only [size]
      omega

theorem KeySet.fold_redBlack_bound (keys : List String) :
    let set := keys.foldl KeySet.insert .leaf
    set.Ordered ∧ (∀ k, set.contains k = true ↔ k ∈ keys) ∧
      ∃ bh, set.RedBlack bh ∧ set.IsBlack ∧ set.height ≤ 2 * bh ∧
        2 ^ bh ≤ set.size + 1 := by
  have step : ∀ (xs : List String) (acc : KeySet) (seen : List String),
      acc.Ordered → (∀ k, acc.InSet k ↔ k ∈ seen) →
      (∃ bh, acc.RedBlack bh ∧ acc.IsBlack) →
      let final := xs.foldl KeySet.insert acc
      final.Ordered ∧ (∀ k, final.InSet k ↔ k ∈ seen ++ xs) ∧
        ∃ bh, final.RedBlack bh ∧ final.IsBlack := by
    intro xs
    induction xs with
    | nil =>
      intro acc seen ord mem rb
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨ord, mem, rb⟩
    | cons x rest ih =>
      intro acc seen ord mem ⟨bh, rb, _⟩
      obtain ⟨bh', rb', blk'⟩ := insert_redBlack acc x rb
      have next := ih (acc.insert x) (seen ++ [x]) (insert_ordered acc x ord)
        (fun k => by
          rw [insert_mem, mem, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.symm, fun h => h.symm⟩)
        ⟨bh', rb', blk'⟩
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using next
  obtain ⟨ord, mem, bh, rb, blk⟩ := step keys .leaf [] trivial (fun _ => by simp [InSet])
    ⟨0, rfl, trivial⟩
  refine ⟨ord, fun k => (contains_iff _ ord k).trans (by simpa using mem k),
    bh, rb, blk, redBlack_height_le _ rb blk, redBlack_size_ge _ rb⟩

def defaultMaxContainerItems : Nat := 16384

inductive Value.WithinItems (cap : Nat) : Value → Prop
  | null : WithinItems cap .null
  | bool (b : Bool) : WithinItems cap (.bool b)
  | number (s : String) : WithinItems cap (.number s)
  | string (s : String) : WithinItems cap (.string s)
  | array {values : List Value} (bounded : values.length ≤ cap)
      (items : ∀ v ∈ values, WithinItems cap v) : WithinItems cap (.array values)
  | object {members : List (String × Value)} (bounded : members.length ≤ cap)
      (items : ∀ pair ∈ members, WithinItems cap pair.2) : WithinItems cap (.object members)

private def checkLimit (limit : Option Nat) (count : Nat) (kind : String) : Except String Unit :=
  match limit with
  | none => .ok ()
  | some cap => if count ≥ cap then .error s!"JSON {kind} exceeds {cap} items" else .ok ()

private theorem checkLimit_none (count : Nat) (kind : String) :
    checkLimit none count kind = .ok () := rfl

private theorem checkLimit_ok {limit : Option Nat} {count : Nat} {kind : String}
    (ok : checkLimit limit count kind = .ok ()) : ∀ cap, limit = some cap → count < cap := by
  intro cap eq
  subst eq
  unfold checkLimit at ok
  dsimp only at ok
  split at ok
  · exact nomatch ok
  · omega

private theorem checkLimit_some_of_lt {cap count : Nat} {kind : String} (lt : count < cap) :
    checkLimit (some cap) count kind = .ok () := by
  unfold checkLimit
  have notGe : ¬count ≥ cap := by omega
  simp [notGe]

mutual
private def value (limit : Option Nat) :
    Nat → Nat → List Char → Except String (Value × List Char)
  | 0, _, _ => .error "JSON input exhausted"
  | fuel + 1, depth, input => do
    if depth > 128 then throw "JSON nesting exceeds 128"
    let cs := ws input
    match cs with
    | '"' :: _ => let (s, rest) ← stringValue cs; return (.string s, rest)
    | '{' :: rest =>
      match ws rest with
      | '}' :: tail => return (.object [], tail)
      | rest => fields limit fuel (depth + 1) rest [] .leaf 0
    | '[' :: rest =>
      match ws rest with
      | ']' :: tail => return (.array [], tail)
      | rest => elements limit fuel (depth + 1) rest [] 0
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => return (.null, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => return (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => return (.bool false, rest)
    | c :: _ => if c == '-' || c.isDigit then number cs else throw "invalid JSON value"
    | [] => throw "missing JSON value"
private def fields (limit : Option Nat) :
    Nat → Nat → List Char → List (String × Value) → KeySet → Nat →
      Except String (Value × List Char)
  | 0, _, _, _, _, _ => .error "JSON input exhausted"
  | fuel + 1, depth, cs, revOut, seen, count => do
    checkLimit limit count "object"
    let (key, rest) ← stringValue (ws cs)
    if seen.contains key then throw s!"duplicate JSON key {key}"
    let rest ← require ':' (ws rest)
    let (v, rest) ← value limit fuel depth rest
    let revOut := (key, v) :: revOut
    let seen := seen.insert key
    match ws rest with
    | '}' :: tail => return (.object revOut.reverse, tail)
    | ',' :: tail => fields limit fuel depth tail revOut seen (count + 1)
    | _ => throw "expected object separator or end"
private def elements (limit : Option Nat) :
    Nat → Nat → List Char → List Value → Nat → Except String (Value × List Char)
  | 0, _, _, _, _ => .error "JSON input exhausted"
  | fuel + 1, depth, cs, revOut, count => do
    checkLimit limit count "array"
    let (v, rest) ← value limit fuel depth cs
    let revOut := v :: revOut
    match ws rest with
    | ']' :: tail => return (.array revOut.reverse, tail)
    | ',' :: tail => elements limit fuel depth tail revOut (count + 1)
    | _ => throw "expected array separator or end"
end

end Acorn.Json

end

public section

namespace Acorn.Json

def parse (text : String) : Except String Value := do
  let (v, rest) ← value none (text.length + 2) 0 text.toList
  unless (ws rest).isEmpty do throw "trailing JSON input"
  return v

def parseBounded (maxItems : Nat := defaultMaxContainerItems) (text : String) :
    Except String Value := do
  let (v, rest) ← value (some maxItems) (text.length + 2) 0 text.toList
  unless (ws rest).isEmpty do throw "trailing JSON input"
  return v

end Acorn.Json

end

@[expose] public section

namespace Acorn.Json

theorem parse_empty : (parse "").isOk = false := by decide +kernel

theorem parse_emptyObject : (parse "{}").isOk = true := by decide +kernel

def unicodeWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 ||
    n == 0x202f || n == 0x205f || n == 0x3000

def Value.numeral : Value → Option Numeral
  | .number spelling =>
    match Numeral.scan spelling.toList with
    | some (numeral, []) => some numeral
    | _ => none
  | _ => none

def Value.Numeric (value : Value) : Prop :=
  ∃ numeral : Numeral, numeral.Formed ∧ value = .number (String.ofList numeral.chars)

theorem Value.numeral_iff (value : Value) (numeral : Numeral) :
    value.numeral = some numeral ↔
      numeral.Formed ∧ value = .number (String.ofList numeral.chars) := by
  constructor
  · intro found
    cases value with
    | number spelling =>
      change (match Numeral.scan spelling.toList with
        | some (numeral, []) => some numeral
        | _ => none) = some numeral at found
      cases scanned : Numeral.scan spelling.toList with
      | none =>
        rw [scanned] at found
        exact nomatch found
      | some pair =>
        obtain ⟨read, rest⟩ := pair
        rw [scanned] at found
        cases rest with
        | cons head tail => exact nomatch found
        | nil =>
          cases Option.some.inj found
          obtain ⟨formed, parts⟩ := Numeral.scan_formed scanned
          rw [List.append_nil] at parts
          refine ⟨formed, ?_⟩
          rw [← parts, String.ofList_toList]
    | null | bool _ | string _ | array _ | object _ => exact nomatch found
  · rintro ⟨formed, rfl⟩
    unfold Value.numeral
    simp only [String.toList_ofList, Numeral.scan_chars numeral formed]

def Value.text : Value → Except String String
  | .string s => if s.toList.all unicodeWhitespace then .error "expected nonempty string" else .ok s
  | _ => .error "expected nonempty string"

def Value.natural : Value → Except String Nat
  | .number s => match Digits.read s with
    | some n => if n < 2^64 then .ok n else .error "unsigned integer overflow"
    | none => .error "expected unsigned integer"
  | _ => .error "expected unsigned integer"

def Value.list : Value → Except String (List Value)
  | .array vs => .ok vs
  | _ => .error "expected array"

def Value.fields : Value → Except String (List (String × Value))
  | .object vs => .ok vs
  | _ => .error "expected object"

def Value.optional : Value → Option Value
  | .null => none
  | v => some v

def Value.member (name : String) : Value → Option Value
  | .object fields => (fields.find? fun field => field.1 = name).map (·.2)
  | _ => none

def Value.Member (name : String) (outer inner : Value) : Prop :=
  ∃ before after : List (String × Value),
    outer = .object (before ++ (name, inner) :: after) ∧ ∀ field ∈ before, field.1 ≠ name

theorem Value.member_iff (name : String) (outer inner : Value) :
    outer.member name = some inner ↔ Value.Member name outer inner := by
  unfold Value.Member
  cases outer with
  | object fields =>
    unfold Value.member
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨key, value⟩, found, rfl⟩
      obtain ⟨named, before, after, rfl, others⟩ := List.find?_eq_some_iff_append.mp found
      have same : key = name := by simpa using named
      subst same
      exact ⟨before, after, rfl, fun field inside => by simpa using others field inside⟩
    · rintro ⟨before, after, same, others⟩
      cases same
      exact ⟨(name, inner), List.find?_eq_some_iff_append.mpr
        ⟨by simp, before, after, rfl, fun field inside => by simpa using others field inside⟩,
        rfl⟩
  | null | bool _ | number _ | string _ | array _ =>
    exact ⟨fun found => (nomatch found), fun ⟨_, _, same, _⟩ => (nomatch same)⟩

def Plain (c : Char) : Prop :=
  c ≠ '"' ∧ c ≠ '\\' ∧ 32 ≤ c.toNat

instance (c : Char) : Decidable (Plain c) :=
  inferInstanceAs (Decidable (c ≠ '"' ∧ c ≠ '\\' ∧ 32 ≤ c.toNat))

inductive Scalar where
  | text (value : String)
  | number (numeral : Numeral)
  | flag (value : Bool)

def Scalar.value : Scalar → Value
  | .text value => .string value
  | .number numeral => .number (String.ofList numeral.chars)
  | .flag value => .bool value

def Scalar.chars : Scalar → List Char
  | .text value => '"' :: (value.toList ++ ['"'])
  | .number numeral => numeral.chars
  | .flag true => ['t', 'r', 'u', 'e']
  | .flag false => ['f', 'a', 'l', 's', 'e']

def Scalar.Simple : Scalar → Prop
  | .text value => ∀ c ∈ value.toList, Plain c
  | .number numeral => numeral.Formed ∧ numeral.exponent = none
  | .flag _ => True

private theorem ws_cons (c : Char) (cs : List Char)
    (solid : (c == ' ' || c == '\r' || c == '\n' || c == '\t') = false) :
    ws (c :: cs) = c :: cs := by
  unfold ws
  rw [List.dropWhile_cons, solid]
  rfl

private theorem foldl_push (characters : List Char) (out : String) :
    characters.foldl String.push out = out ++ String.ofList characters := by
  induction characters generalizing out with
  | nil => simp
  | cons head tail hold =>
    rw [List.foldl_cons, hold, String.push_eq_append, String.ofList_cons, String.append_assoc]

private theorem stringBody_step (c : Char) (cs : List Char) (out : String) (fuel : Nat)
    (plain : Plain c) :
    stringBody (fuel + 1) (c :: cs) out = stringBody fuel cs (out.push c) := by
  obtain ⟨quote, solidus, visible⟩ := plain
  conv => lhs; unfold stringBody
  split
  · rename_i wrong
    exact nomatch wrong
  · rename_i wrong
    exact absurd (List.cons.inj wrong).1 quote
  · rename_i wrong
    exact absurd (List.cons.inj wrong).1 solidus
  · rename_i wrong
    exact absurd (List.cons.inj wrong).1 solidus
  · rename_i other others same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    simp only [Nat.not_lt.mpr visible, ↓reduceIte]

private theorem stringBody_plain (characters rest : List Char) (out : String) (fuel : Nat)
    (plain : ∀ c ∈ characters, Plain c) (enough : characters.length < fuel) :
    stringBody fuel (characters ++ '"' :: rest) out =
      .ok (characters.foldl String.push out, rest) := by
  induction characters generalizing out fuel with
  | nil =>
    cases fuel with
    | zero => exact absurd enough (Nat.lt_irrefl 0)
    | succ fuel => rfl
  | cons head tail hold =>
    cases fuel with
    | zero => exact absurd enough (Nat.not_lt_zero _)
    | succ fuel =>
      show stringBody (fuel + 1) (head :: (tail ++ '"' :: rest)) out = _
      rw [stringBody_step head _ out fuel (plain head List.mem_cons_self), List.foldl_cons]
      exact hold (out.push head) fuel
        (fun c inside => plain c (List.mem_cons_of_mem head inside))
        (Nat.lt_of_succ_lt_succ enough)

private theorem stringValue_plain (characters rest : List Char)
    (plain : ∀ c ∈ characters, Plain c) :
    stringValue ('"' :: (characters ++ '"' :: rest)) = .ok (String.ofList characters, rest) := by
  unfold stringValue
  show (stringBody ('"' :: (characters ++ '"' :: rest)).length (characters ++ '"' :: rest) "") = _
  rw [stringBody_plain characters rest "" _ plain (by simp; omega), foldl_push,
    String.empty_append]

private def Stops (rest : List Char) : Prop :=
  ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

theorem Numeral.scan_append (numeral : Numeral) (formed : numeral.Formed)
    (bare : numeral.exponent = none) (rest : List Char)
    (stop : ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    Numeral.scan (numeral.chars ++ rest) = some (numeral, rest) := by
  have wholeChecked : numeral.whole = ['0'] ∨
      (numeral.whole ≠ [] ∧ (∀ c ∈ numeral.whole, c.isDigit = true) ∧
        numeral.whole.head? ≠ some '0') :=
    formed.whole.imp id fun run =>
      ⟨run.1, fun c member => (Numeral.digit_iff c).mpr (run.2.1 c member), run.2.2⟩
  have fractionChecked : ∀ digits, numeral.fraction = some digits →
      digits ≠ [] ∧ ∀ c ∈ digits, c.isDigit = true := fun digits same =>
    ⟨(formed.fraction digits same).1, fun c member =>
      (Numeral.digit_iff c).mpr ((formed.fraction digits same).2 c member)⟩
  have exponent : Numeral.scanExponent rest = some (none, rest) := by
    cases rest with
    | nil => rfl
    | cons head others =>
      obtain ⟨_, _, lower, upper⟩ := stop head rfl
      simp only [Numeral.scanExponent, lower, upper, ↓reduceIte]
  have fraction := Numeral.scanFraction_append numeral.fraction rest fractionChecked
    fun c first => ⟨(stop c first).1, (stop c first).2.1⟩
  have fractionStop : ∀ c,
      (Numeral.fractionChars numeral.fraction ++ rest).head? = some c → c.isDigit = false := by
    intro c first
    cases present : numeral.fraction with
    | none =>
      rw [present] at first
      exact (stop c first).1
    | some digits =>
      rw [present] at first
      have point : c = '.' := (Option.some.inj first).symm
      subst point
      decide
  have whole := Numeral.scanWhole_append numeral.whole
    (Numeral.fractionChars numeral.fraction ++ rest) wholeChecked fractionStop
  have plain : ∀ c, (numeral.whole ++ (Numeral.fractionChars numeral.fraction ++
      rest)).head? = some c → c ≠ '-' := by
    intro c first
    rcases wholeChecked with zero | ⟨nonempty, all, _⟩
    · rw [zero] at first
      have same : c = '0' := (Option.some.inj first).symm
      subst same
      decide
    · cases shape : numeral.whole with
      | nil => exact absurd shape nonempty
      | cons head others =>
        rw [shape] at first all
        have same : c = head := (Option.some.inj first).symm
        subst same
        exact (Numeral.digit_other (all c List.mem_cons_self)).1
  have minus := Numeral.scanMinus_append numeral.negative
    (numeral.whole ++ (Numeral.fractionChars numeral.fraction ++ rest)) plain
  have spelled : numeral.chars ++ rest =
      (if numeral.negative then ['-'] else []) ++
        (numeral.whole ++ (Numeral.fractionChars numeral.fraction ++ rest)) := by
    unfold Numeral.chars
    rw [bare]
    simp only [Numeral.exponentChars, List.append_nil, List.append_assoc]
  have same : numeral = ⟨numeral.negative, numeral.whole, numeral.fraction, none⟩ := by
    cases numeral
    cases bare
    rfl
  unfold Numeral.scan
  rw [spelled, minus]
  simp only [whole, Option.bind_some, fraction, exponent, Option.map_some]
  rw [← same]

private theorem number_append (numeral : Numeral) (formed : numeral.Formed)
    (bare : numeral.exponent = none) (rest : List Char) (stop : Stops rest) :
    number (numeral.chars ++ rest) = .ok (.number (String.ofList numeral.chars), rest) := by
  unfold number
  rw [Numeral.scan_append numeral formed bare rest stop]

private def Delimited (rest : List Char) : Prop :=
  ∃ tail, rest = ',' :: tail ∨ rest = '}' :: tail

private theorem Delimited.stops {rest : List Char} (delimited : Delimited rest) : Stops rest := by
  obtain ⟨tail, rfl | rfl⟩ := delimited <;>
    (intro c first
     cases Option.some.inj first
     decide)

private theorem Numeral.chars_head (numeral : Numeral) (formed : numeral.Formed) :
    ∃ first more, numeral.chars = first :: more ∧ (first = '-' ∨ first.isDigit = true) := by
  unfold Numeral.chars
  cases numeral.negative with
  | true => exact ⟨'-', _, rfl, .inl rfl⟩
  | false =>
    rcases formed.whole with zero | ⟨nonempty, all, _⟩
    · rw [zero]
      exact ⟨'0', _, rfl, .inr (by decide)⟩
    · cases shape : numeral.whole with
      | nil => exact absurd shape nonempty
      | cons head others =>
        rw [shape] at all
        exact ⟨head, _, rfl, .inr ((Numeral.digit_iff head).mpr (all head List.mem_cons_self))⟩

private theorem value_scalar (scalar : Scalar) (simple : scalar.Simple) (rest : List Char)
    (delimited : Delimited rest) (fuel depth : Nat) (shallow : depth ≤ 128) :
    value none (fuel + 1) depth (scalar.chars ++ rest) = .ok (scalar.value, rest) := by
  have deep : ¬depth > 128 := Nat.not_lt.mpr shallow
  cases scalar with
  | text written =>
    have opened : ws ('"' :: (written.toList ++ '"' :: rest)) =
        '"' :: (written.toList ++ '"' :: rest) := ws_cons _ _ (by decide)
    show value none (fuel + 1) depth ('"' :: ((written.toList ++ ['"']) ++ rest)) = _
    rw [List.append_assoc, List.singleton_append]
    unfold value
    simp only [deep, ↓reduceIte, opened, stringValue_plain written.toList rest simple,
      String.ofList_toList]
    rfl
  | flag truth =>
    cases truth with
    | true =>
      show value none (fuel + 1) depth ('t' :: 'r' :: 'u' :: 'e' :: rest) = _
      unfold value
      simp only [deep, ↓reduceIte, ws_cons 't' _ (by decide)]
      rfl
    | false =>
      show value none (fuel + 1) depth ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) = _
      unfold value
      simp only [deep, ↓reduceIte, ws_cons 'f' _ (by decide)]
      rfl
  | number numeral =>
    obtain ⟨formed, bare⟩ := simple
    obtain ⟨first, more, spelled, leading⟩ := numeral.chars_head formed
    have read := number_append numeral formed bare rest delimited.stops
    have solid : (first == ' ' || first == '\r' || first == '\n' || first == '\t') = false := by
      rcases leading with rfl | digit
      · decide
      · have other : first ≠ ' ' ∧ first ≠ '\r' ∧ first ≠ '\n' ∧ first ≠ '\t' := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> rw [same] at digit <;>
            exact absurd digit (by decide)
        simp [other.1, other.2.1, other.2.2.1, other.2.2.2]
    have starts : (first == '-' || first.isDigit) = true := by
      rcases leading with rfl | digit
      · decide
      · simp [digit]
    have differs : first ≠ '"' ∧ first ≠ '{' ∧ first ≠ '[' ∧ first ≠ 'n' ∧ first ≠ 't' ∧
        first ≠ 'f' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro same <;> rw [same] at leading <;>
        exact absurd leading (by decide)
    show value none (fuel + 1) depth (numeral.chars ++ rest) = _
    rw [spelled] at read ⊢
    rw [List.cons_append] at read ⊢
    unfold value
    simp only [deep, ↓reduceIte, ws_cons first _ solid]
    split
    · rename_i wrong
      exact absurd (List.cons.inj wrong).1 differs.1
    · rename_i wrong
      exact absurd (List.cons.inj wrong).1 differs.2.1
    · rename_i wrong
      exact absurd (List.cons.inj wrong).1 differs.2.2.1
    · rename_i wrong
      exact absurd (List.cons.inj wrong).1 differs.2.2.2.1
    · rename_i wrong
      exact absurd (List.cons.inj wrong).1 differs.2.2.2.2.1
    · rename_i wrong
      exact absurd (List.cons.inj wrong).1 differs.2.2.2.2.2
    · rename_i c others same
      cases (List.cons.inj same).1
      simp only [starts, ↓reduceIte]
      have valued : (Scalar.number numeral).value =
          .number (String.ofList (first :: more)) := by
        show Value.number (String.ofList numeral.chars) = _
        rw [spelled]
      rw [valued]
      exact read
    · rename_i wrong
      exact nomatch wrong

private structure Entry where
  name : List Char
  text : List Char
  parsed : Value
  need : Nat

private def Entry.Read (depth : Nat) (entry : Entry) : Prop :=
  ∀ fuel rest, entry.need ≤ fuel → Delimited rest →
    value none fuel depth (entry.text ++ rest) = .ok (entry.parsed, rest)

private def Entry.chars (entry : Entry) : List Char :=
  '"' :: (entry.name ++ '"' :: ':' :: entry.text)

def joined : List (List Char) → List Char
  | [] => []
  | [text] => text
  | text :: next :: more => text ++ ',' :: joined (next :: more)

private def Entry.field (entry : Entry) : String × Value :=
  (String.ofList entry.name, entry.parsed)

private theorem fields_entries (entries : List Entry) (depth : Nat) :
    ∀ (revOut : List (String × Value)) (seen : KeySet) (count : Nat) (rest : List Char)
      (fuel : Nat),
      entries ≠ [] →
      (∀ entry ∈ entries, ∀ c ∈ entry.name, Plain c) →
      (∀ entry ∈ entries, entry.Read depth) →
      seen.Ordered →
      (∀ k, seen.InSet k ↔ k ∈ revOut.map Prod.fst) →
      (∀ entry ∈ entries, ∀ field ∈ revOut, field.1 ≠ String.ofList entry.name) →
      (entries.map fun entry => String.ofList entry.name).Nodup →
      (∀ entry ∈ entries, entry.need + entries.length ≤ fuel) →
      fields none fuel depth (joined (entries.map Entry.chars) ++ '}' :: rest) revOut seen
          count =
        .ok (.object (revOut.reverse ++ entries.map Entry.field), rest) := by
  induction entries with
  | nil => exact fun _ _ _ _ _ wrong => absurd rfl wrong
  | cons entry more hold =>
    intro revOut seen count rest fuel _ names read ord matches' fresh distinct enough
    have plain := names entry List.mem_cons_self
    have unseen : seen.contains (String.ofList entry.name) = false := by
      cases h : seen.contains (String.ofList entry.name) with
      | false => rfl
      | true =>
        have inRev := (matches' _).mp ((KeySet.contains_iff seen ord _).mp h)
        obtain ⟨field, held, same⟩ := List.mem_map.mp inRev
        exact absurd same (fresh entry List.mem_cons_self field held)
    obtain ⟨less, fueled⟩ : ∃ less, fuel = less + 1 :=
      ⟨fuel - 1, by have := enough entry List.mem_cons_self; simp at this; omega⟩
    subst fueled
    have needed : entry.need ≤ less := by
      have := enough entry List.mem_cons_self
      simp at this
      omega
    cases more with
    | nil =>
      have valued := read entry List.mem_cons_self less ('}' :: rest) needed ⟨rest, .inr rfl⟩
      show fields none (less + 1) depth
        ('"' :: (entry.name ++ '"' :: ':' :: entry.text) ++ '}' :: rest) revOut seen count = _
      rw [List.cons_append, List.append_assoc, List.cons_append, List.cons_append]
      unfold fields
      simp only [checkLimit_none, ws_cons '"' _ (by decide), stringValue_plain entry.name _ plain,
        Bind.bind, Except.bind, unseen, Bool.false_eq_true, ↓reduceIte, ws_cons ':' _ (by decide),
        require, beq_self_eq_true,
        show value none less depth (entry.text ++ '}' :: rest) =
          .ok (entry.parsed, '}' :: rest) from valued,
        ws_cons '}' _ (by decide), pure, Except.pure, List.reverse_cons, List.map_cons,
        List.map_nil]
      rfl
    | cons next others =>
      have following :
          Delimited (',' :: (joined ((next :: others).map Entry.chars) ++ '}' :: rest)) :=
        ⟨_, .inl rfl⟩
      have valued := read entry List.mem_cons_self less _ needed following
      have later := hold (entry.field :: revOut) (seen.insert (String.ofList entry.name))
        (count + 1) rest less (fun wrong => nomatch wrong)
        (fun other inside => names other (List.mem_cons_of_mem entry inside))
        (fun other inside => read other (List.mem_cons_of_mem entry inside))
        (KeySet.insert_ordered seen _ ord)
        (fun k => by
          rw [KeySet.insert_mem, matches', List.map_cons, List.mem_cons]
          rfl)
        (fun other inside field held => by
          rcases List.mem_cons.mp held with rfl | before
          · intro same
            have apart := (List.nodup_cons.mp distinct).1
            exact apart (List.mem_map.mpr ⟨other, inside, same.symm⟩)
          · exact fresh other (List.mem_cons_of_mem entry inside) field before)
        (List.nodup_cons.mp distinct).2
        (fun other inside => by
          have := enough other (List.mem_cons_of_mem entry inside)
          simp at this ⊢
          omega)
      show fields none (less + 1) depth
        (('"' :: (entry.name ++ '"' :: ':' :: entry.text) ++
          ',' :: joined ((next :: others).map Entry.chars)) ++ '}' :: rest) revOut seen count = _
      rw [List.cons_append, List.cons_append, List.append_assoc, List.append_assoc,
        List.cons_append, List.cons_append, List.cons_append]
      unfold fields
      simp only [checkLimit_none, ws_cons '"' _ (by decide), stringValue_plain entry.name _ plain,
        Bind.bind, Except.bind, unseen, Bool.false_eq_true, ↓reduceIte, ws_cons ':' _ (by decide),
        require, beq_self_eq_true,
        show value none less depth
          (entry.text ++ ',' :: (joined ((next :: others).map Entry.chars) ++ '}' :: rest)) =
          .ok (entry.parsed, ',' :: (joined ((next :: others).map Entry.chars) ++ '}' :: rest))
          from valued,
        ws_cons ',' _ (by decide)]
      have regroup : (entry.field :: revOut).reverse ++ List.map Entry.field (next :: others) =
          revOut.reverse ++ List.map Entry.field (entry :: next :: others) := by
        rw [List.reverse_cons, List.append_assoc]
        rfl
      rw [regroup] at later
      exact later

private theorem value_entries (entries : List Entry) (depth fuel : Nat) (rest : List Char)
    (shallow : depth ≤ 128) (nonempty : entries ≠ [])
    (names : ∀ entry ∈ entries, ∀ c ∈ entry.name, Plain c)
    (read : ∀ entry ∈ entries, entry.Read (depth + 1))
    (distinct : (entries.map fun entry => String.ofList entry.name).Nodup)
    (enough : ∀ entry ∈ entries, entry.need + entries.length ≤ fuel) :
    value none (fuel + 1) depth ('{' :: (joined (entries.map Entry.chars) ++ '}' :: rest)) =
      .ok (.object (entries.map Entry.field), rest) := by
  have deep : ¬depth > 128 := Nat.not_lt.mpr shallow
  have inner := fields_entries entries (depth + 1) [] .leaf 0 rest fuel nonempty names read
    trivial (fun _ => by simp [KeySet.InSet]) (fun _ _ _ wrong => nomatch wrong) distinct enough
  rw [List.reverse_nil, List.nil_append] at inner
  cases entries with
  | nil => exact absurd rfl nonempty
  | cons entry more =>
    have opened : ∃ tail, joined ((entry :: more).map Entry.chars) ++ '}' :: rest = '"' :: tail := by
      cases more with
      | nil => exact ⟨_, rfl⟩
      | cons next others => exact ⟨_, rfl⟩
    obtain ⟨tail, shape⟩ := opened
    rw [shape] at inner ⊢
    show value none (fuel + 1) depth ('{' :: '"' :: tail) = _
    unfold value
    simp only [deep, ↓reduceIte, ws_cons '{' _ (by decide), ws_cons '"' _ (by decide)]
    exact inner

private def Scalar.entry (name : String) (scalar : Scalar) : Entry :=
  ⟨name.toList, scalar.chars, scalar.value, 1⟩

private theorem Scalar.entry_read (name : String) (scalar : Scalar) (simple : scalar.Simple)
    (depth : Nat) (shallow : depth ≤ 128) : (scalar.entry name).Read depth := by
  intro fuel rest needed delimited
  obtain ⟨less, rfl⟩ : ∃ less, fuel = less + 1 := ⟨fuel - 1, by
    have : 1 ≤ fuel := needed
    omega⟩
  exact value_scalar scalar simple rest delimited less depth shallow

inductive Part where
  | scalar (scalar : Scalar)
  | object (members : List (String × Scalar))

def member (name : String) (text : List Char) : List Char :=
  '"' :: (name.toList ++ '"' :: ':' :: text)

def Part.value : Part → Value
  | .scalar inner => inner.value
  | .object members => .object (members.map fun pair => (pair.1, pair.2.value))

def Part.chars : Part → List Char
  | .scalar inner => inner.chars
  | .object members =>
    '{' :: (joined (members.map fun pair => member pair.1 pair.2.chars) ++ ['}'])

def Part.Simple : Part → Prop
  | .scalar inner => inner.Simple
  | .object members =>
    (∀ pair ∈ members, (∀ c ∈ pair.1.toList, Plain c) ∧ pair.2.Simple) ∧
      (members.map fun pair => pair.1).Nodup

abbrev Request := List (String × Part)

def Request.value (request : Request) : Value :=
  .object (request.map fun pair => (pair.1, pair.2.value))

def Request.chars (request : Request) : List Char :=
  '{' :: (joined (request.map fun pair => member pair.1 pair.2.chars) ++ ['}'])

def Request.Simple (request : Request) : Prop :=
  (∀ pair ∈ request, (∀ c ∈ pair.1.toList, Plain c) ∧ pair.2.Simple) ∧
    (request.map fun pair => pair.1).Nodup

private theorem joined_length (texts : List (List Char)) :
    ∀ text ∈ texts, text.length + texts.length ≤ (joined texts).length + 1 := by
  induction texts with
  | nil => exact fun _ wrong => nomatch wrong
  | cons first more hold =>
    cases more with
    | nil =>
      intro text inside
      cases List.mem_singleton.mp inside
      exact Nat.le_refl _
    | cons next others =>
      have rest := hold
      have second := rest next List.mem_cons_self
      intro text inside
      show text.length + (others.length + 1 + 1) ≤
        (first ++ ',' :: joined (next :: others)).length + 1
      rw [List.length_append, List.length_cons]
      simp only [List.length_cons] at second
      rcases List.mem_cons.mp inside with rfl | later
      · omega
      · have bound := rest text later
        simp only [List.length_cons] at bound
        omega

private theorem names_back {α : Type} (pairs : List (String × α)) :
    (pairs.map fun pair => String.ofList pair.1.toList) = pairs.map fun pair => pair.1 :=
  List.map_congr_left fun _ _ => String.ofList_toList

private def Part.need : Part → Nat
  | .scalar _ => 1
  | .object members => members.length + 2

private def Part.entry (name : String) (part : Part) : Entry :=
  ⟨name.toList, part.chars, part.value, part.need⟩

private theorem Part.need_le (part : Part) : part.need ≤ part.chars.length + 1 := by
  cases part with
  | scalar inner => exact Nat.succ_le_succ (Nat.zero_le _)
  | object members =>
    show members.length + 2 ≤
      ('{' :: (joined (members.map fun pair => member pair.1 pair.2.chars) ++ ['}'])).length + 1
    rw [List.length_cons, List.length_append, List.length_singleton]
    cases members with
    | nil => exact Nat.le_add_left _ _
    | cons pair more =>
      have bound := joined_length (((pair :: more).map fun pair => member pair.1 pair.2.chars))
        (member pair.1 pair.2.chars) List.mem_cons_self
      simp only [List.length_map, List.length_cons] at bound ⊢
      omega

private theorem part_read (name : String) (part : Part) (simple : part.Simple)
    (depth : Nat) (shallow : depth + 1 ≤ 128) : (part.entry name).Read depth := by
  cases part with
  | scalar inner => exact inner.entry_read name simple depth (Nat.le_of_succ_le shallow)
  | object members =>
    obtain ⟨parts, distinct⟩ := simple
    intro fuel rest needed _
    obtain ⟨less, rfl⟩ : ∃ less, fuel = less + 1 := ⟨fuel - 1, by
      have : members.length + 2 ≤ fuel := needed
      omega⟩
    have sized : members.length + 1 ≤ less := by
      have : members.length + 2 ≤ less + 1 := needed
      omega
    show value none (less + 1) depth
      ('{' :: (joined (members.map fun pair => member pair.1 pair.2.chars) ++ ['}']) ++ rest) = _
    rw [List.cons_append, List.append_assoc, List.singleton_append]
    cases members with
    | nil =>
      have deep : ¬depth > 128 := by omega
      show value none (less + 1) depth ('{' :: '}' :: rest) = _
      unfold value
      simp only [deep, ↓reduceIte, ws_cons '{' _ (by decide), ws_cons '}' _ (by decide)]
      rfl
    | cons pair more =>
      have read := value_entries (((pair :: more).map fun pair => pair.2.entry pair.1)) depth less
        rest (Nat.le_of_succ_le shallow) (fun wrong => nomatch wrong)
        (fun entry inside => by
          obtain ⟨found, held, rfl⟩ := List.mem_map.mp inside
          exact (parts found held).1)
        (fun entry inside => by
          obtain ⟨found, held, rfl⟩ := List.mem_map.mp inside
          exact found.2.entry_read found.1 (parts found held).2 (depth + 1) shallow)
        (by
          rw [List.map_map]
          exact (names_back (pair :: more)).symm ▸ distinct)
        (fun entry inside => by
          obtain ⟨found, _, rfl⟩ := List.mem_map.mp inside
          show 1 + ((pair :: more).map fun pair => pair.2.entry pair.1).length ≤ less
          rw [List.length_map]
          omega)
      have fielded : ((pair :: more).map fun pair => pair.2.entry pair.1).map Entry.field =
          (pair :: more).map fun pair => (pair.1, pair.2.value) := by
        rw [List.map_map]
        exact List.map_congr_left fun found _ =>
          Prod.ext (String.ofList_toList (s := found.1)) rfl
      rw [fielded, List.map_map] at read
      exact read

theorem parse_request (request : Request) (simple : request.Simple) :
    parse (String.ofList request.chars) = .ok request.value := by
  obtain ⟨parts, distinct⟩ := simple
  unfold parse
  rw [String.toList_ofList, String.length_ofList]
  cases request with
  | nil =>
    have read : value none (['{', '}'].length + 2) 0 ['{', '}'] = .ok (.object [], []) := by
      show value none (3 + 1) 0 ['{', '}'] = _
      unfold value
      simp only [Nat.not_lt.mpr (Nat.zero_le 128), ↓reduceIte, ws_cons '{' _ (by decide),
        ws_cons '}' _ (by decide)]
      rfl
    show (do
      let (v, rest) ← value none (['{', '}'].length + 2) 0 ['{', '}']
      unless (ws rest).isEmpty do throw "trailing JSON input"
      return v) = _
    rw [read]
    rfl
  | cons pair more =>
    have sized : Request.chars (pair :: more) =
        '{' :: (joined ((pair :: more).map fun pair => member pair.1 pair.2.chars) ++ ['}']) :=
      rfl
    have read := value_entries ((pair :: more).map fun pair => pair.2.entry pair.1) 0
      ((Request.chars (pair :: more)).length + 1) [] (Nat.zero_le _) (fun wrong => nomatch wrong)
      (fun entry inside => by
        obtain ⟨found, held, rfl⟩ := List.mem_map.mp inside
        exact (parts found held).1)
      (fun entry inside => by
        obtain ⟨found, held, rfl⟩ := List.mem_map.mp inside
        exact part_read found.1 found.2 (parts found held).2 1 (by decide))
      (by
        rw [List.map_map]
        exact (names_back (pair :: more)).symm ▸ distinct)
      (fun entry inside => by
        obtain ⟨found, held, rfl⟩ := List.mem_map.mp inside
        have text := joined_length ((pair :: more).map fun pair => member pair.1 pair.2.chars)
          (member found.1 found.2.chars) (List.mem_map.mpr ⟨found, held, rfl⟩)
        have need := found.2.need_le
        show found.2.need + ((pair :: more).map fun pair => pair.2.entry pair.1).length ≤ _
        rw [sized]
        simp only [List.length_map, List.length_cons, List.length_append, member] at text ⊢
        omega)
    have fielded : ((pair :: more).map fun pair => pair.2.entry pair.1).map Entry.field =
        (pair :: more).map fun pair => (pair.1, pair.2.value) := by
      rw [List.map_map]
      exact List.map_congr_left fun found _ =>
        Prod.ext (String.ofList_toList (s := found.1)) rfl
    rw [fielded, List.map_map] at read
    have whole : value none ((Request.chars (pair :: more)).length + 2) 0
        (Request.chars (pair :: more)) = .ok (Request.value (pair :: more), []) := read
    show (do
      let (v, rest) ← value none ((Request.chars (pair :: more)).length + 2) 0
        (Request.chars (pair :: more))
      unless (ws rest).isEmpty do throw "trailing JSON input"
      return v) = _
    rw [whole]
    rfl

private def nullableEntry (name : String) : Option Scalar → Entry
  | some scalar => scalar.entry name
  | none => ⟨name.toList, ['n', 'u', 'l', 'l'], .null, 1⟩

private theorem nullableEntry_read (name : String) (item : Option Scalar)
    (simple : ∀ scalar, item = some scalar → scalar.Simple)
    (depth : Nat) (shallow : depth ≤ 128) : (nullableEntry name item).Read depth := by
  cases item with
  | some scalar => exact scalar.entry_read name (simple scalar rfl) depth shallow
  | none =>
    intro fuel rest needed _
    obtain ⟨less, rfl⟩ : ∃ less, fuel = less + 1 := ⟨fuel - 1, by
      have : 1 ≤ fuel := needed
      omega⟩
    have deep : ¬depth > 128 := Nat.not_lt.mpr shallow
    show value none (less + 1) depth ('n' :: 'u' :: 'l' :: 'l' :: rest) = .ok (.null, rest)
    unfold value
    simp only [deep, ↓reduceIte, ws_cons 'n' _ (by decide)]
    rfl

end Acorn.Json

end

public section

namespace Acorn.Json

def nullableChars (members : List (String × Option Scalar)) : List Char :=
  '{' :: (joined ((members.map fun pair => nullableEntry pair.1 pair.2).map Entry.chars) ++
    ['}', '\n'])

end Acorn.Json

end

@[expose] public section

namespace Acorn.Json

theorem nullableChars_eq (members : List (String × Option Scalar)) :
    nullableChars members =
      '{' :: (joined (members.map fun pair =>
        member pair.1 (match pair.2 with | some s => s.chars | none => ['n', 'u', 'l', 'l'])) ++
        ['}', '\n']) := by
  unfold nullableChars
  congr 1
  congr 1
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun pair _ => ?_
  rcases pair with ⟨k, v⟩
  cases v <;> rfl

def nullableValue (members : List (String × Option Scalar)) : Value :=
  .object (members.map fun pair => (pair.1, match pair.2 with | some s => s.value | none => .null))

theorem parse_nullable_line (members : List (String × Option Scalar))
    (nonempty : members ≠ [])
    (plainNames : ∀ pair ∈ members, ∀ c ∈ pair.1.toList, Plain c)
    (simpleScalars : ∀ pair ∈ members, ∀ scalar, pair.2 = some scalar → scalar.Simple)
    (distinct : (members.map Prod.fst).Nodup) :
    parse (String.ofList (nullableChars members)) = .ok (nullableValue members) := by
  unfold parse
  rw [String.toList_ofList, String.length_ofList]
  have entriesNonempty : (members.map fun pair => nullableEntry pair.1 pair.2) ≠ [] := by
    cases members with
    | nil => exact absurd rfl nonempty
    | cons _ _ => exact List.cons_ne_nil _ _
  have read := value_entries (members.map fun pair => nullableEntry pair.1 pair.2) 0
    ((nullableChars members).length + 1) ['\n'] (Nat.zero_le _) entriesNonempty
    (fun entry inside => by
      obtain ⟨pair, held, rfl⟩ := List.mem_map.mp inside
      rcases pair with ⟨k, v⟩
      cases v <;> exact plainNames _ held)
    (fun entry inside => by
      obtain ⟨pair, held, rfl⟩ := List.mem_map.mp inside
      exact nullableEntry_read pair.1 pair.2 (simpleScalars pair held) 1 (by decide))
    (by
      rw [List.map_map]
      have hstr : (members.map fun pair => String.ofList (nullableEntry pair.1 pair.2).name) =
          members.map Prod.fst := by
        refine List.map_congr_left fun pair _ => ?_
        rcases pair with ⟨k, v⟩
        cases v <;> exact String.ofList_toList
      exact hstr ▸ distinct)
    (fun entry inside => by
      obtain ⟨pair, _, rfl⟩ := List.mem_map.mp inside
      have hneed : (nullableEntry pair.1 pair.2).need = 1 := by
        rcases pair with ⟨_, v⟩
        cases v <;> rfl
      have text := joined_length
        ((members.map fun pair => nullableEntry pair.1 pair.2).map Entry.chars)
        (nullableEntry pair.1 pair.2).chars
        (List.mem_map.mpr ⟨_, inside, rfl⟩)
      rw [hneed, List.length_map]
      unfold nullableChars
      simp only [List.length_cons, List.length_append, List.length_map] at text ⊢
      omega)
  have fielded : (members.map fun pair => nullableEntry pair.1 pair.2).map Entry.field =
      members.map fun pair => (pair.1, match pair.2 with | some s => s.value | none => .null) := by
    rw [List.map_map]
    refine List.map_congr_left fun pair _ => ?_
    rcases pair with ⟨k, v⟩
    cases v <;> exact Prod.ext (String.ofList_toList (s := k)) rfl
  rw [fielded] at read
  have whole : value none ((nullableChars members).length + 2) 0 (nullableChars members) =
      .ok (nullableValue members, ['\n']) := read
  show (do
    let (v, rest) ← value none ((nullableChars members).length + 2) 0 (nullableChars members)
    unless (ws rest).isEmpty do throw "trailing JSON input"
    return v) = _
  rw [whole]
  rfl

namespace Grammar

def Space (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

def Blank (cs : List Char) : Prop :=
  ∀ c ∈ cs, Space c

def HexDigit (c : Char) (d : Nat) : Prop :=
  (d < 10 ∧ c.toNat = 48 + d) ∨ (10 ≤ d ∧ d < 16 ∧ (c.toNat = 87 + d ∨ c.toNat = 55 + d))

def Quad (cs : List Char) (n : Nat) : Prop :=
  ∃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃, cs = [c₀, c₁, c₂, c₃] ∧ HexDigit c₀ d₀ ∧ HexDigit c₁ d₁ ∧
    HexDigit c₂ d₂ ∧ HexDigit c₃ d₃ ∧ n = 4096 * d₀ + 256 * d₁ + 16 * d₂ + d₃

inductive Character : List Char → Char → Prop
  | plain (c : Char) (visible : 32 ≤ c.toNat) (unquoted : c ≠ '"') (unescaped : c ≠ '\\') :
      Character [c] c
  | quote : Character ['\\', '"'] '"'
  | reverseSolidus : Character ['\\', '\\'] '\\'
  | solidus : Character ['\\', '/'] '/'
  | backspace : Character ['\\', 'b'] '\x08'
  | formFeed : Character ['\\', 'f'] '\x0c'
  | lineFeed : Character ['\\', 'n'] '\n'
  | carriageReturn : Character ['\\', 'r'] '\r'
  | tab : Character ['\\', 't'] '\t'
  | unit (digits : List Char) (n : Nat) (c : Char) (spelled : Quad digits n)
      (scalar : n < 0xd800 ∨ 0xdfff < n) (code : c.toNat = n) :
      Character ('\\' :: 'u' :: digits) c
  | pair (high low : List Char) (h l : Nat) (c : Char) (first : Quad high h)
      (second : Quad low l) (leading : 0xd800 ≤ h ∧ h ≤ 0xdbff)
      (trailing : 0xdc00 ≤ l ∧ l ≤ 0xdfff)
      (code : c.toNat = 0x10000 + (h - 0xd800) * 0x400 + (l - 0xdc00)) :
      Character ('\\' :: 'u' :: (high ++ '\\' :: 'u' :: low)) c

inductive Characters : List Char → List Char → Prop
  | nil : Characters [] []
  | cons {cs rest : List Char} {c : Char} {decoded : List Char} (spelled : Character cs c)
      (more : Characters rest decoded) : Characters (cs ++ rest) (c :: decoded)

def Quoted (cs : List Char) (s : String) : Prop :=
  ∃ body decoded, Characters body decoded ∧ cs = '"' :: (body ++ ['"']) ∧
    s = String.ofList decoded

def Digit (c : Char) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

def IntegerPart (cs : List Char) : Prop :=
  cs = ['0'] ∨
    ∃ first more, cs = first :: more ∧ Digit first ∧ first ≠ '0' ∧ ∀ c ∈ more, Digit c

def FractionPart (cs : List Char) : Prop :=
  ∃ digits, cs = '.' :: digits ∧ digits ≠ [] ∧ ∀ c ∈ digits, Digit c

def ExponentPart (cs : List Char) : Prop :=
  ∃ mark sign digits, (mark = 'e' ∨ mark = 'E') ∧ (sign = [] ∨ sign = ['-'] ∨ sign = ['+']) ∧
    digits ≠ [] ∧ (∀ c ∈ digits, Digit c) ∧ cs = mark :: (sign ++ digits)

def Number (cs : List Char) : Prop :=
  ∃ minus int frac exp, (minus = [] ∨ minus = ['-']) ∧ IntegerPart int ∧
    (frac = [] ∨ FractionPart frac) ∧ (exp = [] ∨ ExponentPart exp) ∧
    cs = minus ++ int ++ frac ++ exp

mutual

inductive Value : Nat → List Char → Json.Value → Prop
  | null {depth : Nat} (within : depth ≤ 128) : Value depth ['n', 'u', 'l', 'l'] .null
  | truth {depth : Nat} (within : depth ≤ 128) : Value depth ['t', 'r', 'u', 'e'] (.bool true)
  | falsity {depth : Nat} (within : depth ≤ 128) :
      Value depth ['f', 'a', 'l', 's', 'e'] (.bool false)
  | number {depth : Nat} {cs : List Char} (within : depth ≤ 128) (spelled : Number cs) :
      Value depth cs (.number (String.ofList cs))
  | string {depth : Nat} {cs : List Char} {s : String} (within : depth ≤ 128)
      (quoted : Quoted cs s) : Value depth cs (.string s)
  | emptyArray {depth : Nat} {inside : List Char} (within : depth ≤ 128) (blank : Blank inside) :
      Value depth ('[' :: (inside ++ [']'])) (.array [])
  | array {depth : Nat} {inside : List Char} {values : List Json.Value} (within : depth ≤ 128)
      (items : Elements (depth + 1) inside values) :
      Value depth ('[' :: (inside ++ [']'])) (.array values)
  | emptyObject {depth : Nat} {inside : List Char} (within : depth ≤ 128) (blank : Blank inside) :
      Value depth ('{' :: (inside ++ ['}'])) (.object [])
  | object {depth : Nat} {inside : List Char} {fields : List (String × Json.Value)}
      (within : depth ≤ 128) (members : Members (depth + 1) inside fields)
      (distinct : (fields.map Prod.fst).Nodup) :
      Value depth ('{' :: (inside ++ ['}'])) (.object fields)

inductive Elements : Nat → List Char → List Json.Value → Prop
  | last {depth : Nat} {before cs after : List Char} {v : Json.Value} (leading : Blank before)
      (item : Value depth cs v) (trailing : Blank after) :
      Elements depth (before ++ cs ++ after) [v]
  | cons {depth : Nat} {before cs after more : List Char} {v : Json.Value}
      {values : List Json.Value} (leading : Blank before) (item : Value depth cs v)
      (trailing : Blank after) (rest : Elements depth more values) :
      Elements depth (before ++ cs ++ after ++ ',' :: more) (v :: values)

inductive Members : Nat → List Char → List (String × Json.Value) → Prop
  | last {depth : Nat} {before name between colon cs after : List Char} {key : String}
      {v : Json.Value} (leading : Blank before) (named : Quoted name key) (spaced : Blank between)
      (separated : Blank colon) (item : Value depth cs v) (trailing : Blank after) :
      Members depth (before ++ name ++ between ++ ':' :: (colon ++ cs ++ after)) [(key, v)]
  | cons {depth : Nat} {before name between colon cs after more : List Char} {key : String}
      {v : Json.Value} {fields : List (String × Json.Value)} (leading : Blank before)
      (named : Quoted name key) (spaced : Blank between) (separated : Blank colon)
      (item : Value depth cs v) (trailing : Blank after) (rest : Members depth more fields) :
      Members depth
        (before ++ name ++ between ++ ':' :: (colon ++ cs ++ after) ++ ',' :: more)
        ((key, v) :: fields)

end

def Text (cs : List Char) (v : Json.Value) : Prop :=
  ∃ before body after, Blank before ∧ Value 0 body v ∧ Blank after ∧
    cs = before ++ body ++ after

end Grammar

private theorem Grammar.minus_iff (cs : List Char) :
    (cs = [] ∨ cs = ['-']) ↔ ∃ negative : Bool, (if negative then ['-'] else []) = cs := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨negative, rfl⟩
    cases negative
    · exact .inl rfl
    · exact .inr rfl

private theorem Grammar.integerPart_iff (cs : List Char) :
    Grammar.IntegerPart cs ↔
      (cs = ['0'] ∨ (cs ≠ [] ∧ (∀ c ∈ cs, Numeral.Digit c) ∧ cs.head? ≠ some '0')) := by
  constructor
  · rintro (zero | ⟨first, more, rfl, digit, nonzero, digits⟩)
    · exact .inl zero
    · refine .inr ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · intro c inside
        rcases List.mem_cons.mp inside with same | later
        · subst same
          exact digit
        · exact digits c later
      · intro same
        rw [List.head?_cons, Option.some.injEq] at same
        exact nonzero same
  · rintro (zero | ⟨nonempty, digits, head⟩)
    · exact .inl zero
    · cases cs with
      | nil => exact absurd rfl nonempty
      | cons first more =>
        refine .inr ⟨first, more, rfl, digits first List.mem_cons_self, ?_, ?_⟩
        · intro same
          subst same
          exact head rfl
        · intro c inside
          exact digits c (List.mem_cons_of_mem _ inside)

private theorem Grammar.fractionPart_iff (cs : List Char) :
    (cs = [] ∨ Grammar.FractionPart cs) ↔ ∃ fraction : Option (List Char),
      (∀ digits, fraction = some digits → digits ≠ [] ∧ ∀ c ∈ digits, Numeral.Digit c) ∧
        Numeral.fractionChars fraction = cs := by
  constructor
  · rintro (rfl | ⟨digits, rfl, nonempty, all⟩)
    · exact ⟨none, fun _ absent => (nomatch absent), rfl⟩
    · refine ⟨some digits, fun _ same => ?_, rfl⟩
      cases same
      exact ⟨nonempty, all⟩
  · rintro ⟨_ | digits, formed, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨digits, rfl, formed digits rfl⟩

private theorem Grammar.exponentPart_iff (cs : List Char) :
    (cs = [] ∨ Grammar.ExponentPart cs) ↔ ∃ exponent : Option Exponent,
      (∀ e, exponent = some e → e.digits ≠ [] ∧ ∀ c ∈ e.digits, Numeral.Digit c) ∧
        Numeral.exponentChars exponent = cs := by
  constructor
  · rintro (rfl | ⟨mark, sign, digits, marks, signs, nonempty, all, rfl⟩)
    · exact ⟨none, fun _ absent => (nomatch absent), rfl⟩
    · obtain ⟨upper, rfl⟩ : ∃ upper : Bool, (if upper then 'E' else 'e') = mark := by
        rcases marks with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      obtain ⟨signed, rfl⟩ : ∃ s, Exponent.signChars s = sign := by
        rcases signs with rfl | rfl | rfl
        · exact ⟨none, rfl⟩
        · exact ⟨some true, rfl⟩
        · exact ⟨some false, rfl⟩
      refine ⟨some ⟨upper, signed, digits⟩, fun _ same => ?_, rfl⟩
      cases same
      exact ⟨nonempty, all⟩
  · rintro ⟨_ | ⟨upper, signed, digits⟩, formed, rfl⟩
    · exact .inl rfl
    · obtain ⟨nonempty, all⟩ := formed _ rfl
      refine .inr ⟨if upper then 'E' else 'e', Exponent.signChars signed, digits, ?_, ?_,
        nonempty, all, rfl⟩
      · cases upper
        · exact .inl rfl
        · exact .inr rfl
      · cases signed with
        | none => exact .inl rfl
        | some negative =>
          cases negative
          · exact .inr (.inr rfl)
          · exact .inr (.inl rfl)

theorem Grammar.number_iff (cs : List Char) :
    Grammar.Number cs ↔ ∃ numeral : Numeral, numeral.Formed ∧ numeral.chars = cs := by
  constructor
  · rintro ⟨minus, int, frac, exp, signed, whole, fraction, exponent, rfl⟩
    obtain ⟨negative, rfl⟩ := (Grammar.minus_iff minus).mp signed
    obtain ⟨point, pointed, rfl⟩ := (Grammar.fractionPart_iff frac).mp fraction
    obtain ⟨power, powered, rfl⟩ := (Grammar.exponentPart_iff exp).mp exponent
    exact ⟨⟨negative, int, point, power⟩,
      ⟨(Grammar.integerPart_iff int).mp whole, pointed, powered⟩, rfl⟩
  · rintro ⟨⟨negative, whole, point, power⟩, ⟨integer, pointed, powered⟩, rfl⟩
    exact ⟨if negative then ['-'] else [], whole, Numeral.fractionChars point,
      Numeral.exponentChars power, (Grammar.minus_iff _).mpr ⟨negative, rfl⟩,
      (Grammar.integerPart_iff whole).mpr integer,
      (Grammar.fractionPart_iff _).mpr ⟨point, pointed, rfl⟩,
      (Grammar.exponentPart_iff _).mpr ⟨power, powered, rfl⟩, rfl⟩

private theorem ws_blank (cs : List Char) :
    ∃ before, Grammar.Blank before ∧ cs = before ++ ws cs := by
  refine ⟨cs.takeWhile fun c => c == ' ' || c == '\r' || c == '\n' || c == '\t', ?_,
    (List.takeWhile_append_dropWhile ..).symm⟩
  intro c inside
  have spaced := List.all_eq_true.mp List.all_takeWhile c inside
  simp only [Bool.or_eq_true, beq_iff_eq] at spaced
  rcases spaced with ((same | same) | same) | same <;> subst same <;> unfold Grammar.Space <;>
    simp

private theorem Grammar.Blank.append {first second : List Char} (one : Grammar.Blank first)
    (other : Grammar.Blank second) : Grammar.Blank (first ++ second) := by
  intro c inside
  rcases List.mem_append.mp inside with early | late
  · exact one c early
  · exact other c late

private theorem require_ok {c : Char} {cs rest : List Char} (read : require c cs = .ok rest) :
    cs = c :: rest := by
  cases cs with
  | nil => exact nomatch read
  | cons head tail =>
    by_cases same : head = c
    · subst same
      simp only [require, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at read
      rw [read]
    · simp only [require, beq_iff_eq, same, ↓reduceIte] at read
      exact nomatch read

private theorem toNat_ofNat_scalar {n : Nat} (scalar : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left scalar]
  rfl

private theorem quad_digit (c : Char)
    (below : (if c.isDigit = true then c.toNat - 48
      else if (decide ('a' ≤ c) && decide (c ≤ 'f')) = true then c.toNat - 87
      else if (decide ('A' ≤ c) && decide (c ≤ 'F')) = true then c.toNat - 55 else 16) < 16) :
    Grammar.HexDigit c (if c.isDigit = true then c.toNat - 48
      else if (decide ('a' ≤ c) && decide (c ≤ 'f')) = true then c.toNat - 87
      else if (decide ('A' ≤ c) && decide (c ≤ 'F')) = true then c.toNat - 55 else 16) := by
  unfold Grammar.HexDigit
  split at below
  · rename_i digit
    rw [ite_eq_left digit]
    have range := (Numeral.digit_iff c).mp digit
    unfold Numeral.Digit at range
    left
    omega
  · rename_i digit
    rw [ite_eq_right digit]
    split at below
    · rename_i lower
      rw [ite_eq_left lower]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def] at lower
      have low : 97 ≤ c.toNat := lower.1
      have high : c.toNat ≤ 102 := lower.2
      right
      omega
    · rename_i lower
      rw [ite_eq_right lower]
      split at below
      · rename_i upper
        rw [ite_eq_left upper]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def] at upper
        have low : 65 ≤ c.toNat := upper.1
        have high : c.toNat ≤ 70 := upper.2
        right
        omega
      · exact absurd below (Nat.lt_irrefl 16)

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (read : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => exact nomatch read
  | ok a => exact ⟨a, rfl, read⟩

private theorem quad_steps
    (body : Nat → List Char × Nat → Except String (ForInStep (List Char × Nat)))
    (step : ∀ i cs n r, body i (cs, n) = .ok r →
      ∃ c tail d, cs = c :: tail ∧ Grammar.HexDigit c d ∧ r = .yield (tail, n * 16 + d))
    {cs rest : List Char} {m : Nat}
    (read : (do
      let s ← forIn (List.range' 0 4 1) (cs, 0) body
      pure (s.2, s.1) : Except String (Nat × List Char)) = .ok (m, rest)) :
    ∃ digits, Grammar.Quad digits m ∧ cs = digits ++ rest := by
  simp only [List.range', List.forIn_cons, List.forIn_nil] at read
  obtain ⟨s, looped, returned⟩ := except_bind_ok read
  obtain ⟨r0, h0, k0⟩ := except_bind_ok looped
  obtain ⟨c0, t0, d0, rfl, x0, rfl⟩ := step _ _ _ _ h0
  obtain ⟨r1, h1, k1⟩ := except_bind_ok k0
  obtain ⟨c1, t1, d1, rfl, x1, rfl⟩ := step _ _ _ _ h1
  obtain ⟨r2, h2, k2⟩ := except_bind_ok k1
  obtain ⟨c2, t2, d2, rfl, x2, rfl⟩ := step _ _ _ _ h2
  obtain ⟨r3, h3, k3⟩ := except_bind_ok k2
  obtain ⟨c3, t3, d3, rfl, x3, rfl⟩ := step _ _ _ _ h3
  have last : (t3, (((0 * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3) = s := Except.ok.inj k3
  subst last
  have both : ((((0 * 16 + d0) * 16 + d1) * 16 + d2) * 16 + d3, t3) = (m, rest) :=
    Except.ok.inj returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  exact ⟨[c0, c1, c2, c3], ⟨c0, c1, c2, c3, d0, d1, d2, d3, rfl, x0, x1, x2, x3, by omega⟩, rfl⟩

private theorem quad_ok {cs rest : List Char} {n : Nat} (read : quad cs = .ok (n, rest)) :
    ∃ digits, Grammar.Quad digits n ∧ cs = digits ++ rest := by
  simp only [quad, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at read
  refine quad_steps _ ?_ read
  intro i cs n r stepped
  cases cs with
  | nil => exact nomatch stepped
  | cons c tail =>
    simp only at stepped
    have digit := quad_digit c
    generalize (if c.isDigit = true then c.toNat - 48
      else if (decide ('a' ≤ c) && decide (c ≤ 'f')) = true then c.toNat - 87
      else if (decide ('A' ≤ c) && decide (c ≤ 'F')) = true then c.toNat - 55 else 16) = d
      at stepped digit
    split at stepped
    · rename_i below
      exact ⟨c, tail, d, rfl, digit below, (Except.ok.inj stepped).symm⟩
    · exact nomatch stepped

private theorem Grammar.Quad.small {cs : List Char} {n : Nat} (spelled : Grammar.Quad cs n) :
    n < 0x10000 := by
  obtain ⟨_, _, _, _, d₀, d₁, d₂, d₃, -, x₀, x₁, x₂, x₃, rfl⟩ := spelled
  have b₀ : d₀ < 16 := by unfold Grammar.HexDigit at x₀; omega
  have b₁ : d₁ < 16 := by unfold Grammar.HexDigit at x₁; omega
  have b₂ : d₂ < 16 := by unfold Grammar.HexDigit at x₂; omega
  have b₃ : d₃ < 16 := by unfold Grammar.HexDigit at x₃; omega
  omega

private theorem unicode_ok {cs rest : List Char} {c : Char} (read : unicode cs = .ok (c, rest)) :
    ∃ escape, Grammar.Character ('\\' :: 'u' :: escape) c ∧ cs = escape ++ rest := by
  unfold unicode at read
  obtain ⟨⟨first, after⟩, quaded, continued⟩ := except_bind_ok read
  obtain ⟨high, spelled, rfl⟩ := quad_ok quaded
  have small := spelled.small
  simp only at continued
  split at continued
  · rename_i leading
    simp only [Bool.and_eq_true, decide_eq_true_eq] at leading
    obtain ⟨marked, more, afterMark⟩ := except_bind_ok continued
    obtain ⟨slashed, backslash, letter⟩ := except_bind_ok more
    have slash := require_ok backslash
    have u := require_ok letter
    subst slash u
    obtain ⟨⟨second, tail⟩, lowQuad, closing⟩ := except_bind_ok afterMark
    obtain ⟨low, lowSpelled, rfl⟩ := quad_ok lowQuad
    have lowSmall := lowSpelled.small
    simp only at closing
    split at closing
    · rename_i trailing
      simp only [Bool.and_eq_true, decide_eq_true_eq] at trailing
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj closing)
      subst same
      refine ⟨high ++ '\\' :: 'u' :: low,
        .pair high low first second _ spelled lowSpelled leading trailing ?_, by simp⟩
      rw [toNat_ofNat_scalar (by omega)]
      omega
    · exact nomatch closing
  · rename_i leading
    simp only [Bool.and_eq_true, decide_eq_true_eq] at leading
    split at continued
    · exact nomatch continued
    · rename_i lone
      simp only [Bool.and_eq_true, decide_eq_true_eq] at lone
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj continued)
      subst same
      refine ⟨high, .unit high first _ spelled (by omega) ?_, rfl⟩
      exact toNat_ofNat_scalar (by omega)

private theorem push_ofList (out : String) (c : Char) (rest : List Char) :
    out.push c ++ String.ofList rest = out ++ String.ofList (c :: rest) := by
  rw [String.push_eq_append, String.ofList_cons, String.append_assoc]

private theorem body_cons {escape r rest body decoded : List Char} {d : Char} {out s : String}
    (spelled : Grammar.Character escape d) (chars : Grammar.Characters body decoded)
    (same : r = body ++ '"' :: rest) (value : s = out.push d ++ String.ofList decoded) :
    ∃ body decoded, Grammar.Characters body decoded ∧ escape ++ r = body ++ '"' :: rest ∧
      s = out ++ String.ofList decoded :=
  ⟨escape ++ body, d :: decoded, .cons spelled chars, by rw [same, List.append_assoc],
    by rw [value, push_ofList]⟩

private theorem stringBody_ok (fuel : Nat) {cs rest : List Char} {out s : String}
    (read : stringBody fuel cs out = .ok (s, rest)) :
    ∃ body decoded, Grammar.Characters body decoded ∧ cs = body ++ '"' :: rest ∧
      s = out ++ String.ofList decoded := by
  induction fuel generalizing cs out with
  | zero => exact nomatch read
  | succ fuel hold =>
    unfold stringBody at read
    split at read
    · exact nomatch read
    · obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
      exact ⟨[], [], .nil, rfl, by rw [same, String.ofList_nil, String.append_empty]⟩
    · simp only at read
      split at read
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons .quote chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons .reverseSolidus chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons .solidus chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons (d := Char.ofNat 8) .backspace chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons (d := Char.ofNat 12) .formFeed chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons .lineFeed chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons .carriageReturn chars same value
      · obtain ⟨body, decoded, chars, same, value⟩ := hold read
        exact body_cons .tab chars same value
      · obtain ⟨⟨d, after⟩, escaped, next⟩ := except_bind_ok read
        obtain ⟨tail, spelled, rfl⟩ := unicode_ok escaped
        obtain ⟨body, decoded, chars, same, value⟩ := hold next
        exact body_cons spelled chars same value
      · exact nomatch read
    · exact nomatch read
    · rename_i c tail unquoted escapes ends
      split at read
      · exact nomatch read
      · rename_i visible
        obtain ⟨body, decoded, chars, same, value⟩ := hold read
        have unescaped : c ≠ '\\' := by
          intro solidus
          cases tail with
          | nil => exact ends solidus rfl
          | cons next more => exact escapes next more solidus rfl
        exact body_cons (escape := [c]) (.plain c (by omega) unquoted unescaped) chars same value

private theorem stringValue_ok {cs rest : List Char} {s : String}
    (read : stringValue cs = .ok (s, rest)) :
    ∃ spelled, Grammar.Quoted spelled s ∧ cs = spelled ++ rest := by
  unfold stringValue at read
  obtain ⟨after, opened, body⟩ := except_bind_ok read
  have quoted := require_ok opened
  subst quoted
  obtain ⟨chars, decoded, spelled, rfl, rfl⟩ := stringBody_ok _ body
  exact ⟨'"' :: (chars ++ ['"']), ⟨chars, decoded, spelled, rfl, by rw [String.empty_append]⟩,
    by simp⟩

private theorem number_ok {cs rest : List Char} {v : Value} (read : number cs = .ok (v, rest)) :
    ∃ numeral : Numeral, numeral.Formed ∧ v = .number (String.ofList numeral.chars) ∧
      cs = numeral.chars ++ rest := by
  unfold number at read
  split at read
  · rename_i numeral after scanned
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
    obtain ⟨formed, parts⟩ := Numeral.scan_formed scanned
    exact ⟨numeral, formed, same.symm, parts⟩
  · exact nomatch read

private theorem Grammar.Members.blank {depth : Nat} {space body : List Char}
    {fields : List (String × Json.Value)} (blank : Grammar.Blank space)
    (members : Grammar.Members depth body fields) :
    Grammar.Members depth (space ++ body) fields := by
  cases members with
  | last leading named spaced separated item trailing =>
    have joined := Grammar.Members.last (blank.append leading) named spaced separated item
      trailing
    simpa only [List.append_assoc, List.cons_append] using joined
  | cons leading named spaced separated item trailing rest =>
    have joined := Grammar.Members.cons (blank.append leading) named spaced separated item
      trailing rest
    simpa only [List.append_assoc, List.cons_append] using joined

private theorem Grammar.Elements.blank {depth : Nat} {space body : List Char}
    {values : List Json.Value} (blank : Grammar.Blank space)
    (elements : Grammar.Elements depth body values) :
    Grammar.Elements depth (space ++ body) values := by
  cases elements with
  | last leading item trailing =>
    have joined := Grammar.Elements.last (blank.append leading) item trailing
    simpa only [List.append_assoc] using joined
  | cons leading item trailing rest =>
    have joined := Grammar.Elements.cons (blank.append leading) item trailing rest
    simpa only [List.append_assoc, List.cons_append] using joined

private def WithinOpt (limit : Option Nat) (v : Value) : Prop :=
  match limit with
  | none => True
  | some cap => Value.WithinItems cap v

private theorem WithinOpt.emptyObject (limit : Option Nat) : WithinOpt limit (.object []) := by
  cases limit with
  | none => trivial
  | some cap => exact .object (Nat.zero_le cap) (fun _ h => nomatch h)

private theorem WithinOpt.emptyArray (limit : Option Nat) : WithinOpt limit (.array []) := by
  cases limit with
  | none => trivial
  | some cap => exact .array (Nat.zero_le cap) (fun _ h => nomatch h)

private theorem nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    obtain ⟨notIn, restNd⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih restNd, by simp, fun a ha b hb eq => ?_⟩
    rw [List.mem_singleton.mp hb] at eq
    exact notIn (eq ▸ List.mem_reverse.mp ha)

private theorem read_sound (limit : Option Nat) (fuel : Nat) :
    (∀ depth input v rest, value limit fuel depth input = .ok (v, rest) →
      ∃ before cs, Grammar.Blank before ∧ Grammar.Value depth cs v ∧ WithinOpt limit v ∧
        input = before ++ cs ++ rest) ∧
    (∀ depth cs revOut seen count v rest,
      fields limit fuel depth cs revOut seen count = .ok (v, rest) →
      seen.Ordered → (∀ k, seen.InSet k ↔ k ∈ revOut.map Prod.fst) →
      (revOut.map Prod.fst).Nodup → count = revOut.length →
      (∀ pair ∈ revOut, WithinOpt limit pair.2) →
      ∃ body more, Grammar.Members depth body more ∧
        ((revOut.reverse ++ more).map Prod.fst).Nodup ∧
        v = .object (revOut.reverse ++ more) ∧ WithinOpt limit v ∧ cs = body ++ '}' :: rest) ∧
    (∀ depth cs revOut count v rest,
      elements limit fuel depth cs revOut count = .ok (v, rest) →
      count = revOut.length → (∀ item ∈ revOut, WithinOpt limit item) →
      ∃ body more, Grammar.Elements depth body more ∧ v = .array (revOut.reverse ++ more) ∧
        WithinOpt limit v ∧ cs = body ++ ']' :: rest) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ read
      unfold value at read
      exact nomatch read
    · intro _ _ _ _ _ _ _ read _ _ _ _ _
      unfold fields at read
      exact nomatch read
    · intro _ _ _ _ _ _ read _ _
      unfold elements at read
      exact nomatch read
  | succ fuel hold =>
    obtain ⟨valued, fielded, listed⟩ := hold
    refine ⟨fun depth input v rest read => ?_,
      fun depth cs revOut seen count v rest read ord matches' distinct hcount revWithin => ?_,
      fun depth cs revOut count v rest read hcount revWithin => ?_⟩
    · unfold value at read
      simp only at read
      split at read
      · exact nomatch read
      · rename_i shallow
        have within : depth ≤ 128 := Nat.not_lt.mp shallow
        obtain ⟨before, blank, shape⟩ := ws_blank input
        generalize ws input = cs at read shape
        subst shape
        split at read
        · obtain ⟨⟨s, after⟩, quoting, returned⟩ := except_bind_ok read
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj returned)
          subst same
          obtain ⟨spelled, quoted, written⟩ := stringValue_ok quoting
          exact ⟨before, spelled, blank, .string within quoted,
            by cases limit with | none => trivial | some _ => exact .string _,
            by rw [written, List.append_assoc]⟩
        · rename_i opened
          obtain ⟨inside, insideBlank, insideShape⟩ := ws_blank opened
          generalize ws opened = cs at read insideShape
          subst insideShape
          split at read
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
            exact ⟨before, '{' :: (inside ++ ['}']), blank, .emptyObject within insideBlank,
              WithinOpt.emptyObject limit, by simp⟩
          · obtain ⟨body, more, members, distinct, rfl, bounded, rfl⟩ :=
              fielded _ _ _ _ _ _ _ read trivial (fun _ => by simp [KeySet.InSet])
                List.nodup_nil rfl (fun _ h => nomatch h)
            exact ⟨before, '{' :: ((inside ++ body) ++ ['}']), blank,
              .object within (members.blank insideBlank) (by simpa using distinct),
              by simpa using bounded, by simp⟩
        · rename_i opened
          obtain ⟨inside, insideBlank, insideShape⟩ := ws_blank opened
          generalize ws opened = cs at read insideShape
          subst insideShape
          split at read
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
            exact ⟨before, '[' :: (inside ++ [']']), blank, .emptyArray within insideBlank,
              WithinOpt.emptyArray limit, by simp⟩
          · obtain ⟨body, more, items, rfl, bounded, rfl⟩ :=
              listed _ _ _ _ _ _ read rfl (fun _ h => nomatch h)
            exact ⟨before, '[' :: ((inside ++ body) ++ [']']), blank,
              .array within (items.blank insideBlank), by simpa using bounded, by simp⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
          exact ⟨before, _, blank, .null within,
            by cases limit with | none => trivial | some _ => exact .null, by simp⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
          exact ⟨before, _, blank, .truth within,
            by cases limit with | none => trivial | some _ => exact .bool true, by simp⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj read)
          exact ⟨before, _, blank, .falsity within,
            by cases limit with | none => trivial | some _ => exact .bool false, by simp⟩
        · split at read
          · obtain ⟨numeral, formed, rfl, written⟩ := number_ok read
            exact ⟨before, numeral.chars, blank,
              .number within ((Grammar.number_iff _).mpr ⟨numeral, formed, rfl⟩),
              by cases limit with | none => trivial | some _ => exact .number _,
              by rw [written, List.append_assoc]⟩
          · exact nomatch read
        · exact nomatch read
    · unfold fields at read
      obtain ⟨_, limOk, read'⟩ := except_bind_ok read
      have under := checkLimit_ok limOk
      obtain ⟨before, blank, shape⟩ := ws_blank cs
      generalize ws cs = opened at read' shape
      subst shape
      obtain ⟨⟨key, named⟩, naming, continued⟩ := except_bind_ok read'
      obtain ⟨name, quoted, rfl⟩ := stringValue_ok naming
      simp only at continued
      split at continued
      · exact nomatch continued
      · rename_i repeated
        have fresh : key ∉ revOut.map Prod.fst := fun inside =>
          repeated ((KeySet.contains_iff seen ord key).mpr ((matches' key).mpr inside))
        obtain ⟨afterColon, colon, valuing⟩ := except_bind_ok continued
        obtain ⟨between, betweenBlank, betweenShape⟩ := ws_blank named
        generalize ws named = marked at colon betweenShape
        subst betweenShape
        have colonShape := require_ok colon
        subst colonShape
        obtain ⟨⟨item, afterItem⟩, itemRead, closing⟩ := except_bind_ok valuing
        obtain ⟨colonBlank, itemText, colonBlankIs, itemIs, itemWithin, rfl⟩ :=
          valued _ _ _ _ itemRead
        have nodupExt : (((key, item) :: revOut).map Prod.fst).Nodup := by
          rw [List.map_cons]
          exact List.nodup_cons.mpr ⟨fresh, distinct⟩
        have withinExt : ∀ pair ∈ (key, item) :: revOut, WithinOpt limit pair.2 := by
          intro pair inside
          rcases List.mem_cons.mp inside with rfl | tail
          · exact itemWithin
          · exact revWithin pair tail
        simp only at closing
        obtain ⟨after, afterBlank, afterShape⟩ := ws_blank afterItem
        generalize ws afterItem = ending at closing afterShape
        subst afterShape
        split at closing
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj closing)
          have nodupRev : ((revOut.reverse ++ [(key, item)]).map Prod.fst).Nodup := by
            rw [← List.reverse_cons, List.map_reverse]
            exact nodup_reverse nodupExt
          have withinObj : WithinOpt limit (.object ((key, item) :: revOut).reverse) := by
            cases limit with
            | none => trivial
            | some cap =>
              refine .object ?_ (fun pair inside => ?_)
              · have lt := under cap rfl
                rw [List.length_reverse, List.length_cons]
                omega
              · rw [List.mem_reverse] at inside
                exact withinExt pair inside
          exact ⟨before ++ name ++ between ++ ':' :: (colonBlank ++ itemText ++ after),
            [(key, item)], .last blank quoted betweenBlank colonBlankIs itemIs afterBlank,
            nodupRev, by rw [List.reverse_cons], withinObj, by simp⟩
        · obtain ⟨body, more, members, nodup, rfl, bounded, rfl⟩ :=
            fielded _ _ _ _ _ _ _ closing (KeySet.insert_ordered seen key ord)
              (fun k => by
                rw [KeySet.insert_mem, matches', List.map_cons, List.mem_cons])
              nodupExt (by simp [hcount]) withinExt
          have assocRev : ((key, item) :: revOut).reverse ++ more =
              revOut.reverse ++ (key, item) :: more := by
            rw [List.reverse_cons, List.append_assoc]
            rfl
          rw [assocRev] at nodup bounded ⊢
          exact ⟨before ++ name ++ between ++ ':' :: (colonBlank ++ itemText ++ after) ++
              ',' :: body, (key, item) :: more,
            .cons blank quoted betweenBlank colonBlankIs itemIs afterBlank members,
            nodup, rfl, bounded, by simp⟩
        · exact nomatch closing
    · unfold elements at read
      obtain ⟨_, limOk, read'⟩ := except_bind_ok read
      have under := checkLimit_ok limOk
      obtain ⟨⟨item, afterItem⟩, itemRead, closing⟩ := except_bind_ok read'
      obtain ⟨before, itemText, blank, itemIs, itemWithin, rfl⟩ := valued _ _ _ _ itemRead
      have withinExt : ∀ entry ∈ item :: revOut, WithinOpt limit entry := by
        intro entry inside
        rcases List.mem_cons.mp inside with rfl | tail
        · exact itemWithin
        · exact revWithin entry tail
      simp only at closing
      obtain ⟨after, afterBlank, afterShape⟩ := ws_blank afterItem
      generalize ws afterItem = ending at closing afterShape
      subst afterShape
      split at closing
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj closing)
        have withinArr : WithinOpt limit (.array (item :: revOut).reverse) := by
          cases limit with
          | none => trivial
          | some cap =>
            refine .array ?_ (fun entry inside => ?_)
            · have lt := under cap rfl
              rw [List.length_reverse, List.length_cons]
              omega
            · rw [List.mem_reverse] at inside
              exact withinExt entry inside
        exact ⟨before ++ itemText ++ after, [item], .last blank itemIs afterBlank,
          by rw [List.reverse_cons], withinArr, by simp⟩
      · obtain ⟨body, more, items, rfl, bounded, rfl⟩ :=
          listed _ _ _ _ _ _ closing (by simp [hcount]) withinExt
        have assocRev : (item :: revOut).reverse ++ more = revOut.reverse ++ item :: more := by
          rw [List.reverse_cons, List.append_assoc]
          rfl
        rw [assocRev] at bounded ⊢
        exact ⟨before ++ itemText ++ after ++ ',' :: body, item :: more,
          .cons blank itemIs afterBlank items, rfl, bounded, by simp⟩
      · exact nomatch closing

theorem parse_sound (text : String) (v : Value) (parsed : parse text = .ok v) :
    Grammar.Text text.toList v := by
  unfold parse at parsed
  obtain ⟨⟨found, rest⟩, read, finished⟩ := except_bind_ok parsed
  obtain ⟨before, body, blank, item, _, shape⟩ := (read_sound none _).1 _ _ _ _ read
  obtain ⟨after, afterBlank, afterShape⟩ := ws_blank rest
  simp only at finished
  split at finished
  · rename_i ended
    have same : found = v := Except.ok.inj finished
    subst same
    rw [List.isEmpty_iff] at ended
    rw [ended, List.append_nil] at afterShape
    exact ⟨before, body, after, blank, item, afterBlank, by rw [shape, afterShape]⟩
  · exact nomatch finished

theorem parseBounded_sound (cap : Nat) (text : String) (v : Value)
    (parsed : parseBounded cap text = .ok v) :
    Grammar.Text text.toList v ∧ Value.WithinItems cap v := by
  unfold parseBounded at parsed
  obtain ⟨⟨found, rest⟩, read, finished⟩ := except_bind_ok parsed
  obtain ⟨before, body, blank, item, bounded, shape⟩ := (read_sound (some cap) _).1 _ _ _ _ read
  obtain ⟨after, afterBlank, afterShape⟩ := ws_blank rest
  simp only at finished
  split at finished
  · rename_i ended
    have same : found = v := Except.ok.inj finished
    subst same
    rw [List.isEmpty_iff] at ended
    rw [ended, List.append_nil] at afterShape
    exact ⟨⟨before, body, after, blank, item, afterBlank,
      by rw [shape, afterShape]⟩, bounded⟩
  · exact nomatch finished

private theorem fields_shape (limit : Option Nat) (fuel : Nat) :
    ∀ depth cs revOut seen count v rest,
      fields limit fuel depth cs revOut seen count = .ok (v, rest) →
      ∃ more, more ≠ [] ∧ v = .object (revOut.reverse ++ more) := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ _ read => by unfold fields at read; exact nomatch read
  | succ fuel ih =>
    intro depth cs revOut seen count v rest read
    unfold fields at read
    obtain ⟨_, _, read'⟩ := except_bind_ok read
    obtain ⟨⟨key, named⟩, _, continued⟩ := except_bind_ok read'
    simp only at continued
    split at continued
    · exact nomatch continued
    · obtain ⟨_, _, valuing⟩ := except_bind_ok continued
      obtain ⟨⟨item, afterItem⟩, _, closing⟩ := except_bind_ok valuing
      simp only at closing
      split at closing
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj closing)
        exact ⟨[(key, item)], List.cons_ne_nil _ _, by rw [List.reverse_cons]⟩
      · obtain ⟨more, _, rfl⟩ := ih _ _ _ _ _ _ _ closing
        exact ⟨(key, item) :: more, List.cons_ne_nil _ _, by
          rw [List.reverse_cons, List.append_assoc]; rfl⟩
      · exact nomatch closing

private theorem elements_shape (limit : Option Nat) (fuel : Nat) :
    ∀ depth cs revOut count v rest,
      elements limit fuel depth cs revOut count = .ok (v, rest) →
      ∃ more, more ≠ [] ∧ v = .array (revOut.reverse ++ more) := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ read => by unfold elements at read; exact nomatch read
  | succ fuel ih =>
    intro depth cs revOut count v rest read
    unfold elements at read
    obtain ⟨_, _, read'⟩ := except_bind_ok read
    obtain ⟨⟨item, afterItem⟩, _, closing⟩ := except_bind_ok read'
    simp only at closing
    split at closing
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj closing)
      exact ⟨[item], List.cons_ne_nil _ _, by rw [List.reverse_cons]⟩
    · obtain ⟨more, _, rfl⟩ := ih _ _ _ _ _ _ closing
      exact ⟨item :: more, List.cons_ne_nil _ _, by
        rw [List.reverse_cons, List.append_assoc]; rfl⟩
    · exact nomatch closing

private theorem value_some_implies_none (cap : Nat) (fuel : Nat) :
    (∀ depth input v rest, value (some cap) fuel depth input = .ok (v, rest) →
      value none fuel depth input = .ok (v, rest)) ∧
    (∀ depth cs revOut seen count v rest,
      fields (some cap) fuel depth cs revOut seen count = .ok (v, rest) →
      fields none fuel depth cs revOut seen count = .ok (v, rest)) ∧
    (∀ depth cs revOut count v rest,
      elements (some cap) fuel depth cs revOut count = .ok (v, rest) →
      elements none fuel depth cs revOut count = .ok (v, rest)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ read
      unfold value at read
      exact nomatch read
    · intro _ _ _ _ _ _ _ read
      unfold fields at read
      exact nomatch read
    · intro _ _ _ _ _ _ read
      unfold elements at read
      exact nomatch read
  | succ fuel ih =>
    obtain ⟨ihv, ihf, ihe⟩ := ih
    refine ⟨fun depth input v rest read => ?_, fun depth cs revOut seen count v rest read => ?_,
      fun depth cs revOut count v rest read => ?_⟩
    · unfold value at read ⊢
      simp only at read ⊢
      split at read
      · exact nomatch read
      · rename_i shallow
        rw [ite_eq_right shallow]
        generalize ws input = cs at read ⊢
        split at read
        · exact read
        · rename_i opened
          split at read
          · exact read
          · exact ihf _ _ _ _ _ _ _ read
        · rename_i opened
          split at read
          · exact read
          · exact ihe _ _ _ _ _ _ read
        · exact read
        · exact read
        · exact read
        · exact read
        · exact nomatch read
    · unfold fields at read ⊢
      obtain ⟨_, _, read'⟩ := except_bind_ok read
      obtain ⟨⟨key, named⟩, naming, continued⟩ := except_bind_ok read'
      simp only [checkLimit_none, naming, Bind.bind, Except.bind] at continued ⊢
      split at continued
      · exact nomatch continued
      · rename_i repeated
        rw [ite_eq_right repeated]
        obtain ⟨afterColon, colon, valuing⟩ := except_bind_ok continued
        simp only [colon] at valuing ⊢
        obtain ⟨⟨item, afterItem⟩, itemRead, closing⟩ := except_bind_ok valuing
        have itemNone := ihv _ _ _ _ itemRead
        simp only [itemNone] at closing ⊢
        split at closing
        · exact closing
        · exact ihf _ _ _ _ _ _ _ closing
        · exact nomatch closing
    · unfold elements at read ⊢
      obtain ⟨_, _, read'⟩ := except_bind_ok read
      obtain ⟨⟨item, afterItem⟩, itemRead, closing⟩ := except_bind_ok read'
      have itemNone := ihv _ _ _ _ itemRead
      simp only [checkLimit_none, itemNone, Bind.bind, Except.bind] at closing ⊢
      split at closing
      · exact closing
      · exact ihe _ _ _ _ _ _ closing
      · exact nomatch closing

private theorem value_none_implies_some (cap : Nat) (fuel : Nat) :
    (∀ depth input v rest, value none fuel depth input = .ok (v, rest) →
      Value.WithinItems cap v → value (some cap) fuel depth input = .ok (v, rest)) ∧
    (∀ depth cs revOut seen count v rest,
      fields none fuel depth cs revOut seen count = .ok (v, rest) →
      count = revOut.length → Value.WithinItems cap v →
      fields (some cap) fuel depth cs revOut seen count = .ok (v, rest)) ∧
    (∀ depth cs revOut count v rest,
      elements none fuel depth cs revOut count = .ok (v, rest) →
      count = revOut.length → Value.WithinItems cap v →
      elements (some cap) fuel depth cs revOut count = .ok (v, rest)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ read _
      unfold value at read
      exact nomatch read
    · intro _ _ _ _ _ _ _ read _ _
      unfold fields at read
      exact nomatch read
    · intro _ _ _ _ _ _ read _ _
      unfold elements at read
      exact nomatch read
  | succ fuel ih =>
    obtain ⟨ihv, ihf, ihe⟩ := ih
    refine ⟨fun depth input v rest read bounded => ?_,
      fun depth cs revOut seen count v rest read hcount bounded => ?_,
      fun depth cs revOut count v rest read hcount bounded => ?_⟩
    · unfold value at read ⊢
      simp only at read ⊢
      split at read
      · exact nomatch read
      · rename_i shallow
        rw [ite_eq_right shallow]
        generalize ws input = cs at read ⊢
        split at read
        · exact read
        · rename_i opened
          split at read
          · exact read
          · exact ihf _ _ _ _ _ _ _ read rfl bounded
        · rename_i opened
          split at read
          · exact read
          · exact ihe _ _ _ _ _ _ read rfl bounded
        · exact read
        · exact read
        · exact read
        · exact read
        · exact nomatch read
    · unfold fields at read ⊢
      obtain ⟨_, _, read'⟩ := except_bind_ok read
      obtain ⟨⟨key, named⟩, naming, continued⟩ := except_bind_ok read'
      simp only at continued
      split at continued
      · exact nomatch continued
      · rename_i repeated
        obtain ⟨afterColon, colon, valuing⟩ := except_bind_ok continued
        obtain ⟨⟨item, afterItem⟩, itemRead, closing⟩ := except_bind_ok valuing
        simp only at closing
        cases hws : ws afterItem with
        | nil =>
          rw [hws] at closing
          exact nomatch closing
        | cons ch tail =>
          cases ch with
          | mk val valid =>
            by_cases isClose : Char.mk val valid = '}'
            · rw [isClose] at hws
              rw [hws] at closing
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj closing)
              cases bounded with
              | object hb hitems =>
                have hlen : revOut.length + 1 ≤ cap := by
                  rw [List.length_reverse, List.length_cons] at hb
                  exact hb
                have limOk : checkLimit (some cap) count "object" = .ok () :=
                  checkLimit_some_of_lt (by omega)
                have itemBounded : Value.WithinItems cap item :=
                  hitems (key, item) (List.mem_reverse.mpr List.mem_cons_self)
                have itemSome := ihv _ _ _ _ itemRead itemBounded
                simp only [limOk, naming, repeated, Bool.false_eq_true, ↓reduceIte, colon,
                  itemSome, Bind.bind, Except.bind, hws, pure, Except.pure]
            · by_cases isComma : Char.mk val valid = ','
              · rw [isComma] at hws
                rw [hws] at closing
                obtain ⟨more, _, rfl⟩ := fields_shape none fuel _ _ _ _ _ _ _ closing
                cases bounded with
                | object hb hitems =>
                  have hlen : revOut.length + 1 + more.length ≤ cap := by
                    rw [List.length_append, List.length_reverse, List.length_cons] at hb
                    exact hb
                  have limOk : checkLimit (some cap) count "object" = .ok () :=
                    checkLimit_some_of_lt (by omega)
                  have itemBounded : Value.WithinItems cap item :=
                    hitems (key, item)
                      (List.mem_append_left more (List.mem_reverse.mpr List.mem_cons_self))
                  have itemSome := ihv _ _ _ _ itemRead itemBounded
                  have nextSome := ihf _ _ _ _ _ _ _ closing (by simp [hcount])
                    (.object hb hitems)
                  simp only [limOk, naming, repeated, Bool.false_eq_true, ↓reduceIte, colon,
                    itemSome, Bind.bind, Except.bind, hws]
                  exact nextSome
              · rw [hws] at closing
                split at closing
                · rename_i heq
                  exact absurd (List.cons.inj heq).1 isClose
                · rename_i heq
                  exact absurd (List.cons.inj heq).1 isComma
                · exact nomatch closing
    · unfold elements at read ⊢
      obtain ⟨_, _, read'⟩ := except_bind_ok read
      obtain ⟨⟨item, afterItem⟩, itemRead, closing⟩ := except_bind_ok read'
      simp only at closing
      cases hws : ws afterItem with
      | nil =>
        rw [hws] at closing
        exact nomatch closing
      | cons ch tail =>
        by_cases isClose : ch = ']'
        · subst isClose
          rw [hws] at closing
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj closing)
          cases bounded with
          | array hb hitems =>
            have hlen : revOut.length + 1 ≤ cap := by
              rw [List.length_reverse, List.length_cons] at hb
              exact hb
            have limOk : checkLimit (some cap) count "array" = .ok () :=
              checkLimit_some_of_lt (by omega)
            have itemBounded : Value.WithinItems cap item :=
              hitems item (List.mem_reverse.mpr List.mem_cons_self)
            have itemSome := ihv _ _ _ _ itemRead itemBounded
            simp only [limOk, itemSome, Bind.bind, Except.bind, hws, pure, Except.pure]
        · by_cases isComma : ch = ','
          · subst isComma
            rw [hws] at closing
            obtain ⟨more, _, rfl⟩ := elements_shape none fuel _ _ _ _ _ _ closing
            cases bounded with
            | array hb hitems =>
              have hlen : revOut.length + 1 + more.length ≤ cap := by
                rw [List.length_append, List.length_reverse, List.length_cons] at hb
                exact hb
              have limOk : checkLimit (some cap) count "array" = .ok () :=
                checkLimit_some_of_lt (by omega)
              have itemBounded : Value.WithinItems cap item :=
                hitems item
                  (List.mem_append_left more (List.mem_reverse.mpr List.mem_cons_self))
              have itemSome := ihv _ _ _ _ itemRead itemBounded
              have nextSome := ihe _ _ _ _ _ _ closing (by simp [hcount]) (.array hb hitems)
              simp only [limOk, itemSome, Bind.bind, Except.bind, hws]
              exact nextSome
          · rw [hws] at closing
            split at closing
            · rename_i heq
              exact absurd (List.cons.inj heq).1 isClose
            · rename_i heq
              exact absurd (List.cons.inj heq).1 isComma
            · exact nomatch closing

theorem parseBounded_eq_parse (cap : Nat) (text : String) (v : Value)
    (parsed : parseBounded cap text = .ok v) : parse text = .ok v := by
  unfold parseBounded at parsed
  obtain ⟨⟨found, rest⟩, read, finished⟩ := except_bind_ok parsed
  have readNone := (value_some_implies_none cap _).1 _ _ _ _ read
  unfold parse
  simp only [readNone, Bind.bind, Except.bind]
  exact finished

theorem parseBounded_of_parse (cap : Nat) (text : String) (v : Value)
    (parsed : parse text = .ok v) (bounded : Value.WithinItems cap v) :
    parseBounded cap text = .ok v := by
  unfold parse at parsed
  obtain ⟨⟨found, rest⟩, read, finished⟩ := except_bind_ok parsed
  simp only at finished
  split at finished
  · rename_i ended
    have same : found = v := Except.ok.inj finished
    subst same
    have readSome := (value_none_implies_some cap _).1 _ _ _ _ read bounded
    unfold parseBounded
    simp only [readSome, ended, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  · exact nomatch finished

theorem parseBounded_ok_iff (cap : Nat) (text : String) (v : Value) :
    parseBounded cap text = .ok v ↔ parse text = .ok v ∧ Value.WithinItems cap v :=
  ⟨fun h => ⟨parseBounded_eq_parse cap text v h, (parseBounded_sound cap text v h).2⟩,
    fun ⟨h, b⟩ => parseBounded_of_parse cap text v h b⟩

theorem parseBounded_refuses_exceeding (cap : Nat) (text : String) (v : Value)
    (parsed : parse text = .ok v) (exceeds : ¬Value.WithinItems cap v) :
    (parseBounded cap text).isOk = false := by
  cases h : parseBounded cap text with
  | error _ => rfl
  | ok w =>
    have ⟨sameParse, bounded⟩ := (parseBounded_ok_iff cap text w).mp h
    rw [parsed] at sameParse
    cases Except.ok.inj sameParse
    exact False.elim (exceeds bounded)

def Numeral.figure : Fin 10 → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'

theorem Numeral.figure_digit :
    ∀ digit : Fin 10, Numeral.Digit (Numeral.figure digit) ∧
      (Numeral.figure digit).toNat - 48 = digit.val := by
  show ∀ digit : Fin 10, (48 ≤ (Numeral.figure digit).toNat ∧
    (Numeral.figure digit).toNat ≤ 57) ∧ (Numeral.figure digit).toNat - 48 = digit.val
  decide

private theorem Numeral.figure_zero :
    ∀ digit : Fin 10, Numeral.figure digit = '0' → digit.val = 0 := by
  decide

def Numeral.digits (natural : Nat) : List Char :=
  if small : natural < 10 then [Numeral.figure ⟨natural, small⟩]
  else Numeral.digits (natural / 10) ++
    [Numeral.figure ⟨natural % 10, Nat.mod_lt natural (by decide)⟩]
termination_by natural
decreasing_by omega

def Numeral.natural (natural : Nat) : Numeral :=
  ⟨false, Numeral.digits natural, none, none⟩

private theorem Numeral.digits_shape (natural : Nat) :
    (∀ c ∈ Numeral.digits natural, Numeral.Digit c) ∧ Numeral.digits natural ≠ [] ∧
      ((Numeral.digits natural).head? = some '0' → natural = 0) := by
  induction natural using Nat.strongRecOn with
  | ind natural hold =>
    unfold Numeral.digits
    split
    · rename_i small
      refine ⟨fun c inside => ?_, fun wrong => (nomatch wrong), fun first => ?_⟩
      · rw [List.mem_singleton.mp inside]
        exact (Numeral.figure_digit ⟨natural, small⟩).1
      · exact Numeral.figure_zero ⟨natural, small⟩ (Option.some.inj first)
    · rename_i large
      obtain ⟨all, nonempty, leading⟩ := hold (natural / 10) (by omega)
      refine ⟨fun c inside => ?_, fun wrong => ?_, fun first => ?_⟩
      · rcases List.mem_append.mp inside with before | last
        · exact all c before
        · rw [List.mem_singleton.mp last]
          exact (Numeral.figure_digit _).1
      · exact nonempty (List.append_eq_nil_iff.mp wrong).1
      · cases shape : Numeral.digits (natural / 10) with
        | nil => exact absurd shape nonempty
        | cons head tail =>
          rw [shape] at first leading
          have zero := leading first
          omega

theorem Numeral.natural_formed (natural : Nat) : (Numeral.natural natural).Formed := by
  obtain ⟨all, nonempty, leading⟩ := Numeral.digits_shape natural
  refine ⟨?_, fun _ wrong => (nomatch wrong), fun _ wrong => (nomatch wrong)⟩
  by_cases zero : natural = 0
  · subst zero
    exact .inl (by
      show Numeral.digits 0 = ['0']
      unfold Numeral.digits
      rfl)
  · exact .inr ⟨nonempty, all, fun first => zero (leading first)⟩

abbrev Decoder := StateT (List (String × Value)) (Except String)

def take (key : String) : Decoder Value := do
  let fields ← get
  let some pair := fields.find? (fun p => p.1 == key) | throw s!"missing field {key}"
  set (fields.filter fun p => p.1 != key)
  return pair.2

def text (key : String) : Decoder String := do (← take key).text

def texts (key : String) : Decoder (List String) := do
  (← (← take key).list).mapM (fun v => v.text)

def version (expected : Nat) : Decoder Unit := do
  unless (← (← take "schema_version").natural) == expected do throw "unsupported schema_version"

def decode {α : Type} (v : Value) (body : Decoder α) : Except String α := do
  let (result, rest) ← body.run (← v.fields)
  unless rest.isEmpty do throw s!"unknown fields: {rest.map Prod.fst}"
  return result

end Acorn.Json
