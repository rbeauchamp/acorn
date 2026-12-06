module

public import AcornVerif.Intent.Postcondition

@[expose] public section

namespace AcornVerif.Intent.BigClass.BlindReading

open LeanIntent WorldInterface Postcondition

def perceives (w : Trial) (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat) : w.Obs × Rat :=
  ((w.member i).observe (w.stateAt A i t), (w.member i).reward (w.stateAt A i t))

def GoalUnmetThrough (w : Trial) (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat) : Prop :=
  ∀ s : Nat, s ≤ t → (w.member i).goal (w.stateAt A i s) = false

def Feasible (w : Trial) : Prop :=
  ∀ i : w.Index, ∃ acts : List w.Act,
    acts.length < w.length ∧
    (w.member i).goal (List.foldl (w.member i).step (w.member i).start acts) = true

def Concealed (w : Trial) : Prop :=
  ∀ (i j : w.Index) (A : Agent w.Obs w.Act) (t : Nat),
    GoalUnmetThrough w A i t →
    GoalUnmetThrough w A j t →
    perceives w A i t = perceives w A j t

def SmallShare (den : Nat) (w : Trial) : Prop :=
  0 < w.counted.length ∧
    ∃ k : Nat, den * k ≤ w.counted.length ∧
      ∀ A : Agent w.Obs w.Act, KeepsNothing A → ∀ n : Nat, w.solvedCount A n ≤ k

def SmallShare10 (w : Trial) : Prop :=
  SmallShare 10 w

def SuccessShows (w : Trial) : Prop :=
  ∃ read : w.Obs × Rat → Bool,
    ∀ (i : w.Index) (A : Agent w.Obs w.Act) (t : Nat),
      read (perceives w A i t) = (w.member i).goal (w.stateAt A i t)

def RecurringAttempts (w : Trial) : Prop :=
  ∀ (i : w.Index) (A : Agent w.Obs w.Act) (n : Nat),
    w.stateAt A i (w.length * n) = (w.member i).start

def bigClass10Blind : IntentRecord Trial :=
  { shape := Shape.value Trial,
    dom := [],
    props :=
      [ { name := "feasible", holds := Feasible },
        { name := "concealed", holds := Concealed },
        { name := "small share without experience (1/10)", holds := SmallShare10 },
        { name := "success shows", holds := SuccessShows },
        { name := "recurring attempts", holds := RecurringAttempts } ],
    vocab :=
      [ { name := "Feasible", Arg := Trial, holds := Feasible },
        { name := "Concealed", Arg := Trial, holds := Concealed },
        { name := "SmallShare10", Arg := Trial, holds := SmallShare10 },
        { name := "SuccessShows", Arg := Trial, holds := SuccessShows },
        { name := "RecurringAttempts", Arg := Trial, holds := RecurringAttempts },
        { name := "GoalUnmetThrough",
          Arg := Σ w : Trial, Agent w.Obs w.Act × (w.Index × Nat),
          holds := fun p => GoalUnmetThrough p.1 p.2.1 p.2.2.1 p.2.2.2 },
        { name := "KeepsNothing",
          Arg := Σ w : Trial, Agent w.Obs w.Act,
          holds := fun p => KeepsNothing p.2 } ] }

end AcornVerif.Intent.BigClass.BlindReading
