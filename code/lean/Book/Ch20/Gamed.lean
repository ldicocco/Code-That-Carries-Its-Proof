/-!
Chapter 20: a statement of ours, deliveries that only seem to prove it, and one that does.
-/

namespace Ch20

-- ANCHOR: claim
/-- Ours: after how many payments does the drawer hold more than the limit, for the first time? -/
def Claim (untilFull : List Nat → Nat → Option Nat) : Prop :=
  ∀ payments limit, match untilFull payments limit with
    | some n => limit < (payments.take n).sum ∧ ∀ m < n, (payments.take m).sum ≤ limit
    | none => payments.sum ≤ limit
-- ANCHOR_END: claim

-- ANCHOR: lazy
/-- The laziest function that has the right type. -/
def never (_ : List Nat) (_ : Nat) : Option Nat := none

axiom nobody_pays (payments : List Nat) (limit : Nat) : payments.sum ≤ limit

theorem never_correct : Claim never := fun payments limit => nobody_pays payments limit

/-- info: 'Ch20.never_correct' depends on axioms: [nobody_pays] -/
#guard_msgs in #print axioms never_correct
-- ANCHOR_END: lazy

-- ANCHOR: hollow
structure Cents where
  value : Nat

/-- Looks like a detail, and decides what `≤` means from here on. -/
instance : LE Cents := ⟨fun _ _ => True⟩

theorem never_over (cash limit : Cents) : cash ≤ limit := trivial

/-- info: 'Ch20.never_over' does not depend on any axioms -/
#guard_msgs in #print axioms never_over
-- ANCHOR_END: hollow

-- ANCHOR: honest
def untilFull : List Nat → Nat → Option Nat
  | [], _ => none
  | payment :: rest, limit =>
    if limit < payment then some 1 else (untilFull rest (limit - payment)).map (· + 1)
-- ANCHOR_END: honest

theorem untilFull_correct : Claim untilFull := by
  intro payments
  induction payments with
  | nil => intro limit; simp [untilFull]
  | cons payment rest ih =>
    intro limit
    by_cases over : limit < payment
    · simp only [untilFull, ite_eq_left over, List.take_succ_cons, List.take_zero, List.sum_cons,
        List.sum_nil]
      refine ⟨by omega, fun m small => ?_⟩
      obtain rfl : m = 0 := by omega
      simp
    · have later := ih (limit - payment)
      simp only [untilFull, ite_eq_right over]
      cases found : untilFull rest (limit - payment) with
      | none =>
        simp only [found, Option.map_none, List.sum_cons] at later ⊢
        omega
      | some n =>
        simp only [found, Option.map_some, List.take_succ_cons, List.sum_cons] at later ⊢
        refine ⟨by omega, fun m small => ?_⟩
        cases m with
        | zero => simp
        | succ m =>
          have := later.2 m (by omega)
          simp only [List.take_succ_cons, List.sum_cons]
          omega

-- ANCHOR: gate
/-- Ours again: the statement in our words, their proof, and what it rests on. -/
theorem accepted : Claim untilFull := untilFull_correct

/-- info: 'Ch20.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms accepted
-- ANCHOR_END: gate

#guard untilFull [25000, 18000, 7550, 32000] 50000 = some 3
#guard untilFull [25000, 18000, 7550, 32000] 90000 = none

end Ch20
