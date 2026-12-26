/-!
# Chapter 19 · Six ways to say too little

Every theorem of this file is true, and Lean accepts it. None of them says what its name
says.
-/

namespace Ch19

-- ANCHOR: vacuous
structure Bill where
  total : Nat
  paid : Nat

def Bill.IsOpen (bill : Bill) : Prop := bill.paid < bill.total

/-- There is something to give back. -/
def Bill.IsRefundable (bill : Bill) : Prop := bill.IsOpen ∧ bill.total < bill.paid

def refund (_ : Bill) : Nat := 1000000

theorem refund_is_exact (bill : Bill) (allowed : bill.IsRefundable) :
    refund bill = bill.paid - bill.total := by
  simp only [Bill.IsRefundable, Bill.IsOpen] at allowed
  omega
-- ANCHOR_END: vacuous

-- ANCHOR: satisfiable
/-- The question that finds it: can anybody meet the precondition? -/
theorem nobody_may_call (bill : Bill) : ¬ bill.IsRefundable := by
  simp only [Bill.IsRefundable, Bill.IsOpen]
  omega
-- ANCHOR_END: satisfiable

-- ANCHOR: half
/-- Cheapest first. -/
def Ordered : List Nat → Prop
  | a :: b :: rest => a ≤ b ∧ Ordered (b :: rest)
  | _ => True

def sortPrices (_ : List Nat) : List Nat := []

theorem sortPrices_sorts (prices : List Nat) : Ordered (sortPrices prices) :=
  trivial
-- ANCHOR_END: half

-- ANCHOR: captured
/-- The most that one guest may owe, in cents. -/
def limit : Nat := 50000

/-- warning: Variable name `limit` is not explicitly referenced. -/
#guard_msgs (substring := true) in
def IsTheLimit : Option Nat → Prop
  | some limit => True
  | none => False

theorem seven_is_the_limit : IsTheLimit (some 7) := trivial
-- ANCHOR_END: captured

-- ANCHOR: arithmetic
def change (total paid : Nat) : Nat := paid - total

theorem change_is_exact (total paid : Nat) : change total paid = paid - total := rfl

/-- info: 0 -/
#guard_msgs in
#eval change 5000 20      -- a bill of 50 euros, paid with 20 cents

example : ¬ ∀ total paid, total + change total paid = paid := by
  intro claim
  exact absurd (claim 1 0) (by decide)

example (n : Nat) : n / 0 = 0 := Nat.div_zero n
-- ANCHOR_END: arithmetic

-- ANCHOR: blind
structure Receipt where
  guests : List String
  total : Nat

/-- What a receipt stands for. -/
def Receipt.model (receipt : Receipt) : Nat := receipt.total

def reprint (receipt : Receipt) : Receipt := { receipt with guests := [] }

theorem reprint_changes_nothing (receipt : Receipt) :
    (reprint receipt).model = receipt.model := rfl
-- ANCHOR_END: blind

-- ANCHOR: forever
/-- A program that needs an unknown number of steps: `none` as long as it is running. -/
def Program (α : Type) := Nat → Option α

/-- If it returns, then with a result like this. -/
def Partly {α : Type} (program : Program α) (good : α → Prop) : Prop :=
  ∀ steps result, program steps = some result → good result

def spin : Program Nat := fun _ => none

theorem spin_finds_the_answer (question : Nat → Prop) : Partly spin question := by
  intro steps result returned
  contradiction
-- ANCHOR_END: forever

end Ch19
