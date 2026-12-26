/-!
# Chapter 7 · Values and their models: the Lean part

A borrow as a pair of functions and as a relation over two values, and a till with its
abstraction function.
-/

namespace Ch07

/-! ## A borrow, twice -/

-- ANCHOR: back
/-- The larger number, and how to give it back. -/
def largerMut (x y : Nat) : Nat × (Nat → Nat × Nat) :=
  if x < y then (y, fun new => (x, new)) else (x, fun new => (new, y))

def differ (x y : Nat) : Bool :=
  let (lent, back) := largerMut x y
  let (x, y) := back (lent + 1)
  x != y

theorem differ_true (x y : Nat) : differ x y = true := by
  grind [differ, largerMut]
-- ANCHOR_END: back

-- ANCHOR: relation
/-- What one reference is about: the value now, and the value when the borrow ends. -/
structure Borrow where
  old : Nat
  new : Nat

/-- The contract of `larger_mut`, as Rattle's `specs.LendsLarger` states it. -/
def LendsLarger (x y lent : Borrow) : Prop :=
  (x.old < y.old ∧ lent.old = y.old ∧ y.new = lent.new ∧ x.new = x.old) ∨
  (y.old ≤ x.old ∧ lent.old = x.old ∧ x.new = lent.new ∧ y.new = y.old)

theorem differ_by_contract (x y lent : Borrow) (contract : LendsLarger x y lent)
    (written : lent.new = lent.old + 1) : x.new ≠ y.new := by
  grind [LendsLarger]
-- ANCHOR_END: relation

-- ANCHOR: agree
/-- The function and the relation say the same. -/
theorem same_borrow (x y lent : Borrow) :
    LendsLarger x y lent ↔
      lent.old = (largerMut x.old y.old).1 ∧
      (x.new, y.new) = (largerMut x.old y.old).2 lent.new := by
  grind [LendsLarger, largerMut]
-- ANCHOR_END: agree

-- ANCHOR: no_future
/-- Nobody can write a value that is one more than itself. -/
theorem no_such_future (place : Borrow) : place.new ≠ place.new + 1 := by
  omega
-- ANCHOR_END: no_future

/-! ## A till and its amount -/

-- ANCHOR: till
structure Till where
  cents : Nat
  euros : Nat

/-- The abstraction function: which amount these coins stand for. -/
def Till.amount (till : Till) : Nat := till.cents + 100 * till.euros

def Till.putEuro (till : Till) : Till := { till with euros := till.euros + 1 }

/-- Takes a hundred cents out and puts a euro in. -/
def Till.change (till : Till) : Till :=
  if till.cents < 100 then till
  else { cents := till.cents - 100, euros := till.euros + 1 }

theorem putEuro_amount (till : Till) : till.putEuro.amount = till.amount + 100 := by
  grind [Till.putEuro, Till.amount]

theorem change_amount (till : Till) : till.change.amount = till.amount := by
  grind [Till.change, Till.amount]
-- ANCHOR_END: till

-- ANCHOR: seen
/-- Without the abstraction function, the difference can be stated. -/
theorem change_is_seen : ∃ till : Till, till.change ≠ till :=
  ⟨⟨100, 0⟩, by simp [Till.change]⟩

/-- No function of the amount gives the number of euro coins. -/
theorem euros_not_in_amount :
    ¬ ∃ f : Nat → Nat, ∀ till : Till, till.euros = f till.amount := by
  intro ⟨f, always⟩
  have all_cents : 0 = f 100 := always ⟨100, 0⟩
  have one_euro : 1 = f 100 := always ⟨0, 1⟩
  omega
-- ANCHOR_END: seen

end Ch07
