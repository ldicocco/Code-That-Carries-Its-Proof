import Book.Ch12.Separation

/-!
# Chapter 12 · Programs, walked through

Every proof goes through its program from the front, one step for each statement.
-/

namespace Ch12

open Program

-- ANCHOR: two
/-- `*p = 1; *q = 2; *p` -/
def writeBoth (p q : Nat) : Program :=
  store p 1 (store q 2 (load p done))

def result (program : Program) (memory : Memory) : Option Nat :=
  (program.run memory).map (·.1)

example : result (writeBoth 5 6) (fun _ => some 0) = some 1 := by decide
example : result (writeBoth 5 5) (fun _ => some 0) = some 2 := by decide
-- ANCHOR_END: two

-- ANCHOR: separately
theorem writeBoth_gives_one (p q a b : Nat) :
    Triple (points whole p a ∗ points whole q b) (writeBoth p q)
      fun result => (points whole p 1 ∗ points whole q 2) ∗ fact (result = 1) := by
  apply storing                             -- *p = 1
  apply trading comm                        -- q to the front
  apply storing                             -- *q = 2
  apply trading comm                        -- p to the front
  apply loading                             -- *p
  exact returning (add_fact rfl)
-- ANCHOR_END: separately

-- ANCHOR: byte
/-- `*start = 7; *start` -/
def byte (start : Nat) : Program :=
  store start 7 (load start done)

theorem byte_gives_seven (start old : Nat) :
    Triple (points whole start old) (byte start)
      fun result => points whole start 7 ∗ fact (result = 7) := by
  apply trading (add_fact trivial)          -- something to stand beside it: nothing
  apply storing
  apply loading
  exact returning (mono itself fun _ here => ⟨rfl, here.2⟩)
-- ANCHOR_END: byte

-- ANCHOR: read
/-- `*p + *q`, which only reads. -/
def readBoth (p q : Nat) : Program :=
  load p fun a => load q fun b => done (a + b)

theorem readBoth_adds (p q a b : Nat) :
    Triple (points 1 p a ∗ points 1 q b) (readBoth p q)
      fun result => (points 1 q b ∗ points 1 p a) ∗ fact (result = a + b) := by
  apply loading
  apply trading comm
  apply loading
  exact returning (add_fact rfl)

/-- Twice the same place: one quarter for each pointer. -/
theorem readBoth_same (p a : Nat) :
    Triple (points 2 p a) (readBoth p p)
      fun result => (points 1 p a ∗ points 1 p a) ∗ fact (result = a + a) :=
  trading (split_share 1 1 p a (by decide) (by decide) (by decide)) (readBoth_adds p p a a)
-- ANCHOR_END: read

-- ANCHOR: run_of
/-- I own a run of places, and together they hold this list. -/
def run_of (start : Nat) : List Nat → Assertion
  | [] => fact True
  | value :: rest => points whole start value ∗ run_of (start + 1) rest
-- ANCHOR_END: run_of

-- ANCHOR: lend
/-- All of the run except one place. -/
def all_but (index start : Nat) (values : List Nat) : Assertion :=
  match index, values with
  | _, [] => fact True
  | 0, _ :: rest => run_of (start + 1) rest
  | index + 1, value :: rest => points whole start value ∗ all_but index (start + 1) rest

theorem lend : ∀ (index start : Nat) (values : List Nat) (inside : index < values.length),
    run_of start values
      ⊢ₛ points whole (start + index) values[index] ∗ all_but index start values
-- ANCHOR_END: lend
  | 0, start, value :: rest, _ => itself
  | index + 1, start, value :: rest, inside => by
    have ih := lend index (start + 1) rest (Nat.lt_of_succ_lt_succ inside)
    rw [show start + (index + 1) = start + 1 + index by omega]
    intro mine own
    exact assoc _ (mono comm itself _ (assoc' _ (mono itself ih _ own)))

-- ANCHOR: give_back
theorem give_back (new : Nat) : ∀ (index start : Nat) (values : List Nat),
    index < values.length →
    points whole (start + index) new ∗ all_but index start values
      ⊢ₛ run_of start (values.set index new)
-- ANCHOR_END: give_back
  | 0, start, value :: rest, _ => itself
  | index + 1, start, value :: rest, inside => by
    have ih := give_back new index (start + 1) rest (Nat.lt_of_succ_lt_succ inside)
    rw [show start + (index + 1) = start + 1 + index by omega]
    intro mine own
    exact mono itself ih _ (assoc _ (mono comm itself _ (assoc' _ own)))

-- ANCHOR: set_at
/-- `unsafe { *start.add(index) = new }` -/
def setAt (start index new : Nat) : Program :=
  store (start + index) new (done 0)

theorem setAt_sets (start index new : Nat) (values : List Nat)
    (inside : index < values.length) :
    Triple (run_of start values) (setAt start index new)
      fun _ => run_of start (values.set index new) := by
  apply trading (lend index start values inside)
  apply storing
  exact returning (give_back new index start values inside)
-- ANCHOR_END: set_at

-- ANCHOR: beside
/-- Somebody else's places are not touched, whatever they are. -/
theorem others_unchanged (start elsewhere index new : Nat) (values theirs : List Nat)
    (inside : index < values.length) :
    Triple (run_of start values ∗ run_of elsewhere theirs) (setAt start index new)
      fun _ => run_of start (values.set index new) ∗ run_of elsewhere theirs :=
  frame _ (setAt_sets start index new values inside)
-- ANCHOR_END: beside

-- ANCHOR: sum
/-- A loop: add up `count` places from `start` on. -/
def sumFrom (start : Nat) : (count total : Nat) → Program
  | 0, total => done total
  | count + 1, total => load start fun value => sumFrom (start + 1) count (total + value)

theorem sumFrom_sums : ∀ (values : List Nat) (start total : Nat),
    Triple (run_of start values) (sumFrom start values.length total)
      fun result => run_of start values ∗ fact (result = total + values.sum)
  | [], start, total => returning (add_fact (by simp))
  | value :: rest, start, total => by
    apply loading
    apply trading comm
    have ih := sumFrom_sums rest (start + 1) (total + value)
    intro mine others memory own beside describes
    have ⟨result, after, mine', ran, own', rest_is⟩ :=
      frame (points whole start value) ih mine others memory own beside describes
    refine ⟨result, after, mine', ran, ?_, rest_is⟩
    simp only [List.sum_cons, ← Nat.add_assoc]
    exact assoc' _ (comm _ own')
-- ANCHOR_END: sum

/-- info: 'Ch12.setAt_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setAt_sets

end Ch12
