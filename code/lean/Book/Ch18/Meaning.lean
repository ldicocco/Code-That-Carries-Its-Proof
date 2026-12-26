/-!
# Chapter 18 · What "correct" means for a compiler

Programs as the runs that they allow, refinement, and a clock that may not stand still.
-/

namespace Ch18

-- ANCHOR: seen
inductive Ending
  | returned | panicked | overflowed | fault

/-- What can be seen of a finished run from outside. -/
structure Seen where
  printed : List String
  ending : Ending

/-- For this section a program is the set of runs that it may have. -/
abbrev Program := Seen → Prop
-- ANCHOR_END: seen

-- ANCHOR: refines
/-- Whatever the target may do, the source may do. -/
def Refines (target source : Program) : Prop :=
  ∀ run, target run → source run
-- ANCHOR_END: refines

-- ANCHOR: carries
theorem carries_over {target source : Program} (compiled : Refines target source)
    (promise : Seen → Prop) (proved : ∀ run, source run → promise run) :
    ∀ run, target run → promise run :=
  fun run may => proved run (compiled run may)
-- ANCHOR_END: carries

-- ANCHOR: orders
/-- Two threads print, and nobody has said which one is first. -/
def twoThreads : Program := fun run =>
  run.ending = .returned
    ∧ (run.printed = ["kitchen", "bar"] ∨ run.printed = ["bar", "kitchen"])

/-- The compiler has put one after the other. -/
def inTurn : Program := fun run =>
  run.ending = .returned ∧ run.printed = ["kitchen", "bar"]

theorem allowed : Refines inTurn twoThreads :=
  fun _ ⟨ended, order⟩ => ⟨ended, .inl order⟩

theorem not_the_reverse : ¬ Refines twoThreads inTurn := fun claim => by
  have wrong := (claim ⟨["bar", "kitchen"], .returned⟩ ⟨rfl, .inr rfl⟩).2
  simp at wrong
-- ANCHOR_END: orders

-- ANCHOR: stuck
/-- A program of which the model does not describe a single run. -/
def nowhere : Program := fun _ => False

theorem refines_anything (source : Program) : Refines nowhere source :=
  fun _ never => never.elim
-- ANCHOR_END: stuck

-- ANCHOR: time
/-- What an observer has seen so far. -/
structure Look where
  printed : String
  ended : Bool

abbrev Run := (time : Nat) → Look

/-- The source: two steps of work, then the total, and the end. -/
def receipt : Run := fun time =>
  if time < 2 then ⟨"", false⟩ else ⟨"total 1000", true⟩

/-- The target: works, and never gets anywhere. -/
def forever : Run := fun _ => ⟨"", false⟩
-- ANCHOR_END: time

-- ANCHOR: moments
/-- Whatever you see at any moment, the source shows at some moment too. -/
def FineAtEachMoment (target source : Run) : Prop :=
  ∀ time, ∃ other, source other = target time

theorem forever_passes : FineAtEachMoment forever receipt :=
  fun _ => ⟨0, rfl⟩
-- ANCHOR_END: moments

-- ANCHOR: explained
/-- The source may go slower or faster, but it may not stand still. -/
structure Explained (target source : Run) where
  clock : Nat → Nat
  never_goes_back : ∀ time, clock time ≤ clock (time + 1)
  never_stops : ∀ goal, ∃ time, goal ≤ clock time
  explains : ∀ time, source (clock time) = target time

theorem forever_refused (claim : Explained forever receipt) : False := by
  have ⟨time, late⟩ := claim.never_stops 2
  have same := claim.explains time
  have not_early : ¬ claim.clock time < 2 := by omega
  simp [receipt, forever, not_early] at same
-- ANCHOR_END: explained

-- ANCHOR: quick
/-- An optimized target: the work takes one step. -/
def quick : Run := fun time =>
  if time < 1 then ⟨"", false⟩ else ⟨"total 1000", true⟩

def quick_explained : Explained quick receipt where
  clock time := 2 * time
  never_goes_back time := by omega
  never_stops goal := ⟨goal, by omega⟩
  explains time := by
    have same : 2 * time < 2 ↔ time < 1 := by omega
    simp [receipt, quick, same]
-- ANCHOR_END: quick

end Ch18
