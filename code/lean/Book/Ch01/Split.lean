/-!
# Chapter 1 · Splitting a bill

The function, the statement that a person reads, and the proof that Lean checks.
-/

namespace Ch01

-- ANCHOR: split
/-- The first `total % guests` guests pay one cent more than the others. -/
def split (total guests : Nat) : List Nat :=
  List.replicate (total % guests) (total / guests + 1)
    ++ List.replicate (guests - total % guests) (total / guests)
-- ANCHOR_END: split

-- ANCHOR: fair
/-- What it means to split a bill fairly. -/
structure Fair (total guests : Nat) (shares : List Nat) : Prop where
  /-- One share for each guest. -/
  count : shares.length = guests
  /-- No cent is lost, and none is invented. -/
  exact : shares.sum = total
  /-- No two shares differ by more than one cent. -/
  close : ∀ a ∈ shares, ∀ b ∈ shares, a ≤ b + 1
-- ANCHOR_END: fair

-- ANCHOR: theorem
theorem split_fair (total guests : Nat) (some_guest : 0 < guests) :
    Fair total guests (split total guests) := by
  have extra_lt : total % guests < guests := Nat.mod_lt total some_guest
  constructor
  · simp only [split, List.length_append, List.length_replicate]
    omega
  · have back : guests * (total / guests) + total % guests = total :=
      Nat.div_add_mod total guests
    have all : total % guests + (guests - total % guests) = guests := by omega
    simp only [split, List.sum_append, List.sum_replicate_nat]
    calc total % guests * (total / guests + 1)
            + (guests - total % guests) * (total / guests)
        = (total % guests + (guests - total % guests)) * (total / guests)
            + total % guests := by simp only [Nat.mul_add, Nat.add_mul]; omega
      _ = total := by rw [all, back]
  · intro a ha b hb
    simp only [split, List.mem_append, List.mem_replicate] at ha hb
    omega
-- ANCHOR_END: theorem

-- ANCHOR: run
/-- info: [334, 333, 333] -/
#guard_msgs in
#eval split 1000 3
-- ANCHOR_END: run

-- ANCHOR: points
example : split 1000 4 = [250, 250, 250, 250] := by decide
example : (split 1000 3).sum = 1000 := by decide
-- ANCHOR_END: points

-- ANCHOR: naive
def naive (total guests : Nat) : List Nat :=
  List.replicate guests (total / guests)

theorem naive_unfair :
    ¬ ∀ total guests, 0 < guests → Fair total guests (naive total guests) := by
  intro claim
  have lost : (naive 1 2).sum = 1 := (claim 1 2 (by decide)).exact
  exact absurd lost (by decide)
-- ANCHOR_END: naive

-- ANCHOR: nobody
/-- info: [1, 1, 1] -/
#guard_msgs in
#eval split 3 0
-- ANCHOR_END: nobody

-- ANCHOR: axioms
/-- info: 'Ch01.split_fair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms split_fair
-- ANCHOR_END: axioms

end Ch01
