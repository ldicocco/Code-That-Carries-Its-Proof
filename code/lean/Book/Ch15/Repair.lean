import Book.Ch01.Split

/-!
# Chapter 15 · Repair

The splitter of Chapter 1, after a change: now the *last* guests pay the extra cent.
-/

namespace Ch15

-- ANCHOR: split
def split (total guests : Nat) : List Nat :=
  List.replicate (guests - total % guests) (total / guests)
    ++ List.replicate (total % guests) (total / guests + 1)
-- ANCHOR_END: split

-- ANCHOR: broken
/--
error: invalid 'calc' step, left-hand side is
  total % guests * (total / guests + 1) + (guests - total % guests) * (total / guests) : Nat
but is expected to be
  (guests - total % guests) * (total / guests) + total % guests * (total / guests + 1) : Nat
-/
#guard_msgs in
example (total guests : Nat) (some_guest : 0 < guests) :
    Ch01.Fair total guests (split total guests) := by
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
-- ANCHOR_END: broken

-- ANCHOR: robust
theorem split_fair (total guests : Nat) (some_guest : 0 < guests) :
    Ch01.Fair total guests (split total guests) := by
  have extra_lt := Nat.mod_lt total some_guest
  have back := Nat.div_add_mod total guests
  have all : guests - total % guests + total % guests = guests := by omega
  constructor
  · grind [split]
  · grind [split, List.sum_replicate_nat]
  · grind [split]
-- ANCHOR_END: robust

end Ch15
