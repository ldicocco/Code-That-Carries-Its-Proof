import Book.Ch01.Split

/-!
# Chapter 16 · One theorem, three ways: the Lean part

The proof of Chapter 1 once more with `grind`, and a function that fails in one clause only.
-/

namespace Ch16

open Ch01 (Fair split)

-- ANCHOR: by_grind
theorem split_fair' (total guests : Nat) (some_guest : 0 < guests) :
    Fair total guests (split total guests) := by
  have extra_lt := Nat.mod_lt total some_guest
  have all : total % guests + (guests - total % guests) = guests := by omega
  constructor <;> grind [split, Nat.div_add_mod, List.sum_replicate_nat]
-- ANCHOR_END: by_grind

-- ANCHOR: axioms
/-- info: 'Ch16.split_fair'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_fair'
-- ANCHOR_END: axioms

-- ANCHOR: last_pays
/-- Everybody pays the same, and the last guest also pays what is left over. -/
def lastPays (total guests : Nat) : List Nat :=
  List.replicate (guests - 1) (total / guests) ++ [total / guests + total % guests]

theorem lastPays_exact (total guests : Nat) (some_guest : 0 < guests) :
    (lastPays total guests).sum = total := by
  have all : guests - 1 + 1 = guests := by omega
  grind [lastPays, Nat.div_add_mod, List.sum_replicate_nat]

theorem lastPays_unfair : ¬ Fair 11 3 (lastPays 11 3) := by
  intro claim
  exact absurd (claim.close 5 (by decide) 3 (by decide)) (by decide)
-- ANCHOR_END: last_pays

end Ch16
